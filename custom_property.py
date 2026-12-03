from __future__ import annotations

import ast
from fractions import Fraction
import json
from functools import lru_cache
from pathlib import Path
import re
from typing import Any

from trace import ArrayMode, TraceOptions, _default_timestamps, discover_time_series, nearest_by_time


_COMPARE = {
    ast.Lt: "<",
    ast.LtE: "<=",
    ast.Gt: ">",
    ast.GtE: ">=",
    ast.Eq: "=",
    ast.NotEq: "distinct",
}
_PROPERTY_PATH_TOKEN = re.compile(r"[^.\[\]]+|\[\*\]|\[\d+\]")


def _smt_num(value: Fraction) -> str:
    numerator = value.numerator
    negative = numerator < 0
    numerator = abs(numerator)
    if value.denominator == 1:
        literal = f"{numerator}.0"
    else:
        denominator = value.denominator
        twos = fives = 0
        while denominator % 2 == 0:
            denominator //= 2
            twos += 1
        while denominator % 5 == 0:
            denominator //= 5
            fives += 1
        if denominator == 1:
            places = max(twos, fives)
            scaled = numerator * 2 ** (places - twos) * 5 ** (places - fives)
            digits = str(scaled).rjust(places + 1, "0")
            literal = f"{digits[:-places]}.{digits[-places:]}" if places else f"{digits}.0"
            literal = literal.rstrip("0").rstrip(".")
            if "." not in literal:
                literal += ".0"
        else:
            literal = f"(/ {numerator}.0 {value.denominator}.0)"
    return f"(- {literal})" if negative else literal


def _smt_expr(
    node: ast.AST,
    aliases: dict[str, str],
    arrays: dict[str, str] | None = None,
    vector_aliases: set[str] | None = None,
    bound_indices: set[str] | None = None,
    trace_length: int = 0,
) -> str:
    arrays = arrays or {}
    vector_aliases = vector_aliases or set()
    bound_indices = bound_indices or set()

    if isinstance(node, ast.Name):
        # Quantifier variables stay as SMT names; other names are mapped aliases.
        if node.id in bound_indices:
            return node.id
        return aliases[node.id]

    if isinstance(node, ast.Constant):
        return _smt_num(Fraction(str(node.value)))

    if isinstance(node, ast.Subscript):
        # Vector aliases are indexed within the current trace step.
        index = _smt_expr(node.slice, aliases, arrays, vector_aliases, bound_indices, trace_length)
        if isinstance(node.value, ast.Name) and node.value.id in arrays:
            name = node.value.id
            if name in vector_aliases:
                array = f"(select {arrays[name]} t)"
            elif isinstance(node.slice, ast.Name) and node.slice.id in bound_indices:
                array = arrays[name]
            else:
                array = aliases[name]
        else:
            array = _smt_expr(node.value, aliases, arrays, vector_aliases, bound_indices, trace_length)
        return f"(select {array} {index})"

    if isinstance(node, ast.UnaryOp):
        value = _smt_expr(node.operand, aliases, arrays, vector_aliases, bound_indices, trace_length)
        if isinstance(node.op, ast.Not):
            return f"(not {value})"
        if isinstance(node.op, ast.USub):
            return f"(- {value})"
        return value

    if isinstance(node, ast.BinOp):
        left = _smt_expr(node.left, aliases, arrays, vector_aliases, bound_indices, trace_length)
        right = _smt_expr(node.right, aliases, arrays, vector_aliases, bound_indices, trace_length)
        operators = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}
        if isinstance(node.op, ast.Pow):
            exponent = int(node.right.value)
            if exponent == 0:
                return "1"
            if exponent == 1:
                return left
            return f"(* {' '.join([left] * exponent)})"
        return f"({operators[type(node.op)]} {left} {right})"

    if isinstance(node, ast.Compare):
        left = _smt_expr(node.left, aliases, arrays, vector_aliases, bound_indices, trace_length)
        right = _smt_expr(node.comparators[0], aliases, vector_aliases=vector_aliases,
                          arrays=arrays, bound_indices=bound_indices, trace_length=trace_length)
        return f"({_COMPARE[type(node.ops[0])]} {left} {right})"

    if isinstance(node, ast.BoolOp):
        operator = "and" if isinstance(node.op, ast.And) else "or"
        values = " ".join(
            _smt_expr(value, aliases, arrays, vector_aliases, bound_indices, trace_length)
            for value in node.values
        )
        return f"({operator} {values})"

    if isinstance(node, ast.Call):
        if (isinstance(node.func, ast.Name) and node.func.id in {"forall", "exists"}
                and len(node.args) == 3 and isinstance(node.args[0], ast.Name)
                and isinstance(node.args[1], ast.Name)):
            index = node.args[0].id
            domain = node.args[1].id
            # Vectors use their recorded size; scalar time series use trace length.
            if domain in vector_aliases:
                count = f"(select input_{domain}_length t)"
            else:
                count = str(trace_length)
            body = _smt_expr(
                node.args[2], aliases, arrays, vector_aliases,
                bound_indices | {index}, trace_length,
            )
            bounds = f"(and (<= 0 {index}) (< {index} {count}))"
            if node.func.id == "forall":
                return f"(forall (({index} Int)) (=> {bounds} {body}))"
            return f"(exists (({index} Int)) (and {bounds} {body}))"
        value = _smt_expr(node.args[0], aliases, arrays, vector_aliases, bound_indices, trace_length)
        return f"(ite (>= {value} 0) {value} (- {value}))"

    raise ValueError("unsupported property expression")


def _eval_derived(node: ast.AST, aliases: dict[str, Fraction]) -> Fraction:
    if isinstance(node, ast.Expression):
        return _eval_derived(node.body, aliases)

    if isinstance(node, ast.Name):
        return aliases[node.id]

    if isinstance(node, ast.Constant):
        return Fraction(str(node.value))

    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        value = _eval_derived(node.operand, aliases)
        return -value if isinstance(node.op, ast.USub) else value

    if isinstance(node, ast.BinOp):
        left = _eval_derived(node.left, aliases)
        if isinstance(node.op, ast.Pow):
            return left ** node.right.value

        right = _eval_derived(node.right, aliases)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
        if isinstance(node.op, ast.Div):
            return left / right

    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "abs":
        return abs(_eval_derived(node.args[0], aliases))

    raise NotImplementedError(type(node).__name__)


def _value_sort(value: Any) -> str:
    if isinstance(value, (tuple, list)):
        if not value:
            # Wildcard mappings over an empty object list still have a numeric
            # element sort; only the vector length is zero at this step.
            return "Real"
        return f"(Array Int {_value_sort(value[0])})"
    return "Real"


@lru_cache(maxsize=256)
def _wildcard_pattern(path: str) -> re.Pattern:
    return re.compile(re.escape(path).replace(r"\[\*\]", r"\[(\d+)\]"))


def _trace_value(row: dict[str, Any], path: str) -> Any:
    if path in row:
        return row[path]

    if "[*]" in path:
        # Turn concrete flattened indexes such as [0] and [1] into one tuple.
        pattern = _wildcard_pattern(path)
        matches = [
            (match.groups(), row[key])
            for key in row
            if (match := re.fullmatch(pattern, key))
        ]
        if matches:
            nested = {}
            for indexes, value in matches:
                current = nested
                for index in indexes[:-1]:
                    current = current.setdefault(int(index), {})
                current[int(indexes[-1])] = value

            def as_tuple(value):
                if isinstance(value, dict):
                    return tuple(as_tuple(value[index]) for index in sorted(value))
                return value

            return as_tuple(nested)

        # Intact mode keeps a list under the flattened path without indexes.
        intact_path = path.replace("[*]", "")
        if intact_path in row:
            return row[intact_path]

    prefix = f"{path.replace('[*]', '')}["
    indexed = sorted(
        (key for key in row if key.startswith(prefix) and key.endswith("]")),
        key=lambda key: int(key[len(prefix):-1]),
    )
    if indexed:
        return tuple(row[key] for key in indexed)
    if "[*]" in path:
        # No matching flattened elements means the source list was empty.
        return ()
    return None


def _array_assertions(array: str, step: int, value: Any, indexes=()) -> list[str]:
    if not isinstance(value, (tuple, list)):
        selected = array
        for index in (step, *indexes):
            selected = f"(select {selected} {index})"
        return [f"(assert (= {selected} {_smt_num(Fraction(str(value)))}))"]

    assertions = []
    for index, item in enumerate(value):
        assertions.extend(_array_assertions(array, step, item, (*indexes, index)))
    return assertions


def _load_config(path: Path):
    config = json.loads(path.read_text())
    mappings = [
        (
            f"{mapping['array'].strip().rstrip('.')}."
            f"{mapping['variable'].strip().lstrip('.')}",
            mapping["alias"],
        )
        for mapping in config["mappings"]
    ]

    derived = []
    for alias, source in config.get("derived", {}).items():
        derived.append((alias, ast.parse(source, mode="eval")))

    prop = config.get("property")
    expression = prop.get("expression") if isinstance(prop, dict) else prop
    property_expr = ast.parse(expression, mode="eval")
    observation_tolerances = config.get("observation_tolerances")
    if observation_tolerances is not None:
        if not isinstance(observation_tolerances, dict):
            raise ValueError("observation_tolerances must map aliases to non-negative numbers")
        aliases = {alias for _, alias in mappings}
        unknown = set(observation_tolerances) - aliases
        if unknown:
            raise ValueError(f"Unknown observation_tolerances alias(es): {', '.join(sorted(unknown))}")
        for alias, value in observation_tolerances.items():
            if isinstance(value, bool):
                raise ValueError(f"Observation tolerance for {alias} must be a non-negative number")
            try:
                tolerance = Fraction(str(value))
            except (ValueError, ZeroDivisionError) as exc:
                raise ValueError(f"Invalid observation tolerance for {alias}: {value}") from exc
            if tolerance < 0:
                raise ValueError(f"Observation tolerance for {alias} must be non-negative")
            observation_tolerances[alias] = tolerance

    # Keep only derived values used by the property, including their dependencies.
    derived_by_name = dict(derived)

    def names_in(expr: ast.AST) -> set[str]:
        return {node.id for node in ast.walk(expr) if isinstance(node, ast.Name)} - {"abs"}

    needed = set()
    pending = names_in(property_expr) & set(derived_by_name)
    while pending:
        alias = pending.pop()
        if alias in needed:
            continue
        needed.add(alias)
        pending.update((names_in(derived_by_name[alias]) & set(derived_by_name)) - needed)

    derived = [(alias, expr) for alias, expr in derived if alias in needed]
    return mappings, derived, property_expr, expression, observation_tolerances


def _property_value(record: dict[str, Any], path: str, opts: TraceOptions):
    tokens = _PROPERTY_PATH_TOKEN.findall(path)

    def lists_to_tuples(value):
        if isinstance(value, list):
            if opts.array_mode is ArrayMode.TRUNCATE and opts.max_list_items:
                value = value[:opts.max_list_items]
            return tuple(lists_to_tuples(item) for item in value)
        if isinstance(value, bool):
            return float(value)
        return value

    def read(value, offset):
        if offset == len(tokens):
            return lists_to_tuples(value)
        token = tokens[offset]
        if token == "[*]":
            if not isinstance(value, list):
                return None
            if opts.array_mode is ArrayMode.TRUNCATE and opts.max_list_items:
                value = value[:opts.max_list_items]
            return tuple(read(item, offset + 1) for item in value)
        if token.startswith("["):
            if not isinstance(value, (list, tuple)):
                return None
            index = int(token[1:-1])
            return read(value[index], offset + 1) if index < len(value) else None
        if not isinstance(value, dict) or token not in value:
            return None
        return read(value[token], offset + 1)

    return read(record, 0)


def _property_trace(data: dict[str, Any], mappings, opts: TraceOptions,
                    bound: int | None) -> list[dict[str, Any]]:
    series = discover_time_series(data)
    streams = {field.split(".", 1)[0] for field, _ in mappings}
    missing = streams - series.keys()
    if missing:
        raise ValueError(f"Property references missing timestamped stream(s): {', '.join(sorted(missing))}")

    timestamps = opts.timestamps
    if timestamps is None:
        timestamps = _default_timestamps(data)
    if bound is not None:
        timestamps = timestamps[:bound + 1]

    fields = [(field, field.split(".", 1)[0], field.split(".", 1)[1])
              for field, _ in mappings]
    trace = []
    for timestamp in timestamps:
        nearest = {name: nearest_by_time(series[name], timestamp, opts.tolerance)
                   for name in streams}
        row = {"timestamp": timestamp}
        for field, stream, variable in fields:
            state = nearest[stream]
            row[field] = None if state is None else _property_value(state, variable, opts)
        trace.append(row)
    return trace


def _supports_finite_vector_property(property_expr: ast.AST) -> bool:
    root = property_expr.body
    return (
        isinstance(root, ast.Call)
        and isinstance(root.func, ast.Name)
        and root.func.id == "forall"
        and len(root.args) == 3
        and isinstance(root.args[0], ast.Name)
        and isinstance(root.args[1], ast.Name)
        and not any(
            isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id in {"forall", "exists"}
            for node in ast.walk(root.args[2])
        )
    )


def compile_property_from_json(trace_path: str, config_path: Path, output_path: Path,
                               opts: TraceOptions | None = None,
                               bound: int | None = None,
                               property_encoding: str = "auto") -> dict[str, Any]:
    mappings, derived, property_expr, expression, observation_tolerances = _load_config(config_path)
    if opts is None:
        opts = TraceOptions()
    if property_encoding not in {"auto", "finite", "quantified"}:
        raise ValueError("property_encoding must be auto, finite, or quantified")
    if bound is not None and bound < 0:
        raise ValueError("bound must be zero or greater")
    finite_expansion = (
        property_encoding == "finite"
        or property_encoding == "auto" and observation_tolerances is not None
    )
    has_nonzero_tolerances = bool(observation_tolerances) and any(
        tolerance > 0 for tolerance in observation_tolerances.values()
    )
    if property_encoding == "quantified" and has_nonzero_tolerances:
        raise ValueError("Non-zero observation_tolerances require finite property encoding")
    finite_supported = _supports_finite_vector_property(property_expr)
    if finite_expansion and not finite_supported:
        if property_encoding == "auto" and not has_nonzero_tolerances:
            # Exact observations have the same meaning in either encoding.
            # Keep older, more general quantified properties working in auto mode.
            finite_expansion = False
        else:
            raise ValueError(
                "Finite property encoding requires one outer "
                "forall(index, vector_alias, expression), without nested quantifiers"
            )
    if finite_expansion and opts.array_mode is ArrayMode.CROSSPRODUCT:
        raise ValueError("Finite property encoding requires truncate or intact array mode")
    if opts.array_mode is ArrayMode.CROSSPRODUCT:
        from pipeline import from_json
        ts = from_json(trace_path, opts)
        trace = ts.trace
        if bound is not None:
            trace = trace[:bound + 1]
    else:
        with open(trace_path) as source:
            data = json.load(source)
        trace = _property_trace(data, mappings, opts, bound)
    if finite_expansion:
        return _compile_unrolled_property(
            trace, mappings, derived, property_expr, expression,
            observation_tolerances or {}, output_path,
        )
    return _compile_property(trace, mappings, derived, property_expr, expression, output_path)


def _finite_smt_expr(node: ast.AST, aliases: dict[str, str],
                     vectors: dict[str, list[str]], indexes: dict[str, int]) -> str:
    if isinstance(node, ast.Name):
        if node.id in indexes:
            return str(indexes[node.id])
        if node.id in aliases:
            return aliases[node.id]
        raise ValueError(f"Unsupported or unknown property alias: {node.id}")

    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool):
            return "true" if node.value else "false"
        return _smt_num(Fraction(str(node.value)))

    if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
        alias = node.value.id
        if alias not in vectors:
            raise ValueError(f"Finite expansion only supports mapped vector aliases: {alias}")
        if isinstance(node.slice, ast.Name) and node.slice.id in indexes:
            index = indexes[node.slice.id]
        elif isinstance(node.slice, ast.Constant) and isinstance(node.slice.value, int):
            index = node.slice.value
        else:
            raise ValueError("Finite expansion requires constant or quantified vector indexes")
        if index < 0 or index >= len(vectors[alias]):
            raise ValueError(f"Vector index {index} is out of range for {alias}")
        return vectors[alias][index]

    if isinstance(node, ast.UnaryOp):
        value = _finite_smt_expr(node.operand, aliases, vectors, indexes)
        if isinstance(node.op, ast.Not):
            return f"(not {value})"
        if isinstance(node.op, ast.USub):
            return f"(- {value})"
        if isinstance(node.op, ast.UAdd):
            return value

    if isinstance(node, ast.BinOp):
        left = _finite_smt_expr(node.left, aliases, vectors, indexes)
        right = _finite_smt_expr(node.right, aliases, vectors, indexes)
        operators = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/"}
        if isinstance(node.op, ast.Pow):
            if not isinstance(node.right, ast.Constant) or not isinstance(node.right.value, int):
                raise ValueError("Finite expansion requires integer constant exponents")
            exponent = node.right.value
            if exponent < 0:
                raise ValueError("Finite expansion does not support negative exponents")
            if exponent == 0:
                return "1.0"
            if exponent == 1:
                return left
            return f"(* {' '.join([left] * exponent)})"
        return f"({operators[type(node.op)]} {left} {right})"

    if isinstance(node, ast.Compare):
        if len(node.ops) != 1:
            raise ValueError("Finite expansion does not support chained comparisons")
        left = _finite_smt_expr(node.left, aliases, vectors, indexes)
        right = _finite_smt_expr(node.comparators[0], aliases, vectors, indexes)
        return f"({_COMPARE[type(node.ops[0])]} {left} {right})"

    if isinstance(node, ast.BoolOp):
        operator = "and" if isinstance(node.op, ast.And) else "or"
        values = " ".join(
            _finite_smt_expr(value, aliases, vectors, indexes) for value in node.values
        )
        return f"({operator} {values})"

    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        if node.func.id == "abs" and len(node.args) == 1:
            value = _finite_smt_expr(node.args[0], aliases, vectors, indexes)
            return f"(ite (>= {value} 0) {value} (- {value}))"
        if node.func.id in {"forall", "exists"}:
            raise ValueError("Finite expansion supports one outer vector quantifier")

    raise ValueError(f"Unsupported property expression: {type(node).__name__}")


def _constant_expr(node: ast.AST) -> Fraction | None:
    try:
        if isinstance(node, ast.Constant) and not isinstance(node.value, bool):
            return Fraction(str(node.value))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
            value = _constant_expr(node.operand)
            if value is not None:
                return -value if isinstance(node.op, ast.USub) else value
        if isinstance(node, ast.BinOp):
            left, right = _constant_expr(node.left), _constant_expr(node.right)
            if left is None or right is None:
                return None
            if isinstance(node.op, ast.Add):
                return left + right
            if isinstance(node.op, ast.Sub):
                return left - right
            if isinstance(node.op, ast.Mult):
                return left * right
            if isinstance(node.op, ast.Div):
                return left / right
            if isinstance(node.op, ast.Pow) and right.denominator == 1:
                return left ** right.numerator
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id == "abs" and len(node.args) == 1):
            value = _constant_expr(node.args[0])
            return None if value is None else abs(value)
    except (ValueError, ZeroDivisionError, OverflowError):
        return None
    return None


def _is_linear_expr(node: ast.AST) -> bool:
    if isinstance(node, (ast.Name, ast.Constant, ast.Subscript)):
        return True
    if isinstance(node, ast.UnaryOp):
        return _is_linear_expr(node.operand)
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, (ast.Add, ast.Sub)):
            return _is_linear_expr(node.left) and _is_linear_expr(node.right)
        if isinstance(node.op, ast.Mult):
            return (
                (_constant_expr(node.left) is not None and _is_linear_expr(node.right))
                or (_constant_expr(node.right) is not None and _is_linear_expr(node.left))
            )
        if isinstance(node.op, ast.Div):
            return _constant_expr(node.right) not in (None, Fraction(0)) and _is_linear_expr(node.left)
        if isinstance(node.op, ast.Pow):
            exponent = _constant_expr(node.right)
            return exponent is not None and exponent.denominator == 1 and (
                exponent in (0, 1) and _is_linear_expr(node.left)
                or _constant_expr(node.left) is not None
            )
        return False
    if isinstance(node, ast.Compare):
        return all(_is_linear_expr(part) for part in (node.left, *node.comparators))
    if isinstance(node, ast.BoolOp):
        return all(_is_linear_expr(value) for value in node.values)
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id == "abs" and len(node.args) == 1):
        return _is_linear_expr(node.args[0])
    return False


def _compile_unrolled_property(trace, mappings, derived, property_expr, expression,
                               observation_tolerances, output_path: Path) -> dict[str, Any]:
    root = property_expr.body
    if (not isinstance(root, ast.Call) or not isinstance(root.func, ast.Name)
            or root.func.id != "forall" or len(root.args) != 3
            or not isinstance(root.args[0], ast.Name)
            or not isinstance(root.args[1], ast.Name)):
        raise ValueError(
            "Finite vector expansion requires a property of the form "
            "forall(index, vector_alias, expression)"
        )

    index_name, domain_alias, body = root.args[0].id, root.args[1].id, root.args[2]
    if any(
        isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
        and node.func.id in {"forall", "exists"}
        for node in ast.walk(body)
    ):
        raise ValueError("Finite vector expansion supports one outer vector quantifier")

    mapping_paths = {alias: path for path, alias in mappings}
    mapping_aliases = set(mapping_paths)
    derived_by_name = dict(derived)
    body_names = {node.id for node in ast.walk(body) if isinstance(node, ast.Name)}
    vector_aliases = {
        node.value.id for node in ast.walk(body)
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name)
    } | {domain_alias}
    for alias, derived_expr in derived:
        if alias in body_names:
            vector_aliases.update(
                node.value.id for node in ast.walk(derived_expr)
                if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name)
            )
    if not vector_aliases <= mapping_aliases:
        unknown = vector_aliases - mapping_aliases
        raise ValueError(f"Finite expansion needs mapped vector alias(es): {', '.join(sorted(unknown))}")

    input_aliases = (body_names & mapping_aliases) | {domain_alias}
    derived_aliases = body_names & set(derived_by_name)
    pending = list(derived_aliases)
    while pending:
        alias = pending.pop()
        names = {node.id for node in ast.walk(derived_by_name[alias]) if isinstance(node, ast.Name)}
        input_aliases.update(names & mapping_aliases)
        pending.extend((names & set(derived_by_name)) - derived_aliases)
        derived_aliases.update(names & set(derived_by_name))

    for alias in input_aliases:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", alias):
            raise ValueError(f"Alias must be an SMT identifier for finite expansion: {alias}")

    linear = _is_linear_expr(body) and all(
        _is_linear_expr(expr.body) for alias, expr in derived if alias in derived_aliases
    )
    output = ["(set-logic QF_LIRA)" if linear else "(set-logic ALL)",
              "(declare-const cex_t Int)", "(declare-const cex_i Int)"]
    witness_aliases = sorted(input_aliases | derived_aliases)
    witness_names = {alias: f"w_{alias}" for alias in witness_aliases}
    output.extend(f"(declare-const {name} Real)" for name in witness_names.values())

    symbolic_terms = {}
    interval_constraints = []
    tolerances = {
        alias: observation_tolerances.get(alias, Fraction(0))
        for alias in input_aliases
    }
    division_nodes = [
        node.right for node in ast.walk(body)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div)
    ]
    for alias, derived_expr in derived:
        if alias in derived_aliases:
            division_nodes.extend(
                node.right for node in ast.walk(derived_expr)
                if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div)
            )

    def data_term(alias, step, element, value):
        try:
            observed = Fraction(str(value))
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Non-numeric value for {alias} at trace step {step}") from exc
        radius = tolerances.get(alias, Fraction(0))
        if radius == 0:
            return _smt_num(observed)
        key = (alias, step, element)
        if key not in symbolic_terms:
            suffix = "s" if element is None else str(element)
            name = f"obs_{alias}_{step}_{suffix}"
            symbolic_terms[key] = name
            lower, upper = _smt_num(observed - radius), _smt_num(observed + radius)
            interval_constraints.extend((
                f"(declare-const {name} Real)",
                f"(assert (<= {lower} {name}))",
                f"(assert (<= {name} {upper}))",
            ))
        return symbolic_terms[key]

    bad_cases = []
    checked_pairs = 0
    for step, row in enumerate(trace):
        values = {
            alias: _trace_value(row, mapping_paths[alias])
            for alias in input_aliases
        }
        domain = values.get(domain_alias)
        if not isinstance(domain, (tuple, list)):
            raise ValueError(f"Quantifier domain {domain_alias} must be a one-dimensional vector")
        if not domain:
            continue

        vectors = {}
        for alias in vector_aliases:
            items = values.get(alias)
            if not isinstance(items, (tuple, list)) or len(items) != len(domain):
                raise ValueError(f"Vector {alias} must have {len(domain)} entries at step {step}")
            if any(isinstance(item, (tuple, list)) for item in items):
                raise ValueError("Finite uncertainty expansion currently supports one-dimensional vectors")
            vectors[alias] = [data_term(alias, step, index, item)
                              for index, item in enumerate(items)]

        scalar_terms = {}
        for alias in input_aliases - vector_aliases:
            value = values.get(alias)
            if isinstance(value, (tuple, list)) or value is None:
                raise ValueError(f"Expected a numeric scalar for {alias} at trace step {step}")
            scalar_terms[alias] = data_term(alias, step, None, value)

        for index in range(len(domain)):
            pair_terms = dict(scalar_terms)
            pair_terms.update({alias: terms[index] for alias, terms in vectors.items()})
            for alias, derived_expr in derived:
                if alias in derived_aliases:
                    pair_terms[alias] = _finite_smt_expr(
                        derived_expr.body, pair_terms, vectors, {index_name: index},
                    )
            property_term = _finite_smt_expr(
                body, pair_terms, vectors, {index_name: index},
            )
            guards = [
                f"(not (= {_finite_smt_expr(node, pair_terms, vectors, {index_name: index})} 0))"
                for node in division_nodes
            ]

            branch = [f"(= cex_t {step})", f"(= cex_i {index})"]
            branch.extend(
                f"(= {witness_names[alias]} {pair_terms[alias]})"
                for alias in witness_aliases if alias in pair_terms
            )
            branch.extend(guards)
            branch.append(f"(not {property_term})")
            bad_cases.append(f"(and {' '.join(branch)})")
            checked_pairs += 1

    output.extend(interval_constraints)
    output.append(f"(assert (or {' '.join(bad_cases)}))" if bad_cases else "(assert false)")
    output.append("(check-sat)")
    witness_values = ["cex_t", "cex_i", *witness_names.values()]

    output_path.parent.mkdir(parents=True, exist_ok=True)
    smt_text = "\n".join(output) + "\n"
    output_path.write_text(smt_text)
    witness_file = output_path.with_name(output_path.stem + "_witness" + output_path.suffix)
    witness_file.write_text(smt_text + f"(get-value ({' '.join(witness_values)}))\n")
    return {
        "property": expression,
        "trace_steps": len(trace),
        "checked_steps": len(trace),
        "checked_pairs": checked_pairs,
        "symbolic_values": len(symbolic_terms),
        "missing_steps": 0,
        "non_finite_steps": 0,
        "smt_file": str(output_path),
        "witness_smt_file": str(witness_file),
        "smt_bytes": output_path.stat().st_size,
        "finite_expansion": True,
    }


def _compile_property(trace: list[dict[str, Any]], mappings, derived, property_expr,
                      expression: str, output_path: Path) -> dict[str, Any]:
    property_names = {
        node.id for node in ast.walk(property_expr) if isinstance(node, ast.Name)
    }
    input_aliases = {alias for _, alias in mappings} & property_names
    derived_aliases = {alias for alias, _ in derived} & property_names
    output = ["(set-logic ALL)", "(declare-const cex_t Int)"]

    input_arrays = {alias: f"input_{alias}" for _, alias in mappings if alias in input_aliases}
    input_sorts = {}
    vector_aliases = set()
    for path, alias in mappings:
        if alias not in input_arrays:
            continue
        # A tuple-valued trace field becomes an array at each trace step.
        sample = 0
        for row in trace:
            candidate = _trace_value(row, path)
            if candidate is None:
                continue
            # An empty wildcard result has no element type to infer. Keep
            # looking so later populated vectors establish the nested sort.
            if "[*]" in path and isinstance(candidate, (tuple, list)) and not candidate:
                continue
            sample = candidate
            if sample is not None:
                break
        input_sorts[alias] = _value_sort(sample)
        if isinstance(sample, (tuple, list)):
            vector_aliases.add(alias)
        output.append(
            f"(declare-fun {input_arrays[alias]} () (Array Int {input_sorts[alias]}))"
        )
        if alias in vector_aliases:
            output.append(f"(declare-fun input_{alias}_length () (Array Int Int))")

    derived_arrays = {
        alias: f"derived_{alias}" for alias, _ in derived if alias in derived_aliases
    }
    for array in derived_arrays.values():
        output.append(f"(declare-fun {array} () (Array Int Real))")

    valid_steps = []
    checked = 0
    previous_values = {}
    previous_derived_values = {}
    for index, row in enumerate(trace):
        values = {alias: _trace_value(row, path) for path, alias in mappings}
        aliases = {
            alias: Fraction(str(value))
            for alias, value in values.items()
            if not isinstance(value, (tuple, list))
        }
        derived_values = {}

        for alias, derived_expr in derived:
            value = _eval_derived(derived_expr, aliases)
            aliases[alias] = value
            derived_values[alias] = value

        valid_steps.append(index)
        checked += 1
        for alias, value in values.items():
            if alias not in input_arrays:
                continue
            # Link repeated values to the previous step to keep the SMT file smaller.
            if alias in previous_values and value == previous_values[alias]:
                output.append(
                    f"(assert (= (select {input_arrays[alias]} {index}) "
                    f"(select {input_arrays[alias]} {index - 1})))"
                )
                if alias in vector_aliases:
                    output.append(
                        f"(assert (= (select input_{alias}_length {index}) "
                        f"(select input_{alias}_length {index - 1})))"
                    )
            elif isinstance(value, (tuple, list)):
                output.append(
                    f"(assert (= (select input_{alias}_length {index}) {len(value)}))"
                )
                output.extend(_array_assertions(input_arrays[alias], index, value))
            else:
                output.append(
                    f"(assert (= (select {input_arrays[alias]} {index}) {_smt_num(Fraction(str(value)))}))"
                )
            previous_values[alias] = value
        for alias, value in derived_values.items():
            if alias not in derived_arrays:
                continue
            if (alias in previous_derived_values
                    and value == previous_derived_values[alias]):
                output.append(
                    f"(assert (= (select {derived_arrays[alias]} {index}) "
                    f"(select {derived_arrays[alias]} {index - 1})))"
                )
            else:
                output.append(
                    f"(assert (= (select {derived_arrays[alias]} {index}) {_smt_num(value)}))"
                )
            previous_derived_values[alias] = value

    aliases = {
        alias: f"(select {array} t)"
        for alias, array in input_arrays.items()
    }
    aliases.update({
        alias: f"(select {array} t)"
        for alias, array in derived_arrays.items()
    })
    expression_arrays = {**input_arrays, **derived_arrays}

    division_nodes = [
        node.right for node in ast.walk(property_expr)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div)
    ]
    property_term = _smt_expr(
        property_expr.body,
        aliases,
        arrays=expression_arrays,
        vector_aliases=vector_aliases,
        trace_length=len(trace),
    )
    output.append(f"(define-fun property_at ((t Int)) Bool {property_term})")

    if valid_steps:
        if valid_steps == list(range(len(trace))):
            domain = f"(and (<= 0 cex_t) (< cex_t {len(trace)}))"
        else:
            choices = [f"(= cex_t {index})" for index in valid_steps]
            domain = choices[0] if len(choices) == 1 else f"(or {' '.join(choices)})"
        output.append(f"(assert {domain})")

        witness_aliases = {
            alias: f"(select {array} cex_t)"
            for alias, array in input_arrays.items()
        }
        witness_aliases.update({
            alias: f"(select {array} cex_t)"
            for alias, array in derived_arrays.items()
        })
        guards = [
            f"(not (= {_smt_expr(node, witness_aliases, arrays=expression_arrays,
                                vector_aliases=vector_aliases,
                                trace_length=len(trace))} 0))"
            for node in division_nodes
        ]
        condition = [*guards, "(not (property_at cex_t))"]
        body = condition[0] if len(condition) == 1 else f"(and {' '.join(condition)})"
        output.append(f"(assert {body})")
    else:
        output.append("(assert false)")

    output.append("(check-sat)")
    witness_values = []
    if valid_steps:
        witness_values.append("cex_t")
        witness_values.extend(f"(select {array} cex_t)" for array in input_arrays.values())
        witness_values.extend(f"(select {array} cex_t)" for array in derived_arrays.values())

    output_path.parent.mkdir(parents=True, exist_ok=True)
    smt_text = "\n".join(output) + "\n"
    output_path.write_text(smt_text)

    witness_path = ""
    if valid_steps:
        witness_file = output_path.with_name(
            output_path.stem + "_witness" + output_path.suffix
        )
        witness_file.write_text(smt_text + f"(get-value ({' '.join(witness_values)}))\n")
        witness_path = str(witness_file)

    return {
        "property": expression,
        "trace_steps": len(trace),
        "checked_steps": checked,
        "missing_steps": 0,
        "non_finite_steps": 0,
        "smt_file": str(output_path),
        "witness_smt_file": witness_path,
        "smt_bytes": output_path.stat().st_size,
    }


# perception object vs ground_truth object.
