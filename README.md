# Transition System

Convert JSON traces to SMT-LIB and check properties with Z3.

## Setup

```sh
pip install -r requirements.txt
```

## Parameters

- `path`: input JSON file; use a directory or glob with `--batch`.
- `--output`, `-o`: output file, or output directory in batch mode.
- `--bound`, `-b`: maximum trace index included in SMT and property checks (default: full trace).
- `--property-file JSON`: compile a custom property from a JSON file.
- `--array-mode`: choose `truncate` (default), `crossproduct`, or `intact`.
- `--max-list-items N`: cap list lengths; `0` keeps every item.
- `--batch`: process multiple JSON files; `--recursive` includes subfolders.
- `--jobs N`: maximum number of batch jobs to run at once.

## Examples

```sh
python main.py example/test.json
python main.py example/test.json --bound 10 --output output.smt2
python main.py example/new --batch --jobs 4 --output batch_output
python main.py example/cutin-json/cutin_sim16.json --array-mode intact --property-file example/predicted_actual_path_property.json --output output.smt2
z3 output.smt2
z3 output_witness.smt2
```

## Property example

See [predicted_actual_path_property.json](example/predicted_actual_path_property.json) for wildcard mappings and bounded `forall` expressions.

```json
{
  "mappings": [
    {"array": "ego_vehicle", "variable": "position.x", "alias": "ego_x"},
    {"array": "npc_vehicle", "variable": "position.x", "alias": "npc_x"}
  ],
  "property": {"expression": "(npc_x - ego_x)**2 >= 4"}
}
```

Array expressions use `signal[index]`; bounded quantifiers use `forall(i, alias, expression)` and `exists(i, alias, expression)`.

`sat` means a counterexample was found; `output_witness.smt2` returns its trace step and mapped values.

### Robust finite-trace properties

Add a top-level `observation_tolerances` object to a property file to model mapped
measurements as symbolic reals within a symmetric absolute radius around each sample.
Keys are mapping aliases; values use the alias's units. Omitted aliases remain fixed.
Each aligned time-step value and vector element gets an independent variable.
For example, an `ego_x` radius is in meters, while an `ego_vx` radius is in meters per
second. Use calibrated bounds rather than guessed values.

The property encoding can be selected in the GUI or with `--property-encoding auto`,
`finite`, or `quantified`. `auto` preserves the existing behavior: a compatible property
file with `observation_tolerances` uses finite expansion, and other files use the
quantified encoding. If the finite form is unsupported and all tolerances are zero,
`auto` falls back to quantified encoding. `finite` forces expansion even when the
tolerance object is omitted (all observations are then exact); `quantified` selects the
array and quantifier encoding. The quantified encoding rejects non-zero tolerances so
uncertainty bounds are not silently ignored.

Finite expansion enumerates one outer `forall(i, vector_alias, expression)` over the
finite trace and one-dimensional vector entries. It emits a quantifier-free SMT query
with witness values. `sat` means some values within the specified intervals violate the
property; `unsat` means no such counterexample exists within those intervals. It rejects
nested quantifiers and nested vectors.
