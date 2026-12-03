from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import glob
import logging
import os
from pathlib import Path
import time

from trace import ArrayMode, TraceOptions
from pipeline import from_json


logger = logging.getLogger("trace2smt")


def _configure_logging(log_file: str | None = None) -> None:
    handlers = [logging.StreamHandler()]
    if log_file:
        handlers.append(logging.FileHandler(log_file, encoding="utf-8"))
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s %(levelname)s %(message)s",
        datefmt="%Y-%m-%d %H:%M:%S",
        handlers=handlers,
        force=True,
    )


def _process_trace(task: tuple):
    path, output, array_mode, max_list_items, bound_arg, property_file, property_encoding = task
    try:
        opts = TraceOptions(
            array_mode=ArrayMode(array_mode),
            max_list_items=max_list_items,
        )
        if property_file:
            from custom_property import compile_property_from_json
            compile_property_from_json(
                path, Path(property_file), Path(output), opts, bound_arg, property_encoding
            )
        else:
            ts = from_json(path, opts=opts)
            bound = bound_arg if bound_arg is not None else ts.profile.num_steps - 1
            ts.to_smtlib(output, bound=bound)
        return path, None
    except Exception as exc:
        return path, f"{type(exc).__name__}: {exc}"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        prog="main.py",
        description=(
            "Convert a generic JSON trace and export it to SMT-LIB."
        ),
    )
    parser.add_argument(
        "path",
        nargs="?",
        default="./example/test.json",
        help="Input JSON trace, or directory/glob when --batch is set.",
    )
    parser.add_argument(
        "--batch",
        action="store_true",
        help="Process all JSON traces in the input directory or glob pattern.",
    )
    parser.add_argument(
        "--recursive", action="store_true",
        help="Search input directories recursively (used with --batch).",
    )
    parser.add_argument(
        "--property-file", default=None, metavar="JSON",
        help="Compile a user-defined all-timestamp property from a JSON schema. "
             "SMT-LIB files are written to --output.",
    )
    parser.add_argument(
        "--property-encoding", choices=["auto", "finite", "quantified"], default="auto",
        help="Property encoding: auto uses finite expansion for compatible tolerance configs; "
             "finite forces expansion; quantified uses array quantifiers (default: auto).",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=max(1, os.cpu_count() or 1),
        metavar="N",
        help="Maximum number of traces to process at once in batch mode "
             f"(default: {max(1, os.cpu_count() or 1)}).",
    )
    parser.add_argument(
        "-b", "--bound",
        type=int,
        default=None,
        help="Maximum trace index to include in SMT/property checks (default: full trace).",
    )
    parser.add_argument(
        "-o", "--output",
        default="output.smt2",
        help="SMT-LIB output file, or output directory in batch mode (default: output.smt2).",
    )
    parser.add_argument(
        "--array-mode",
        choices=[mode.value for mode in ArrayMode],
        default=ArrayMode.TRUNCATE.value,
        help="How to flatten arrays in the trace (default: truncate).",
    )
    parser.add_argument(
        "--max-list-items",
        type=int,
        default=0,
        help="Max number of items to keep when flattening lists (0 = unbounded, keep all; default: 0).",
    )
    parser.add_argument(
        "--log-file", default=None, metavar="FILE",
        help="Also write timestamped run logs to FILE.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> None:
    args = parse_args(argv)
    _configure_logging(args.log_file)
    logger.info("Starting trace export: %s", args.path)

    if args.batch:
        if args.jobs < 1:
            raise SystemExit("--jobs must be at least 1")
        source = Path(args.path)
        if source.is_dir():
            paths = sorted(source.rglob("*.json") if args.recursive else source.glob("*.json"))
        else:
            paths = [Path(p) for p in sorted(glob.glob(args.path))]
            if not paths and source.is_file():
                paths = [source]
        paths = [p for p in paths if p.is_file() and p.suffix.lower() == ".json"]
        if not paths:
            raise SystemExit(f"No JSON trace files found for: {args.path}")

        output_dir = Path(args.output)
        output_dir.mkdir(parents=True, exist_ok=True)
        tasks = []
        for trace_path in paths:
            if args.property_file and source.is_dir():
                relative = trace_path.relative_to(source).with_suffix("")
                safe_stem = "__".join(relative.parts)
                output_path = output_dir / f"{safe_stem}.smt2"
            else:
                output_path = output_dir / f"{trace_path.stem}.smt2"
            tasks.append((str(trace_path), str(output_path), args.array_mode,
                          args.max_list_items, args.bound,
                          args.property_file, args.property_encoding))

        failures = []
        property_file_count = 0
        with ProcessPoolExecutor(max_workers=min(args.jobs, len(tasks))) as pool:
            pending = [pool.submit(_process_trace, task) for task in tasks]
            for future in as_completed(pending):
                path, error = future.result()
                if error:
                    failures.append(path)
                    logger.error("Failed to process %s: %s", path, error)
                elif args.property_file:
                    property_file_count += 1
                    logger.info("Generated property file for %s", path)
                else:
                    logger.info("Exported trace %s", path)
        if args.property_file and property_file_count:
            logger.info("Generated %s property file(s) under %s", property_file_count, output_dir)
        if failures:
            raise SystemExit(f"{len(failures)} of {len(paths)} traces failed")
        logger.info("Batch complete: %s trace(s)", len(paths))
        return

    opts = TraceOptions(
        array_mode=ArrayMode(args.array_mode),
        max_list_items=args.max_list_items,
    )

    if args.property_file:
        from custom_property import compile_property_from_json
        logger.info("Loading mapped property fields: %s", args.path)
        started = time.perf_counter()
        stats = compile_property_from_json(
            args.path, Path(args.property_file), Path(args.output), opts, args.bound,
            args.property_encoding,
        )
        logger.info("Generated property for %s trace steps in %.2f seconds",
                    stats["trace_steps"], time.perf_counter() - started)
        logger.info("%s: checked=%s missing=%s non_finite=%s query=%s",
                    stats['property'], stats['checked_steps'], stats['missing_steps'],
                    stats['non_finite_steps'], stats['smt_file'])
        if stats["witness_smt_file"]:
            logger.info("Witness query: %s", stats['witness_smt_file'])
        logger.info("Export complete")
        return

    logger.info("Loading: %s", args.path)
    load_started = time.perf_counter()
    ts = from_json(args.path, opts=opts)
    logger.info("Loaded and aligned %s trace steps in %.2f seconds",
                len(ts.trace), time.perf_counter() - load_started)
    bound = args.bound if args.bound is not None else ts.profile.num_steps - 1

    ts.to_smtlib(args.output, bound=bound)
    logger.info("Done: wrote %s", args.output)


if __name__ == "__main__":
    main()
