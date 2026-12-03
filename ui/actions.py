import glob
import os
from pathlib import Path
import signal
import shutil
import subprocess
import sys
import threading
from time import perf_counter

from tkinter import filedialog


class Actions:
    def __init__(self, master):
        self.master = master
        self._stop_requested = threading.Event()
        self._process_lock = threading.Lock()
        self._process = None

    def browse_input(self):
        if self.master.batch_var.get():
            path = filedialog.askdirectory(title="Select trace folder")
        else:
            path = filedialog.askopenfilename(title="Select trace file", filetypes=[("JSON files", "*.json")])
        if path:
            self.master.path_var.set(path)

    def browse_output(self):
        if self.master.batch_var.get():
            path = filedialog.askdirectory(title="Select output folder")
        else:
            path = filedialog.asksaveasfilename(
                title="Save SMT-LIB file", defaultextension=".smt2",
                filetypes=[("SMT-LIB files", "*.smt2"), ("All files", "*.*")],
            )
        if path:
            self.master.output_var.set(path)

    def browse_property(self):
        path = filedialog.askopenfilename(title="Select property JSON", filetypes=[("JSON files", "*.json")])
        if path:
            self.master.property_var.set(path)

    def stop(self):
        self._stop_requested.set()
        self.master.stop_button.configure(state="disabled")
        self.master.status_var.set("Stopping…")
        self._append_output("Stopping current process…\n")
        with self._process_lock:
            process = self._process
        if process is not None:
            self._terminate_process(process)

    def run(self, check_sat=False):
        source = self.master.path_var.get().strip()
        output = self.master.output_var.get().strip()
        if not source or not output:
            self._show_error("Choose an input and output path.")
            return

        solver = self.master.solver_var.get().strip()
        if check_sat and not shutil.which(solver):
            self._show_error(f"{solver} was not found on PATH. Install it or choose another solver.")
            return

        jobs = self.master.jobs_var.get().strip() or "1"
        bound = self.master.bound_var.get().strip()
        max_items = self.master.max_items_var.get().strip() or "0"
        try:
            if int(jobs) < 1:
                raise ValueError("Jobs must be at least 1")
            if bound and bound.lower() not in {"full", "full trace", "auto"}:
                if int(bound) < 0:
                    raise ValueError("Bound must be zero or greater")
            if int(max_items) < 0:
                raise ValueError("Max list items must be zero or greater")
        except ValueError as exc:
            self._show_error(f"Invalid options: {exc}")
            return

        property_file = self.master.property_var.get().strip()
        if property_file and not Path(property_file).is_file():
            self._show_error(f"Property file not found: {property_file}")
            return

        args = [source, "--output", output, "--array-mode", self.master.array_mode_var.get(),
                "--jobs", jobs, "--max-list-items", max_items]
        if self.master.batch_var.get():
            args.append("--batch")
            if self.master.recursive_var.get():
                args.append("--recursive")
        if bound and bound.lower() not in {"full", "full trace", "auto"}:
            args.extend(["--bound", bound])
        if property_file:
            args.extend(["--property-file", property_file])
            property_encoding = self.master.property_encoding_var.get().strip()
            if property_encoding != "auto":
                args.extend(["--property-encoding", property_encoding])

        batch_mode = self.master.batch_var.get()
        recursive = self.master.recursive_var.get()
        trace_count = len(self._input_traces(source, recursive)) if batch_mode else 1
        self._stop_requested.clear()
        self.master.run_button.configure(state="disabled")
        self.master.check_button.configure(state="disabled")
        self.master.clear_button.configure(state="disabled")
        self.master.stop_button.configure(state="normal")
        self.master.log.delete("1.0", "end")
        self.master.status_var.set("Starting CLI…")
        if batch_mode and trace_count:
            self.master.progress.configure(mode="determinate")
            self.master.progress.set(0)
        else:
            self.master.progress.configure(mode="indeterminate")
            self.master.progress.start()

        worker = threading.Thread(
            target=self._run_cli,
            args=(args, source, output, property_file, check_sat, solver, trace_count,
                  batch_mode, recursive),
            daemon=True,
        )
        worker.start()

    def _run_cli(self, args, source, output, property_file, check_sat, solver, trace_count,
                 batch_mode, recursive):
        script = Path(__file__).resolve().parents[1] / "main.py"
        command = [sys.executable, str(script), *args]
        self.master.after(0, self._append_output, "$ " + " ".join(command) + "\n")
        process_error = False
        processed = 0
        process = None
        try:
            process = self._start_process(
                command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, bufsize=1,
            )
            assert process.stdout is not None
            for line in process.stdout:
                self.master.after(0, self._append_output, line)
                if "Processing trace:" in line or "Generated property file for " in line:
                    processed += 1
                    self.master.after(0, self._update_progress, processed, trace_count,
                                      f"Processed {processed} of {trace_count} traces")
                elif "Failed to process " in line:
                    processed += 1
                    self.master.after(0, self._update_progress, processed, trace_count,
                                      f"Processed {processed} of {trace_count} traces")
            process_error = process.wait() != 0 and not self._stop_requested.is_set()
        except OSError as exc:
            process_error = True
            self.master.after(0, self._append_output, f"Could not start CLI: {exc}\n")
        finally:
            self._clear_process(process)

        if check_sat and not process_error and not self._stop_requested.is_set():
            files = self._generated_files(source, output, property_file, batch_mode, recursive)
            if not files:
                process_error = True
                self.master.after(0, self._append_output, "No generated SMT-LIB files were found to check.\n")
            for index, smt_file in enumerate(files, start=1):
                if self._stop_requested.is_set():
                    break
                self.master.after(0, self._update_progress, index - 1, len(files),
                                  f"Checking {index} of {len(files)} with {solver}…")
                solver_command = [solver]
                if solver == "cvc5" and "(as const" in smt_file.read_text():
                    solver_command.extend(["--arrays-exp", "--sat-solver=minisat"])
                solver_command.append(str(smt_file))
                self.master.after(0, self._append_output,
                                  f"$ time {' '.join(solver_command)}\n")
                process = None
                try:
                    started = perf_counter()
                    process = self._start_process(
                        solver_command, stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE, text=True,
                    )
                    stdout, stderr = process.communicate()
                    elapsed = perf_counter() - started
                    solver_status = next(
                        (line.strip() for line in stdout.splitlines()
                         if line.strip() in {"sat", "unsat", "unknown"}),
                        "",
                    )
                    all_output = f"{stdout}\n{stderr}"
                    expected_no_model = solver_status == "unsat" and any(
                        message in all_output.lower()
                        for message in ("model is not available", "cannot get value")
                    )
                    if expected_no_model:
                        solver_output = "\n".join(
                            line for line in all_output.splitlines()
                            if "model is not available" not in line.lower()
                            and "cannot get value" not in line.lower()
                        )
                    else:
                        solver_output = stdout or stderr
                    if solver_output and not solver_output.endswith("\n"):
                        solver_output += "\n"
                    self.master.after(0, self._append_output, solver_output)
                    self.master.after(0, self._append_output,
                                      f"Elapsed: {elapsed:.3f} seconds\n")
                    if (process.returncode and not expected_no_model
                            and not self._stop_requested.is_set()):
                        process_error = True
                except OSError as exc:
                    process_error = True
                    self.master.after(0, self._append_output, f"Could not run {solver}: {exc}\n")
                    break
                finally:
                    self._clear_process(process)

        stopped = self._stop_requested.is_set()
        status = "Stopped" if stopped else "Finished with errors" if process_error else "Complete"
        self.master.after(0, self._finish, status, process_error and not stopped)

    def _start_process(self, command, **kwargs):
        process = subprocess.Popen(
            command, start_new_session=(os.name == "posix"), **kwargs,
        )
        with self._process_lock:
            self._process = process
            should_stop = self._stop_requested.is_set()
        if should_stop:
            self._terminate_process(process)
        return process

    def _clear_process(self, process):
        if process is None:
            return
        with self._process_lock:
            if self._process is process:
                self._process = None

    @staticmethod
    def _terminate_process(process):
        if process.poll() is not None:
            return
        try:
            if os.name == "posix":
                os.killpg(process.pid, signal.SIGTERM)
            else:
                process.terminate()
        except OSError:
            try:
                process.terminate()
            except OSError:
                pass

    def _input_traces(self, source, recursive):
        source_path = Path(source)
        if source_path.is_dir():
            traces = source_path.rglob("*.json") if recursive else source_path.glob("*.json")
            return sorted(path for path in traces if path.is_file())
        matches = sorted(glob.glob(source))
        paths = [Path(item) for item in matches]
        if not paths and source_path.is_file():
            paths = [source_path]
        return [path for path in paths if path.is_file() and path.suffix.lower() == ".json"]

    def _generated_files(self, source, output, property_file, batch_mode, recursive):
        source_path = Path(source)
        output_path = Path(output)
        if batch_mode:
            traces = self._input_traces(source, recursive)
            files = []
            for trace in traces:
                if property_file and source_path.is_dir():
                    name = "__".join(trace.relative_to(source_path).with_suffix("").parts)
                else:
                    name = trace.stem
                files.append(output_path / f"{name}.smt2")
        else:
            files = [output_path]
        if property_file:
            # The witness file contains the same query plus get-value commands,
            # so checking both files would repeat the expensive Z3 solve.
            queries = []
            for file in files:
                witness = file.with_name(file.stem + "_witness" + file.suffix)
                queries.append(witness if witness.is_file() else file)
            files = queries
        return [file for file in files if file.is_file()]

    def _update_progress(self, done, total, status):
        if total > 0:
            self.master.progress.stop()
            self.master.progress.configure(mode="determinate")
            self.master.progress.set(min(done / total, 1))
        self.master.status_var.set(status)

    def _finish(self, status, failed):
        self.master.progress.stop()
        self.master.progress.configure(mode="determinate")
        self.master.progress.set(1 if not failed and status != "Stopped" else 0)
        self.master.status_var.set(status)
        self.master.run_button.configure(state="normal")
        self.master.check_button.configure(state="normal")
        self.master.stop_button.configure(state="disabled")
        self.master.clear_button.configure(state="normal")

    def _append_output(self, text):
        if text:
            self.master.log.insert("end", text)
            self.master.log.see("end")

    def _show_error(self, message):
        self.master.status_var.set(message)
        self.master.log.delete("1.0", "end")
        self.master.log.insert("end", message + "\n")

    def clear_log(self):
        self.master.log.delete("1.0", "end")
        self.master.progress.stop()
        self.master.progress.configure(mode="determinate")
        self.master.progress.set(0)
        self.master.status_var.set("Ready")
