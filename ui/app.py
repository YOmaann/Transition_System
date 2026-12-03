import os
import customtkinter as ctk
from ui.context import Solver


ctk.set_appearance_mode("dark")


class App(ctk.CTk):
    def __init__(self):
        super().__init__()
        self.title("Trace to SMT")
        self.geometry("900x620")
        self.minsize(720, 500)

        self.grid_columnconfigure(0, weight=1)
        self.grid_rowconfigure(1, weight=1)

        self.config_frame = ctk.CTkFrame(self, corner_radius=10)
        self.config_frame.grid(row=0, column=0, padx=12, pady=12, sticky="ew")
        self.config_frame.grid_columnconfigure(1, weight=1)

        ctk.CTkLabel(self.config_frame, text="Trace to SMT", font=ctk.CTkFont(size=20, weight="bold")).grid(
            row=0, column=0, columnspan=3, padx=16, pady=(14, 8), sticky="w"
        )
        self.path_var = ctk.StringVar(value="./example/test.json")
        self.output_var = ctk.StringVar(value="output.smt2")
        self.bound_var = ctk.StringVar(value="Full trace")
        self.array_mode_var = ctk.StringVar(value="truncate")
        self.max_items_var = ctk.StringVar(value="0")
        self.jobs_var = ctk.StringVar(value=str(max(1, os.cpu_count() or 1)))
        self.batch_var = ctk.BooleanVar(value=False)
        self.recursive_var = ctk.BooleanVar(value=False)
        self.property_var = ctk.StringVar()
        self.property_encoding_var = ctk.StringVar(value="auto")
        self.solver_var = ctk.StringVar(value=Solver.Z3.value)

        self._path_row(1, "Trace / folder", self.path_var, "Browse…", "browse_input")
        self._path_row(2, "Output file / folder", self.output_var, "Browse…", "browse_output")
        self._path_row(3, "Property JSON (optional)", self.property_var, "Browse…", "browse_property")

        options = ctk.CTkFrame(self.config_frame, fg_color="transparent")
        options.grid(row=4, column=0, columnspan=3, padx=12, pady=8, sticky="ew")
        for column in (1, 3, 5):
            options.grid_columnconfigure(column, weight=1)
        self.batch_checkbox = ctk.CTkCheckBox(
            options, text="Batch folder", variable=self.batch_var,
            command=self._toggle_batch_options,
        )
        self.batch_checkbox.grid(row=0, column=0, padx=5, pady=5, sticky="w")
        self.recursive_checkbox = ctk.CTkCheckBox(
            options, text="Include subfolders", variable=self.recursive_var,
        )
        self.recursive_checkbox.grid(row=0, column=1, padx=5, pady=5, sticky="w")
        self._toggle_batch_options()
        ctk.CTkLabel(options, text="Bound").grid(row=0, column=2, padx=(12, 4), sticky="e")
        ctk.CTkEntry(options, textvariable=self.bound_var, width=90).grid(
            row=0, column=3, padx=4, pady=5, sticky="ew"
        )
        ctk.CTkLabel(options, text="Array mode").grid(row=1, column=0, padx=5, pady=5, sticky="w")
        ctk.CTkOptionMenu(options, variable=self.array_mode_var,
                          values=["truncate", "crossproduct", "intact"], width=130).grid(
                              row=1, column=1, padx=4, pady=5, sticky="ew"
                          )
        ctk.CTkLabel(options, text="Max list items").grid(row=1, column=2, padx=(12, 4), sticky="e")
        ctk.CTkEntry(options, textvariable=self.max_items_var, width=70).grid(
            row=1, column=3, padx=4, pady=5, sticky="ew"
        )
        ctk.CTkLabel(options, text="Jobs").grid(row=1, column=4, padx=(12, 4), sticky="e")
        ctk.CTkEntry(options, textvariable=self.jobs_var, width=60).grid(
            row=1, column=5, padx=(4, 8), pady=5, sticky="ew"
        )
        ctk.CTkLabel(options, text="SAT solver").grid(row=2, column=0, padx=5, pady=5, sticky="w")
        ctk.CTkOptionMenu(options, variable=self.solver_var,
                          values=[solver.value for solver in Solver], width=130).grid(
                              row=2, column=1, padx=4, pady=5, sticky="ew"
                          )
        ctk.CTkLabel(options, text="Property encoding").grid(
            row=2, column=2, padx=(12, 4), pady=5, sticky="e"
        )
        ctk.CTkOptionMenu(
            options, variable=self.property_encoding_var,
            values=["auto", "finite", "quantified"], width=150,
        ).grid(row=2, column=3, columnspan=3, padx=4, pady=5, sticky="ew")

        button_row = ctk.CTkFrame(self.config_frame, fg_color="transparent")
        button_row.grid(row=5, column=0, columnspan=3, padx=16, pady=(4, 14), sticky="ew")
        button_row.grid_columnconfigure((0, 1, 2), weight=1)
        self.run_button = ctk.CTkButton(button_row, text="Generate SMT-LIB", height=36)
        self.run_button.grid(row=0, column=0, padx=(0, 5), sticky="ew")
        self.check_button = ctk.CTkButton(button_row, text="Check SAT", height=36)
        self.check_button.grid(row=0, column=1, padx=5, sticky="ew")
        self.stop_button = ctk.CTkButton(button_row, text="Stop", height=36, state="disabled")
        self.stop_button.grid(row=0, column=2, padx=(5, 0), sticky="ew")

        self.trace_frame = ctk.CTkFrame(self, corner_radius=10)
        self.trace_frame.grid(row=1, column=0, padx=12, pady=(0, 12), sticky="nsew")
        self.trace_frame.grid_columnconfigure(0, weight=1)
        self.trace_frame.grid_rowconfigure(1, weight=1)
        ctk.CTkLabel(self.trace_frame, text="Output").grid(row=0, column=0, padx=14, pady=(12, 4), sticky="w")
        self.clear_button = ctk.CTkButton(self.trace_frame, text="Clear", width=64, height=28)
        self.clear_button.grid(row=0, column=1, padx=14, pady=(10, 4), sticky="e")
        self.trace_frame.grid_columnconfigure(1, weight=0)
        self.log = ctk.CTkTextbox(self.trace_frame, wrap="word")
        self.log.grid(row=1, column=0, columnspan=2, padx=12, pady=(0, 12), sticky="nsew")
        self.trace_frame.grid_columnconfigure(0, weight=1)
        self.progress = ctk.CTkProgressBar(self.trace_frame, mode="determinate")
        self.progress.grid(row=2, column=0, columnspan=2, padx=12, pady=(0, 4), sticky="ew")
        self.progress.set(0)
        self.status_var = ctk.StringVar(value="Ready")
        ctk.CTkLabel(self.trace_frame, textvariable=self.status_var, anchor="w").grid(
            row=3, column=0, columnspan=2, padx=12, pady=(0, 10), sticky="ew"
        )

    def _toggle_batch_options(self):
        state = "normal" if self.batch_var.get() else "disabled"
        self.recursive_checkbox.configure(state=state)

    def _path_row(self, row, label, variable, button_text, button_name):
        ctk.CTkLabel(self.config_frame, text=label).grid(row=row, column=0, padx=(16, 8), pady=5, sticky="w")
        ctk.CTkEntry(self.config_frame, textvariable=variable).grid(row=row, column=1, padx=4, pady=5, sticky="ew")
        button = ctk.CTkButton(self.config_frame, text=button_text, width=90)
        button.grid(row=row, column=2, padx=(4, 16), pady=5)
        setattr(self, button_name, button)
