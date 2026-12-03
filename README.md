# Transition System

Convert JSON traces to SMT-LIB and check properties with Z3.

## Setup

```sh
pip install -r requirements.txt
```

## Usage

```sh
python main.py example/test.json
python main.py example/test.json --bound 10 --output output.smt2
python main.py example/new --batch --recursive --jobs 4 --output batch_output
z3 output.smt2
```

Run `python main.py --help` for all options. Common options:

- `--property-file JSON`: compile a property file.
- `--array-mode truncate|crossproduct|intact`: choose array handling (`truncate` by default).
- `--bound N`: limit the trace index included in the query (default: full trace).
- `--batch`, `--recursive`, `--jobs N`: process files in a directory, optionally including subfolders and limiting parallel jobs.
- `--output PATH`: write to a file, or a directory in batch mode.
- `--max-list-items N`: cap list lengths; `0` keeps all items.

To launch GUI, the command is

```
python app_gui.py
```


## Properties

See [example/predicted_actual_path_property.json](example/predicted_actual_path_property.json) for a complete example. Properties define mappings from trace arrays to aliases and an expression, for example:

```json
{
  "mappings": [
    { "array": "ego_vehicle", "variable": "position.x", "alias": "ego_x" },
    { "array": "npc_vehicle", "variable": "position.x", "alias": "npc_x" }
  ],
  "property": { "expression": "(npc_x - ego_x)**2 >= 4" }
}
```

Use `signal[index]` for array access and `forall(i, alias, expression)` or `exists(i, alias, expression)` for bounded quantifiers. `sat` means a counterexample was found; `output_witness.smt2` contains its trace step and mapped values.
