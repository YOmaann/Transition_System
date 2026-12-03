from ui.actions import Actions


class Buttons:
    def __init__(self, master):
        actions = Actions(master)
        master.browse_input.configure(command=actions.browse_input)
        master.browse_output.configure(command=actions.browse_output)
        master.browse_property.configure(command=actions.browse_property)
        master.run_button.configure(command=actions.run)
        master.check_button.configure(command=lambda: actions.run(check_sat=True))
        master.stop_button.configure(command=actions.stop)
        master.clear_button.configure(command=actions.clear_log)
