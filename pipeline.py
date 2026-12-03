import json

from generic_ts import GenericTransitionSystem
from profiles import profile_trace
from trace import TraceOptions, build_trace


def from_json(path: str, opts: TraceOptions | None = None) -> GenericTransitionSystem:
    opts = opts or TraceOptions()
    with open(path) as source:
        data = json.load(source)
    trace = build_trace(data, opts)
    return GenericTransitionSystem(profile_trace(trace), trace=trace, model_time=True)
