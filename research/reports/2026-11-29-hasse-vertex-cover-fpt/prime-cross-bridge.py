"""Supply the complete exact prime histogram table for the stitched replay."""
import json
import sys
from importlib import import_module
from pathlib import Path

F = import_module("prime-cross-moment-oracle")

if __name__ == "__main__":
    requests, output = map(Path, sys.argv[1:])
    result = {}
    log = F.Counter()
    for key in json.loads(requests.read_text()):
        Q, populations, first = json.loads(key)
        result[key] = list(map(str, F.Oracle(Q, populations, log).histogram(first)))
    output.write_text(json.dumps(result))
    print(len(result), "scalable calls", dict(log))
