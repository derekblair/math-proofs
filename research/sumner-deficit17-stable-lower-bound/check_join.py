import json
from pathlib import Path
a = json.loads(Path("ARITHMETIC.log").read_text())
b = json.loads(Path("OUTWARD.log").read_text())
assert sum(b[k][15] for k in ("center","arm","misses")) == b["related"][15] == int(a["zeroOut"])
positive, zero = int(a["lowerResidual"]), b["misses"][15]
assert (positive, zero) == (1519614,13909481)
assert int(a["all"]) - (positive+zero) == 29245820705
print("stable covered lower bound 29245820705; potentially unresolved at most 15429095")
