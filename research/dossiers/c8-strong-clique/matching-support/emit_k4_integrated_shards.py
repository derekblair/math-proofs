"""Build Lean stock, route, and atlas-identity checks for bounded chart ranges."""
from collections import defaultdict
from pathlib import Path
from subprocess import check_output
import argparse
import sys

p = argparse.ArgumentParser()
p.add_argument("charts", type=Path)
p.add_argument("start", type=int)
p.add_argument("end", type=int)
p.add_argument("--shard-size", type=int, default=12)
a = p.parse_args()
rows = [list(map(int, line.split(";")[0].split()[2:]))
        for line in a.charts.read_text().splitlines()]
assert len(rows) == 2637 and all(len(row) == 8 for row in rows)
assert 0 <= a.start < a.end <= len(rows) and 1 <= a.shard_size <= 24

def tree(data):
    if len(data) == 1:
        return f"(ChartTree.leaf {data[0]})"
    m = len(data)//2
    return f"(ChartTree.fork {m} {tree(data[:m])} {tree(data[m:])})"

print("namespace C8Skeleton")
print("set_option maxHeartbeats 0")
print("set_option maxRecDepth 50000")
print("def supportTree : ChartTree := "+tree(rows))
print("theorem checkedTreeValid : supportTree.valid = true := by decide +kernel")
print("end C8Skeleton")
scopes = {
    0: (6,7,8), 1: (6,7,8), 2: (6,7), 286: (6,),
    557: (6,7,8), 690: (6,7,8), 691: (6,7,8), 704: (6,7,8),
    1717: (6,7,8), 1772: (6,7), 1821: (6,), 1860: (6,7,8),
    2342: (6,), 2571: (6,), 2621: (6,7), 2625: (6,7),
}
by_cap = defaultdict(list)
for i, caps in scopes.items():
    for cap in caps:
        by_cap[cap].append(rows[i])
print("namespace C8Skeleton.ContactMask")
print("def fullRoutingBank : FourExceptions := ⟨"+
      ", ".join(str(by_cap[cap]) for cap in range(6,9))+"⟩")
print("end C8Skeleton.ContactMask")

emit = Path(__file__).with_name("emit_k4_regular_checked.py")
for s in range(a.start, a.end, a.shard_size):
    e = min(s+a.shard_size, a.end)
    print(check_output([sys.executable,"-B",str(emit),str(a.charts),str(s),str(e)],text=True))
    rowsName = f"pairedNumericRows{s}To{e}"
    print("namespace C8Skeleton.ContactMask")
    print("set_option maxHeartbeats 0")
    print("set_option maxRecDepth 50000")
    print(f"theorem alignShard{s}To{e} : alignFourRows supportTree {s} {rowsName} = true := by decide +kernel")
    print(f"theorem routeShard{s}To{e} : {rowsName}.all (fourRowRouted fullRoutingBank) = true := by decide +kernel")
    print(f"#print axioms alignShard{s}To{e}")
    print(f"#print axioms routeShard{s}To{e}")
    print("end C8Skeleton.ContactMask")
