"""Count exact canonical keys on the first block of each chart 87 residue."""
from collections import Counter
import os
from pathlib import Path
import subprocess

base = Path("k10-12/rep-11-7-87.base").read_bytes()
by = []
for h in range(8):
    p = Path(f"k10-12/checkpoints/87-11-{h}-8-m31-right-three-planes/sealed/block-aaaaaa")
    r = subprocess.run(["bin/orbit-keys","7","73","11","12","11"],
                       input=base+p.read_bytes(),capture_output=True,check=True,
                       env=dict(os.environ,KEY_ONLY="1"))
    rows=r.stdout.splitlines()
    assert len(rows)==8192==len(set(rows))
    by.append(set(rows))
total = sum(map(len,by))
c = Counter(x for s in by for x in s)
assert sum(c.values()) == total == 65536
m = Counter(c.values())
print("distinct within residues", total)
print("union", len(c))
print("repeated", total-len(c))
print("residue-multiplicity histogram", sorted(m.items()))
