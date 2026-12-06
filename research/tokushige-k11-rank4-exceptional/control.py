import ast
import csv
import re
import sys
from pathlib import Path
src = Path("Rank4Exceptional.lean").read_text(encoding="utf-8")
pieces = re.findall(r"def bank(\d+) : List \(List Nat\) := (\[\[.*?\]\])\n", src, re.S)
assert [int(n) for n, _ in pieces] == list(range(15))
packed = [row for _, chunk in pieces for row in ast.literal_eval(chunk)]
laws = [[(k // 2048, k % 2048) for k in law] for law in packed]
exported = []
for ln in Path(sys.argv[1]).read_text().splitlines():
    n, i, *kv = ln.split()
    if n == "10":
        assert int(i) == len(exported)
        exported.append([tuple(map(int, t.split(":"))) for t in kv])
assert laws == exported
assert len(laws) == 238
assert sum(map(len, laws)) == 7983
assert all(sum(w for _, w in law) == 1728 and
           all(w > 0 and p // 35 + p % 35 <= 10 for p, w in law) for law in laws)
with open("RANK4-TABLE.tsv", newline="") as f:
    seq = [tuple(map(int, row)) for row in list(csv.reader(f, delimiter="\t"))[1:]]
assert [(a,b,c) for a,b,c,_ in seq] == [(a,b,24-a-b) for a in range(25) for b in range(25-a)]
for a,b,c,want in seq:
    def fails(p):
        aa, bb = a+p//35, b+p%35
        return not (8 <= aa <= 15 and 8 <= bb <= 15 and 8 <= 34-aa-bb <= 15)
    assert max(sum(w for p,w in law if fails(p)) for law in laws) == want, (a,b,want)
assert sum(w == 1728 for _,_,_,w in seq) == 264
print("PASS: 238 ordered supplied laws / 7,983 positive coefficients; all 325 states, 264 saturating and 61 nonsaturating")
