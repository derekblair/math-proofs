"""Independent count: enumerate every composition of 22 into 9 nonnegative parts and test
its sorted nonzero parts against the accepted list read from the generated Lean module."""
import re, sys
from collections import Counter
src = open(sys.argv[1]).read()
body = src[src.index("def acceptedShapes7"):src.index("theorem acceptedShapes7_eq")]
acc = {tuple(map(int, m.split(","))) for m in re.findall(r"\[(\d+(?:, \d+)*)\]", body)}
tsv = [l.split("\t")[0] for l in open(sys.argv[2]).read().split("\n") if l.strip()]
alls = {tuple(map(int, t.split(","))) for t in tsv}
def comps(n, k):
    if k == 1:
        yield (n,); return
    for a in range(n + 1):
        for rest in comps(n - a, k - 1):
            yield (a,) + rest
total = hit = hit_all = 0
for c in comps(22, 9):
    total += 1
    sh = tuple(sorted(x for x in c if x))
    hit += sh in acc
    hit_all += sh in alls
print("accepted shapes", len(acc), "tsv shapes", len(alls), "accepted subset of tsv", acc <= alls)
print("profiles", total, "covered by accepted", hit, "covered by tsv", hit_all, "uncovered", total - hit)
