from ast import literal_eval
from collections import Counter
from pathlib import Path
import sys

path = Path(sys.argv[1])
seen = set()
count = Counter()
reported = {}
completed = []
for line in path.read_text().splitlines():
    if line.startswith("complete"):
        completed.append(int(line.split()[1]))
        continue
    s, m, kind, rem = line.split(maxsplit=3)
    s,m = int(s),int(m)
    if kind == "count":
        assert (s,m) not in reported
        reported[s,m] = int(rem)
        continue
    A, w = rem.split("] ")
    A = tuple(literal_eval(A+"]"))
    x,y,p,z = literal_eval(w)
    assert A not in seen
    seen.add(A)
    count[s,m] += 1
    span = set(range(1,m+1))
    assert all(1 <= l <= r <= m for l,r in A)
    assert len(set(A)) == len(A)
    assert {l for l,r in A} == {r for l,r in A} == span
    mid = [(l,r) for l,r in A if l>1 and r<m]
    assert 1 <= s <= 8 and len(mid) == s
    assert (a:=max(l for l,r in mid)) <= (b:=min(r for l,r in mid))
    assert m+b-a <= 2*((2*s+1)//3)+3
    assert x!=y and x[1]>=y[0] and y[1]>=x[0]
    assert z <= 3*p <= 2*z
    for j,(l,r) in enumerate(A):
        for l2,r2 in A[j+1:]:
            if l==l2 and r2==r+1:
                assert sum(u==r2 for u,v in A) != 1
            if r==r2 and l2==l+1:
                assert sum(v==l for u,v in A) != 1
    print(s,m,len(A),A.index(x),A.index(y),p,z)
    print(*[i for e in A for i in e])
assert dict(count) == reported
assert completed == list(range(1,9))
print(len(seen),sorted(count.items()), file=sys.stderr)
