from pathlib import Path
from itertools import combinations
cases={(8,4), (9,4), (9,3), (10,3)}
seen={}
for row in Path('rim-apex-k5-spasm-witnesses.txt').read_text().splitlines()[1:]:
    if row.startswith('['):
        r,k = map(int,row.strip('[]').split('/'))
        assert (r,k) in cases and (r,k) not in seen
        seen[r,k]=set()
        continue
    tag,word=row.split()
    mask=int(tag,16); colors=list(map(int,word))
    spoke={i for i in range(r) if (mask>>i)&1}
    assert len(colors)==r and mask < 1<<r and len(spoke)==k
    assert set(colors) <= set(range(5)) and all(colors[i] for i in spoke)
    assert k<4 or 0 not in colors
    actual={tuple(sorted((colors[i],colors[(i+1)%r]))) for i in range(r)}|{(0,colors[i]) for i in spoke}
    assert actual==set(combinations(range(5),2))
    assert mask not in seen[r,k]
    seen[r,k].add(mask)
assert set(seen)==cases
for (r,k),m in seen.items():
    assert m=={sum(1<<i for i in s) for s in combinations(range(r),k)}
print('400 shipped ordered witness rows independently validated, no missing profiles')
