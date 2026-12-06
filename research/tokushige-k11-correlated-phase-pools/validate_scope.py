from pathlib import Path
import sys
res,split,one,pair=map(Path,sys.argv[1:])
counts={q:int(b) for q,b in map(str.split,res.read_text().splitlines())}
used={l.split()[1] for l in split.read_text().splitlines() if l.split()[0] in ('one','23')}
weights=[]
for p in (one,pair):
    n=w=0
    for l in p.read_text().splitlines():
        q,b,*_=l.split()
        assert counts[q]==int(b) and q not in used
        used.add(q);n+=1;w+=int(b)
    weights.append((n,w))
assert weights==[(9,55224),(19,348840)]
print('disjoint positive counts:', weights)
