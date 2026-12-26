from pathlib import Path
from collections import defaultdict
from fractions import Fraction
import sys
D=Path('.')
V=[]
for w,n in map(str.split,(D/'WIDTHS22.txt').read_text().splitlines()):
    rows=[tuple(map(int,l.split())) for l in (D/f'COUNTS/{w}.log').read_text().splitlines()]
    assert len(rows)==int(n) and [k for k,c in rows]==list(range(int(n)))
    V.extend((w,k,c) for k,c in rows)
known={int(x) for f in sys.argv[3:] for x in Path(f).read_text().splitlines()}
need=set()
for p in Path(sys.argv[1]).glob('*.log'):
    for row in p.read_text().splitlines():
        if not row.startswith('MISS '):continue
        q=frozenset(map(int,row.split()[3:]))
        assert all(0<=x<len(V) for x in q)
        if q.isdisjoint(known):need.add(q)
rev=defaultdict(set)
for r in need:
    for i in r:rev[i].add(r)
sel=[];total=0;nonzero=0
while need:
    i=max(rev,key=lambda i:(Fraction(len(rev[i]),V[i][2]+1000),-V[i][2],-i))
    hit=rev[i]
    assert hit
    w,k,c=V[i]
    need.difference_update(hit);sel.append((i,w,k,c,len(hit)))
    total+=c;nonzero+=bool(c)
    for touched in set().union(*hit):
        if touched!=i:rev[touched].difference_update(hit)
    del rev[i]
p=Path(sys.argv[2]);p.write_text(''.join(f'{i}\n' for i,*_ in sel))
p.with_suffix('.roster').write_text(''.join(f'{w} {k} {c} {n}\n' for i,w,k,c,n in sel))
print('selected keys',len(sel),'nonzero',nonzero,'total pairs',total,'distinct pilot signatures covered',sum(g for *_,g in sel))
