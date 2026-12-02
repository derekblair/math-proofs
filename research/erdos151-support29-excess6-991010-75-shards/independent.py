import functools
import itertools
import json
import re
from pathlib import Path

E = list(itertools.combinations(range(4), 2))
knot = list(itertools.combinations_with_replacement(range(4), 2))
raw_lines = Path('CENSUS-LOW.log').read_text().splitlines()
words = sorted(w for i in range(4) for w in Path(f'STATUS-GATE{i}.csv').read_text().strip().split(','))
screen=json.loads(Path('SHAPES.json').read_text())
hmap = json.loads(raw_lines[-1].removeprefix('LOW_MIN '))
shapes = json.loads(next(l[l.index('['):] for l in raw_lines if l.startswith('canonical status words ')))
recip = []
for shape in shapes:
    components = [tuple(map(int, z.split(':'))) for z in shape.split(',') if z]
    recip.append((sum(n for n,e in components),sum(e for n,e in components)))
assert len(recip) == 18 and len(set(words)) == len(words) == 75

@functools.lru_cache(None)
def partitions(count,limit,small):
    # Exact sum distribution for nondecreasing excess lengths, repetition allowed.
    if not count:
        return (1,) + (0,)*limit
    out = [0]*(limit+1)
    for first in range(small,limit//count+1):
        for i,ways in enumerate(partitions(count-1,limit-first,first)):
            out[i+first] += ways
    return tuple(out)

@functools.lru_cache(None)
def cycles(left,least=4):
    return 1+sum(cycles(left-z,z) for z in range(least,left+1))

@functools.lru_cache(None)
def matchcount(res,R):
    # First choose multiplicities of unordered endpoint pairs, without any path lengths.
    if R < 0 or sum(res)%2:
        return 0
    def choose(j,v,mults):
        if not any(v):
            dist = [1]+[0]*R
            for x in mults:
                nxt = [0]*(R+1)
                units = partitions(x,R,0)
                for a,left in enumerate(dist):
                    if left:
                        for b,add in enumerate(units[:R+1-a]):
                            nxt[a+b] += left*add
                dist = nxt
            return sum(n*cycles(R-r) for r,n in enumerate(dist))
        if j == len(knot):
            return 0
        u,w = knot[j]
        m = v[u]//2 if u==w else min(v[u],v[w])
        total = 0
        nv = list(v)
        for t in range(m+1):
            total+=choose(j+1,tuple(nv),mults+(t,) if t else mults)
            nv[u]-=1
            nv[w]-=1
        return total
    return choose(0,res,())

actual={}
for W in words:
    H = [sum(a in p and s=='3' for p,s in zip(E,W)) for a in range(4)]
    x, l = W.count('3'), W.count('1')
    groups = [[(0,0)] if c!='0' else [shape for name,shape in zip(shapes,recip) if name in screen[W]] if j==5 else [(n,0) for n in range(4)] for j,c in enumerate(W)]
    row = 0
    for picks in itertools.product(*groups):
        P,d = [sum(p[k] for p in picks) for k in range(2)]
        b = x+d-l
        if b < 0:
            continue
        incidences=[H[a]+sum(picks[j][0] for j,p in enumerate(E) if a in p) for a in range(4)]
        possible=[tuple(int(n)-v for n in row if int(n)>=v) for row,v in zip(hmap[W],incidences)]
        for qv in itertools.product(*possible):
            Q=sum(qv)
            if Q%2 or Q//2 > b or P+Q >25:
                continue
            row+=matchcount(qv,min(b-Q//2,25-P-Q))
    actual[W]=row

seen={}
for i in range(4):
    s=Path(f'PACKET-GATE{i}.log').read_text()
    a={w:int(raw) for w,raw in re.findall(r'^9-9-10-10 statuses (\d+) packet mode 0 raw (\d+)',s,re.M)}
    assert not seen.keys()& a.keys()
    seen.update(a)
assert len(seen)==75 and actual==seen, [w for w in words if actual[w]!=seen.get(w)][:20]
print(f'PASS independent restricted shape endpoint-multiset roster: {len(seen)} words, {sum(seen.values())} normalized rows')
