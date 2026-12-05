"""Independent exact terminal re-root check for the 28 relaxed rows."""
from itertools import permutations
from collections import defaultdict
from pathlib import Path
R=(1<<16)-1
def unpack(xs):return frozenset(i for j,w in enumerate(xs) for i in range(64*j,64*j+64) if w>>(i%64)&1)
def rich(X):return any(sum(x//16==i for x in X)==16 or sum(x%16==i for x in X)==16 for i in range(16))
def palette(v):
    a=[(v>>(4+i)&1)*2+(v>>i&1) for i in range(4)]
    return a+[1^a[0]^a[1]^a[2]^a[3]]
def pack(a):
    assert a[0]^a[1]^a[2]^a[3]^a[4]==1
    return sum(((x&1)+8*(x&2))<<i for i,x in enumerate(a[:4]))
def perm(p,v):
    z=[0]*5
    for i,a in enumerate(palette(v)):z[p[i]]=a
    return pack(z)
perms=[[perm(p,i) for i in range(256)] for p in permutations(range(5))]
def fork(A,B):
    R=set()
    one=(0,2,1,3); two=(0,3,2,1);swap=(0,1,3,2)
    for a in A:
        aa=palette(a)
        for b in B:
            x=[one[i]^two[j] for i,j in zip(aa,palette(b))]
            R.add(pack(x)); R.add(pack([swap[j] for j in x]))
    return frozenset(R)

known=defaultdict(set)
big0=set()
rows=Path('RELAXED-GHOSTS.txt').read_text().splitlines()
assert len(rows)==28
for row in rows:
    Q=list(map(lambda x:int(x,16),row.split()))
    X,Y=unpack(Q[:4]),unpack(Q[4:8])
    assert rich(X) != rich(Y)
    if not rich(X):X,Y=Y,X
    assert len(X)>=188
    yp={frozenset(p[j] for j in Y) for p in perms}
    if len(Y)>8:big0.add(min(yp,key=lambda x:tuple(sorted(x))))
    for p in perms:known[frozenset(p[j] for j in Y)].add(frozenset(p[j] for j in X))
assert len(big0)==2
big=[q for q in known if len(q)>8]
ix=defaultdict(set)
for k,ss in known.items():
    for s in ss:ix[s].add(k)
seen=solutions=0
for a in big0:
    for b in big:
        cset=ix[fork(a,b)]
        for c in cset:
            if fork(b,c) not in known[a]:continue
            seen+=1
            if fork(a,c) in known[b]:solutions+=1
assert seen==solutions==0
print(f'{len(rows)} literal oriented pair representatives; {sum(map(len,known.values()))} labeled pairs; {len(known)} thin arm profiles; all {len(big0)*len(big)*len(known)} possible triples ruled out.')
