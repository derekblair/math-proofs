from collections import Counter,defaultdict
from itertools import combinations_with_replacement,product
from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory

P=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    root=str(Path(td)/'root')
    rows=str(Path(td)/'rows')
    run(['c++','-O3','-std=c++20',str(P/'rank-six-t10-root.cpp'),'-o',root],check=True)
    run(['c++','-O3','-std=c++20',str(P/'rank-six-t10-r3-m26-lowrows.cpp'),'-o',rows],check=True)
    means=check_output([root,'2','3'],text=True).splitlines()
    raw=check_output([rows,'6'],text=True).splitlines()
assert len(means)==4
for line in means:
    W=list(map(int,line.split()))
    A=[W[i:i+8] for i in range(0,64,8)]
    G=[i for i,v in enumerate(A) if (v[0]+8)%3]
    assert len(G)==1 and Counter(A[G[0]])=={-10:2,-6:6}
    outside={i^G[0]:Counter(v) for i,v in enumerate(A) if i!=G[0]}
    assert Counter(tuple(sorted(v.items())) for v in outside.values())=={
        ((-8,8),):4,((-14,2),(-2,6)):3}
    assert any(all(outside[i]=={-8:8} for i in outside if (i&p).bit_count()%2)
               for p in range(1,8))

local=defaultdict(set)
for v in product((-14,-6,2,10),repeat=4):
    y=sum(v)//4;m=sum(t in (-6,2) for t in v)
    a=tuple(sorted(abs(sum(t*(-1)**((i&j).bit_count()) for i,t in enumerate(v)))//4
                   for j in (1,2,3)))
    local[y,m].add(a)
assert {q:a for q,a in local.items() if q[0] in (-10,-6)}=={
    (-10,1):{(4,4,4)},(-10,2):{(0,0,4)},
    (-6,1):{(4,4,8)},(-6,2):{(0,0,8)},(-6,3):{(0,4,4)},(-6,4):{(0,0,0)},
}
assert {q:a for q,a in local.items() if q[0] in (-14,-8,-2)}=={
    (-14,0):{(0,0,0)},(-8,0):{(6,6,6)},(-8,2):{(2,2,6)},(-8,3):{(2,2,2)},
    (-2,0):{(0,0,12)},(-2,2):{(0,4,8)},(-2,3):{(4,4,4)},(-2,4):{(0,0,4)},
}

D=[tuple(map(int,l.split()[1:7])) for l in raw if l.startswith('tuple')]
assert len(D)==17 and len(set(D))==17
for k,e,w,b,h,z in D:
    assert 5<=k+e<=6 and z>=1
    if k+e==5:assert z>=2
assert [int(l.split()[-1]) for l in raw if l.startswith('H terms')]==[
    0,0,15360,359040,4622400,8192,213504,3240960,8640]

n=0
for Q in combinations_with_replacement(D,3):
    k,e,w,b,h,z=map(sum,zip(*Q))
    if w!=96:continue
    n+=1
    # This already fails before the inside-extra checks.
    assert not any(2*r+3*s+t==e and h==18-r-s-t and k+2*r+3*s+4*t<=18
                   for r,s,t in product(range(10),repeat=3)),Q
assert n==4
print('17 row profiles; four weight-96 triples; none fits the exterior budgets')
