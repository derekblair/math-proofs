from itertools import combinations, permutations
from pathlib import Path
def span(X):
    A={0}
    for x in X: A|={x^y for y in A}
    return A
P={frozenset(span(x)-{0}) for x in combinations(range(1,16),3) if len(span(x))==8}
assert len(P)==15
L={frozenset((a,b,a^b)) for a,b in combinations(range(1,16),2)}
assert len(L)==35
maps=[]
for B in permutations(range(1,16),4):
    if len(span(B))!=16:continue
    v=[0]
    for x in B:v += [y^x for y in v]
    maps.append(v)
assert len(maps)==20160
checked={k:set() for k in (6,7,8)}
for line in Path('w13-rank7-six-matroid-1352.log').read_text().splitlines():
    s=line.split()
    if len(s)>=3 and s[0]=='support' and s[2]=='4':
        checked[int(s[1])].add(tuple(sorted(map(int,s[3:]))))
for k,T in checked.items():
    A=set()
    for H in combinations(range(1,16),k):
        S=set(H)
        if len(span(H))!=16 or any(len(S&p)>=5 for p in P):continue
        lines=[t for t in L if t<=S]
        if any(a&b for a,b in combinations(lines,2)):continue
        A.add(H)
    print('size',k,'remaining supports',len(A),'replay representatives',len(T))
    pool=A.copy()
    for H in sorted(A):
        if H not in pool:continue
        orbit={tuple(sorted(g[x] for x in H)) for g in maps}
        assert orbit<=A
        o=orbit&T
        assert o, (k,H)
        print('orbit',len(orbit),list(H),'covered',min(o) if o else None)
        pool-=orbit
    assert not pool
