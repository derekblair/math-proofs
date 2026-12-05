#!/usr/bin/env python3
"""Literal set-based independent guard and pair-incidence audit."""
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json,sys
E=list(combinations(range(8),2))
S=[3,5,6,9,10,12]
de=lambda s,b:24+2*S.index(s)+b
sig=lambda p:36+p
points=[0]*8+[1<<p for p in range(4) for _ in range(4)]+[s for s in S for _ in range(2)]+[15^(1<<p) for p in range(4)]
def blocks(s,r):
    exterior=[]
    for p,x in enumerate(s['complementMatchingMasks']):
        for i,(u,v) in enumerate(e for k,e in enumerate(E) if x>>k&1):
            exterior.append([u,v,8+4*p+i,sig(p)])
    for j,x in enumerate(s['rectangleCodes']):
        t=[3,5,9][j]
        for i in range(4):
            u,v=E[(x>>(5*i))&31]
            exterior.append([u,v,de(t,i//2),de(15^t,i%2)])
    for x in r['lines']:
        a=x['points']
        if x['kind']=='0112':
            u,d,v,w=a;exterior.append([u,de(d//2,d%2),8+v,8+w])
        else:
            assert x['kind']=='1111'
            exterior.append([u+8 for u in a])
    shared={s:{de(s,0),de(s,1),*(sig(p) for p in range(4) if not s>>p&1)} for s in S}
    lines=exterior+list(shared.values())
    for p in range(4):
        Q=[q for q in range(4) if q!=p]
        local=[(i//2,i%2,(i//2)^(i%2)) for i in range(4)]
        for i,t in enumerate(local):
            lines.append([8+4*p+i,*(de((1<<p)|(1<<q),t[j]) for j,q in enumerate(Q))])
        for j,q in enumerate(Q):
            for b in (0,1):
                lines.append([de((1<<p)|(1<<q),b),sig(q),*[8+4*p+i for i,t in enumerate(local) if t[j]!=b]])
    assert len(exterior)==84 and len(lines)==130
    assert all(len(set(L))==4 for L in lines)
    assert Counter(e for L in lines for e in combinations(sorted(L),2))==Counter(combinations(range(40),2))
    for p in range(4):assert sum(all(points[x]>>p&1 for x in L) for L in lines)==13
    return [frozenset(l) for l in exterior],shared
def independent(s,r):
    exterior,shared=blocks(s,r)
    domains=[]
    for x in [3,5,9]:
        universe=frozenset(range(40))-shared[x]-shared[15^x]
        assert len(universe)==32
        # Lexicographically first uncovered point only (the JS chooses minimum degree).
        options=[tuple(B for B in exterior if v in B and B<=universe) for v in range(40)]
        def rec(left,rows):
            if not left:
                yield frozenset(rows);return
            for b in options[min(left)]:
                if b<=left:yield from rec(left-b,rows+[b])
        domain=list(rec(universe,[]))
        assert len(set(domain))==len(domain) and all(len(o)==8 for o in domain)
        domains.append(domain)
        if not domain:return dict(status='no-opposite-cover',counts=list(map(len,domains)))
    ok=any(max(len(a&b),len(a&c),len(b&c))<=1 for a,b,c in product(*domains))
    return dict(status='compatible' if ok else 'no-compatible-opposite-cover',counts=list(map(len,domains)))
if __name__=='__main__':
    seeds,ranges=[list(map(json.loads,Path(a).read_text().splitlines())) for a in sys.argv[1:3]]
    for d in ranges:
        if d['status']=='exterior':
            print(json.dumps(dict(i=d['i'],**independent(seeds[d['i']-int(sys.argv[3])],d)),separators=(',',':')))
