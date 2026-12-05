#!/usr/bin/env python3
"""Exact normalized rank572 chart transports and singleton-partition orbits."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
import hashlib,json,sys
s=json.loads(Path(sys.argv[1]).read_text());mode=sys.argv[2]
if mode not in ('rectangles','incidence'):raise ValueError(mode)
E=list(combinations(range(8),2)); Ei={e:i for i,e in enumerate(E)}
R=[3,5,9];F=[[i for i in range(28) if m>>i&1]for m in s['complementMatchingMasks']]
C=[[r>>(5*i)&31 for i in range(4)]for r in s['rectangleCodes']]
acts=[]
for z in permutations(range(8)):
    g=[Ei[tuple(sorted((z[x],z[y])))]for x,y in E]
    B=[sorted(g[i] for i in f)for f in F]
    if set(map(tuple,B))!=set(map(tuple,F)):continue
    p=[F.index(b) for b in B]
    move=lambda m:sum(1<<p[k] for k in range(4) if m>>k&1)
    A=[R.index(move(m) if move(m) in R else 15^move(m))for m in R]
    twins={}
    good=True
    for i,c in enumerate(C):
        src=R[i]; dst=move(src); j=A[i]
        if set(g[x] for x in c)!=set(C[j]):good=False;break
        if mode=='rectangles':
            t=tuple(C[j].index(g[x]) for x in c)
            G=[]
            for mask in range(4):
                u=tuple(x^mask for x in range(4))
                if dst not in R:u=tuple(2*(x%2)+x//2 for x in u)
                G.append(u)
            if t not in G:good=False;break
        else:
            for lit,x in enumerate(c):
                by=C[j].index(g[x])
                if dst not in R:by=2*(by%2)+by//2
                for k,a,b in [(src,lit//2,by//2),(15^src,lit%2,by%2)]:
                    if twins.setdefault((k,a),b)!=b:good=False
            if not good:break
    if not good:continue
    if mode=='incidence':
        assert len(twins)==12 and all(twins[b,0]!=twins[b,1] for b in [3,5,6,9,10,12])
    maps=tuple(tuple(F[p[i]].index(g[e])for e in f)for i,f in enumerate(F))
    acts.append((tuple(z),tuple(p),maps,tuple(A)))
assert len(acts)==64 and len({(p,g) for _,p,g,_ in acts})==64
K=[(p,g)for _,p,g,a in acts if a==(0,1,2)]
assert len(K)==32
def action(u,x):
    p,g=u
    y=[]
    for L in x:
        o=[-1]*4
        for j,v in enumerate(L):o[p[j]]=g[j][v]
        y.append(tuple(o))
    return tuple(sorted(y))
P=list(permutations(range(4)))
allS={tuple((i,a[i],b[i],c[i])for i in range(4)) for a,b,c in product(P,repeat=3)}
assert len(allS)==13824
remain=set(allS); classes={}
while remain:
    rep=min(remain);orb={action(a,rep)for a in K}
    assert orb<=remain
    remain-=orb;classes[rep]=sorted(orb)
hist=dict(sorted(Counter(map(len,classes.values())).items()))
assert hist=={2:8,4:36,8:36,16:156,32:340} and len(classes)==576
if mode=='incidence':
    fixsum=sum(action(a,x)==x for a in K for x in allS)
    assert fixsum==len(K)*len(classes)
diag=tuple((i,)*4 for i in range(4));T=tuple(map(tuple,json.loads(Path(sys.argv[3]).read_text())))
assert T in classes and T!=diag
print(json.dumps(dict(chartTransports=len(acts),axes=list(sorted(Counter(a for _,_,_,a in acts).items())),orderedAxes=len(K),classes=len(classes),hist=hist,
    orbitSHA=hashlib.sha256(json.dumps(sorted(classes.items()),separators=(',',':')).encode()).hexdigest(),diagonal=classes[diag],
    newOrbit=classes[T],smallest=[q for q,c in sorted(classes.items()) if len(c)==2]),sort_keys=True,separators=(',',':')))
