#!/usr/bin/env python3
"""Independent integral replay of the chart481 paired means, no prime field matrices."""
from pathlib import Path
from collections import Counter
import json
D=Path(__file__).resolve().parent
P=(6,-2,-10,-18)
def maskpoly(y, degree):
    return sum(int(y&m==m)<<i for i,m in enumerate([m for m in range(64) if m.bit_count()<=degree]))
def choices(menus,target):
    sqmin=[0]*65;sqmax=[0]*65
    for i in range(63,-1,-1):
        sqmin[i]=sqmin[i+1]+menus[i][0]**2
        sqmax[i]=sqmax[i+1]+menus[i][-1]**2
    def walk(i,s,left):
        if not sqmin[i]<=left<=sqmax[i]:return
        if i==64:
            assert not left
            yield s
        else:
            for a in menus[i]: yield from walk(i+1,s+[a],left-a*a)
    yield from walk(0,[],target)
allw=set(); fixtures=[]
counts=Counter()
for line in (D/'chart481.in').read_text().splitlines():
    vals=list(map(int,line.split())); q,*rest=vals
    seq=[]
    for _ in range(3):
        n,*rest=rest
        seq.append(rest[:n]);rest=rest[n:]
    assert not rest
    F,Y,M=seq
    assert len(Y)==len(M)==64
    bits=[b for b in range(7) if any(y>>b&1 for y in Y)]
    assert len(bits)==6
    project=lambda x:sum((x>>b&1)<<j for j,b in enumerate(bits))
    Y=list(map(project,Y)); F=list(map(project,F))
    assert set(Y)==set(range(64)) and len(set(F))==len(F)
    M=[m for y,m in sorted(zip(Y,M))]
    Y=list(range(64))
    used=[]
    menu=[sorted({abs(x-y)//8 for x in P for y in P if x+y==2*m}) for m in M]
    assert all(choiceset and len({a&1 for a in choiceset})==1 for choiceset in menu)
    value=[0]*64
    for y,opts in zip(Y,menu):
        value[y]=opts[0]%2
    anf=[sum((-1)**((y^x).bit_count())*value[x] for x in range(64) if x&y==x)%2 for y in range(64)]
    assert not any(anf[y] for y in range(64) if y.bit_count()>=3)
    cubic=[sum(1 for x in F if x&m==m)%2 if m.bit_count()==3 else 0 for m in range(64)]
    base={}
    check=[]
    for y in Y:
        if value[y]:continue
        z=maskpoly(y,2); w=1<<y
        while z:
            i=z.bit_length()-1
            if i not in base:
                base[i]=(z,w); w=0;break
            z^=base[i][0];w^=base[i][1]
        if w:check.append(w)
    const={}
    for y in Y:
        if value[y]:continue
        low=sum(anf[x] for x in range(64) if x&y==x)
        assert low%2==0
        const[y]=(sum(cubic[x] for x in range(64) if x&y==x)+low//2)%2
    for a in choices(menu,4*(len(F)+4*q)):
        counts['magnitude rows']+=1
        rhs=sum(((d//2+const[y])%2)<<y for y,d in zip(Y,a) if d%2==0)
        witness=next(w for w in check if (w&rhs).bit_count()%2)
        ys=[y for y in range(64) if witness>>y&1]
        x=0
        for y in ys:
            x^=maskpoly(y,2)
        assert x==0
        w=tuple(y|((rhs>>y&1)<<6) for y in ys)
        allw.add(w); used.append(w)
    counts['mean rows']+=1
    fixtures.append((F,M,q,used))
print(dict(counts),len(allw),'distinct quadratic inconsistency witnesses')
assert counts=={'magnitude rows':632,'mean rows':32}
(D/'witnesses.json').write_text(json.dumps(sorted(allw))+'\n')

allw=sorted(allw); index={w:i for i,w in enumerate(allw)}
rows=[]
for F,M,q,U in fixtures:
    ms=[(m+18)//4 for m in M]
    rows.append(dict(fixed=F,meanIndex=ms,q=q,witnessIndex=[index[u] for u in U]))
(D/'lean-fixtures.json').write_text(json.dumps(dict(witnesses=allw,fixtures=rows))+'\n')
