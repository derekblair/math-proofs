#!/usr/bin/env python3
"""Independent point-first third spread and pair-column completion checker."""
import json,sys,itertools
from pathlib import Path
from collections import Counter
from itertools import combinations,permutations,product
s=json.loads(Path(sys.argv[1]).read_text());saved=json.loads(Path(sys.argv[2]).read_text())
E=tuple(combinations(range(8),2))
S=[3,5,6,9,10,12]; C=[3,5,9]
def depth(t,i):return 24+2*S.index(t)+i
def singleton(c,i):return 8+4*c+i
F=[]
for k,l in enumerate(C):
    for i in range(4):
        a,b=E[s['rectangleCodes'][k]>>(5*i)&31]
        F.append(frozenset((a,b,depth(l,i//2),depth(15^l,i%2))))
allowed=[]
for axis in (3,5):
    t=set(range(8))|{x for l in S if l not in (axis,15^axis) for x in [depth(l,0),depth(l,1)]}
    allowed.append([set(q) for q in combinations(range(12),4) if set.union(*(set(F[j]) for j in q))==t])
pairs=[(a,b) for a,b in product(*allowed) if not a&b]
options=[[f for f in range(8) if any(f not in p[i] for p in pairs)] for i in range(2)]
assert options==saved['hard']
absent={}
for c in range(4):
    e=[x for i,x in enumerate(E) if s['complementMatchingMasks'][c]>>i&1]
    assert len(e)==4
    absent[c]={p:i for i,g in enumerate(e) for p in g}
Q=[]; U=set()
for l in S:
    co=[c for c in range(4) if not l>>c&1]
    for b in range(2):
        q=depth(l,b)
        for z in range(8):
            if any(q in Fk and z in Fk for Fk in F):continue
            u=((q,z),)
            for c in co:
                U|={(q,p) for p in range(8+4*c,12+4*c)}
                U|={(z,p) for p in range(8+4*c,12+4*c) if p%4!=absent[c][z]}
            U.add((q,z))
            for a,b0 in product(range(4),repeat=2):
                if a==absent[co[0]][z] or b0==absent[co[1]][z]:continue
                p,r=singleton(co[0],a),singleton(co[1],b0)
                Q.append((frozenset((z,q,p,r)),frozenset(((q,z),(q,p),(q,r),(z,p),(z,r),(p,r)))))
for a,b in combinations(range(4),2):
    U|={(singleton(a,x),singleton(b,y)) for x,y in product(range(4),repeat=2)}
assert len(U)==336 and len(Q)==432
first=json.loads(Path(sys.argv[3]).read_text())
diag=[tuple(singleton(c,i) for c,i in enumerate(row)) for row in first]
parts=[]
P=list(permutations(range(4)))
for a,b,c in product(P,repeat=3):
    Z=[(i,a[i],b[i],c[i]) for i in range(4)]
    if all(len(set(L))==4 for L in Z):parts.append([tuple(singleton(k,first[j][k]) for k,j in enumerate(L)) for L in Z])
assert len(parts)==24
domain={*range(36)}-{depth(l,i) for l in (9,6) for i in range(2)}
levels=[]
steps=0; total=0
seen=set()
column={p:k for k,p in enumerate(sorted(U))}
rowMasks=[sum(1<<column[p] for p in R) for L,R in Q]
N=len(U); EVERYTHING=(1<<N)-1
inc=[0]*N
for i,rm in enumerate(rowMasks):
    r=rm
    while r:
        bit=r&-r;r^=bit;inc[bit.bit_length()-1]|=1<<i
def blocked(by):
    b=0
    while by:
        x=by&-by;by^=x;b|=inc[x.bit_length()-1]
    return b
BB=[blocked(r) for r in rowMasks]
def exhaust(cols,avail,used_rows):
    global steps
    steps+=1
    if not cols:yield used_rows;return
    n,Nbest=cols,433
    while n:
        b=n&-n;n^=b
        cur=inc[b.bit_length()-1]&avail
        if not cur:return
        qty=cur.bit_count()
        if qty<Nbest:q,Nbest=cur,qty
    while q:
        t=q&-q;q^=t;r=t.bit_length()-1
        yield from exhaust(cols^rowMasks[r],avail&~BB[r],used_rows|t)
for k,B in enumerate(parts):
    fixed={p for L in diag+B for p in combinations(L,2)}
    assert len(fixed)==48
    used=sum(1<<column[p] for p in fixed)
    ready=((1<<len(Q))-1)&~blocked(used)
    C=[(L,r,1<<i) for i,((L,_),r) in enumerate(zip(Q,rowMasks)) if not r&used]
    generated=0
    for f,g in [(None,None)]+[(f,L) for i,V in enumerate([diag,B]) for L in V for f in options[i]]:
        target=domain if f is None else domain-F[f]-set(g)
        by={i:[(L,r,idx) for L,r,idx in C if i in L and L<=target] for i in target}
        def covers(R, M, B,S):
            if not R:yield M,B,S;return
            q=min(R,key=lambda a:sum(L<=R for L,r,idx in by[a]))
            for L,r,idx in by[q]:
                if L<=R:
                    assert not M&r
                    yield from covers(R-L,M|r,B|BB[idx.bit_length()-1],S|idx)
        for mask,cancel,chosen in covers(target,0,0,0):
            generated+=1
            assert mask.bit_count()==(48 if f is None else 36)
            for witness in exhaust(EVERYTHING^used^mask,ready&~cancel,chosen):
                total+=1; lines=[]
                while witness:
                    t=witness&-witness;witness^=t
                    z,u,v,d=sorted(Q[t.bit_length()-1][0])
                    assert z<8 and 8<=u<v<24 and 24<=d<36
                    lines.append(('0112',(z,2*S[(d-24)//2]+(d-24)%2,u-8,v-8)))
                lines.extend(('1111',tuple(x-8 for x in L)) for L in diag+B)
                assert len(lines)==56
                seen.add(tuple(sorted(lines)))
    levels.append(generated)
assert levels==saved['perPartition'] and sum(levels)==saved['coverStates'] and total==saved['terminal']
def parse(obj):
    return tuple(sorted((x['kind'],tuple(x['points'])) for x in obj['lines']))
mirror={parse(json.loads(l)) for l in Path(sys.argv[4]).read_text().splitlines()}
assert mirror==seen,(len(mirror),len(seen))
print(json.dumps(dict(states=sum(levels),terminal=total,uniqueExterior=len(seen),exactBranchChecks=steps,partitions=len(parts),perPartition=levels),separators=(',',':')))
