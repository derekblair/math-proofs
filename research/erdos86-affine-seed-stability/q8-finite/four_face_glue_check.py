#!/usr/bin/env python3
"""Exact support exclusion and rational four-face pseudo-profile check."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import json

here=Path(__file__).resolve().parent

def geom(d):
    E=[(x,x^(1<<i)) for x in range(1<<d) for i in range(d) if not x>>i&1]
    D={e:i for i,e in enumerate(E)}
    squares=[]
    for i,j in combinations(range(d),2):
        for a in range(1<<d):
            if a&(1<<i|1<<j):continue
            b,c=a^(1<<i),a^(1<<j)
            e=b^(1<<j)
            squares.append(((a,b),(a,c),(b,e),(c,e)))
    def mask(edges):return sum(1<<D[e] for e in edges)
    q=[mask(s) for s in squares]
    parallel={mask((e,f)) for s in squares for e,f in combinations(s,2)
              if (e[0]^e[1])==(f[0]^f[1])}
    return E,D,q,parallel

def pair_masks(E,key):
    def count_key(e,f):
        i,j=e[0]^e[1],f[0]^f[1]
        return i!=j,((e[0]^f[0])&~(i|j)).bit_count()
    return [(1<<a)|(1<<b) for a,b in combinations(range(len(E)),2)
            if count_key(E[a],E[b])==key]

E3,D3,S3,O3=geom(3)
E4,D4,S4,O4=geom(4)
J3=[pair_masks(E3,z) for z in ((False,1),(False,2),(True,0),(True,1))]
J4=[pair_masks(E4,z) for z in ((False,3),(True,2))]
def star_masks(E,n):
    return [sum(1<<i for i,e in enumerate(E) if v in e) for v in range(1<<n)]
G3,G4=star_masks(E3,3),star_masks(E4,4)
def profile(mask):
    sq=[mask&q for q in S3]
    return (mask.bit_count(),*(sum(mask&j==j for j in L) for L in J3),
            sq.count(0),sum(q in O3 for q in sq),sum(mask&g==g for g in G3))

lookup={m:profile(m) for m in range(1<<12) if all(m&q!=q for q in S3)}
keys=sorted(set(lookup.values()))
kind={m:keys.index(t) for m,t in lookup.items()}
assert len(keys)==92 and len(kind)==2902
faces=[]
for i in range(4):
    for c in range(2):
        f=lambda x:(x&((1<<i)-1))|((x>>i)<<(i+1))|(c<<i)
        faces.append([D4[f(u),f(v)] for u,v in E3])
def restriction(mask,face):return sum((mask>>j&1)<<i for i,j in enumerate(face))

def old_exclusion():
    old=json.loads((here/'INTEGER-MOMENT.json').read_text())[15:-2]
    support=[i for i,j in enumerate(old) if j]
    assert support==[41,73,74,87,88,91]
    good={m:support.index(k) for m,k in kind.items() if k in support}
    assert len(good)==128
    # Any legal four-face splits across its last coordinate into these two layers.
    # Crossing squares forbid connector sets containing both ends of an edge
    # retained in BOTH layers. This provides both directions of the filter.
    C=[D4[x,x+8] for x in range(8)]
    pairs=[(1<<x)|(1<<y) for x,y in E3]
    def lifter(ind,n):
        v=[0]*(1<<n)
        for m in range(1,len(v)):
            low=m&-m
            v[m]=v[m^low]|1<<ind[low.bit_length()-1]
        return v
    base=lifter(faces[6],12)
    opp=lifter(faces[7],12)
    push=lifter(C,8)
    legal={}
    cells=Counter()
    # The index table projects independent layer/connector fragments by OR.
    U=[[restriction(x,f) for x in base] for f in faces[:6]]
    V=[[restriction(x,f) for x in opp] for f in faces[:6]]
    W=[[restriction(x,f) for x in push] for f in faces[:6]]
    for a in good:
        for b in good:
            c=a&b
            if c not in legal:
                forbidden=[e for i,e in enumerate(pairs) if c>>i&1]
                legal[c]=[s for s in range(256) if all(s&e!=e for e in forbidden)]
            uv=[U[j][a]|V[j][b] for j in range(6)]
            for s in legal[c]:
                k=[good.get(t|W[j][s],-1) for j,t in enumerate(uv)]
                if -1 in k:continue
                k.extend([good[a],good[b]])
                literal=base[a]|opp[b]|push[s]
                assert all(literal&q!=q for q in S4)
                assert [good[restriction(literal,f)] for f in faces]==k
                cells[tuple(k.count(i) for i in range(6))]+=1
    assert sum(cells.values())==536
    assert set(cells)=={(0,0,0,0,0,8),(0,0,0,2,4,2),(0,0,1,0,4,3),(3,2,0,0,2,1),(4,4,0,0,0,0)}
    # Q8 has each Q3 in exactly five Q4; nonnegativity is preserved by summing.
    weights=(2,-2,-2,-2,1,0)
    dot=lambda v:sum(a*b for a,b in zip(v,weights))
    assert all(dot(v)>=0 for v in cells) and dot([old[i] for i in support])==-1904
    print('old integer profile excluded: 536 compatible labelled Q4 masks, 5 vectors')

def rational_witness():
    p=json.loads((here/'FOUR-FACE-RATIONAL.json').read_text())
    x=list(map(F,p['pair']))
    assert len(x)==15 and x[0]==683
    four=[(int(m),F(n)) for m,n in p['four']]
    assert len({m for m,n in four})==len(four)
    assert all(0<=m<1<<32 and n>0 for m,n in four)
    assert sum(n for m,n in four)==1120
    C=Counter()
    h=[F(0)]*5
    stats=[F(0)]*2
    sqs=[F(0)]*3
    even3=F(0)
    for m,n in four:
        values=[m&q for q in S4]
        assert all(v!=q for v,q in zip(values,S4))
        for face in faces:
            r=restriction(m,face)
            C[kind[r]]+=n/5
            even3+=n/5*sum((r&q).bit_count()%2==0 for q in S3)
        for s in G4:
            h[(m&s).bit_count()]+=n
        for j,js in enumerate(J4):stats[j]+=n*sum(m&v==v for v in js)
        vals=[values.count(0),sum(v in O4 for v in values),sum(v.bit_count()%2==0 for v in values)]
        sqs=[v+n*a for v,a in zip(sqs,vals)]
    assert sqs==[15*p[k] for k in ('empty','opposite','even')]==[90,75,345]
    assert even3==6*23
    assert stats==[x[3],x[10]]
    assert sum(C.values())==1792
    def c(n,k):return comb(n,k) if 0<=k<=n else 0
    assert h==[sum(n*c(d,j)*c(8-d,4-j) for d,n in ((5,170),(6,86))) for j in range(5)]
    D=[1024]+[512*comb(7,t) for t in range(1,8)]+[7168*comb(6,t) for t in range(7)]
    t=[v/d for v,d in zip(x,D)]
    density=F(683,1024)
    assert all(2*density-1<=a<=density for a in t)
    sums=[sum(v*keys[i][j] for i,v in C.items()) for j in range(8)]
    assert sums[:5]==[1792*d*a for d,a in zip([12,*map(len,J3)],[t[i] for i in (0,1,2,8,9)])]
    assert sums[5:]==[36,30,3420] and x[8]==2990
    def K(n,j,w):return sum((-1)**r*c(w,r)*c(n-w,j-r) for r in range(j+1))
    for w in range(8):
        d=sum(a*K(7,j,w) for j,a in enumerate(t[:8]))
        if w==7:
            assert d>=0
            continue
        o=2*sum(a*K(6,j,w) for j,a in enumerate(t[8:]))
        assert d-o>=0 and d+(7-w)*o>=0
        if w==0:assert d+7*o==683*density
    print('rational gluing witness passes: Q4 literal masks, Q3 marginals, degree rows, pairs and Fourier PSD')

if __name__=='__main__':
    old_exclusion()
    rational_witness()
