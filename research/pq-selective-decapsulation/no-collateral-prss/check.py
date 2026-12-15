"""Fixture receipts and synthetic field tests only, no cryptographic implementation."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from random import Random

def fixture():
    H=[tuple(x for x in range(64) if (a&(x>>2)).bit_count()%2==b)
       for a in range(1,16) for b in (0,1)]
    assert len(set(H))==30 and {len(h) for h in H}=={32}
    E=[tuple(x for x in h if x!=i) for h in H for i in h]
    assert len(set(E))==960 and {len(e) for e in E}=={31}
    hm=[sum(1<<j for j,h in enumerate(H) if x in h) for x in range(64)]
    em=[sum(1<<j for j,e in enumerate(E) if x in e) for x in range(64)]
    assert {v.bit_count() for v in em}=={465}
    mn=960
    hist=Counter()
    for a,b,c,d in combinations(range(64),4):
        h=hm[a]&hm[b]&hm[c]&hm[d]
        e=em[a]&em[b]&em[c]&em[d]
        hits=e.bit_count()
        assert hits==28*h.bit_count()>0
        mn=min(mn,hits)
        hist[hits]+=1
    assert sum(hist.values())==635376 and mn==28 and hist==Counter({28:430080,84:197120,196:8160,420:16})
    print("four-exposure hidden-seed histogram:",sorted(hist.items()))
    print("exact masks SHA256:",sha256(b"".join(sum(1<<x for x in e).to_bytes(8,"little") for e in E)).hexdigest())
    return H,E,hm

MOD=251
def mul_lin(p,i):
    out=[0]*(len(p)+1)
    for j,a in enumerate(p):
        out[j]=(out[j]-i*a)%MOD
        out[j+1]=(out[j+1]+a)%MOD
    return out
def evaluar(p,x):
    out=0
    for a in reversed(p):
        out=(out*x+a)%MOD
    return out

def rank(rows):
    rows=[r.copy() for r in rows]
    rr=0
    for i in range(len(rows[0])):
        k=next((j for j in range(rr,len(rows)) if rows[j][i]),None)
        if k is None:
            continue
        p=rows[k]
        rows[k],rows[rr]=rows[rr],p
        scale=pow(p[i],-1,MOD)
        for h in range(rr+1,len(rows)):
            a=rows[h][i]*scale % MOD
            if a:
                rows[h]=[(x-a*y)%MOD for x,y in zip(rows[h],p)]
        rr+=1
        if rr==len(rows):
            break
    return rr

def arithmetic_rank_control(H,E,hm):
    rng=Random(141176)
    polys=[]
    for e in E:
        p=[1]
        for i in e:
            p=mul_lin(p,i)
        assert len(p)==32 and p[-1]==1
        assert {i for i in range(64) if evaluar(p,i)==0}==set(e)
        polys.append(p)
    for _ in range(24):
        F=rng.sample(range(64),4)
        h=(hm[F[0]]&hm[F[1]]&hm[F[2]]&hm[F[3]])
        j=(h&-h).bit_length()-1
        candidates=[polys[j*32+k] for k,v in enumerate(H[j]) if v not in F]
        assert len(candidates)==28 and rank(candidates)==28
        X=rng.sample(sorted(set(range(64))-set(F)),27)
        assert rank([[p[-1]]+[evaluar(p,x) for x in X] for p in candidates])==28
    print("960 root-set certificates, 24 top-key plus 27-row independent rank tests")

def weighted_guess_control():
    # A toy finite transcript measure with adaptive hidden-set size varying by path.
    worlds=[(0,frozenset({0,1,3}), Fraction(1,5)),
            (1,frozenset({0}), Fraction(2,5)),
            (1,frozenset({1,2}), Fraction(1,5)),
            (0,frozenset({1,2}), Fraction(1,5))]
    for bit,H,p in worlds:
        reached=sum(Fraction(1,len(H)) for s in range(4) if s in H)/4
        assert p*reached==p/4
    print("guess compensation exact on unequal hidden-set sizes")

def prices():
    assert 960*33*32 == 1013760 and 495*32 == 15840
    assert 1013760+64*(1088+16)==1084416
    assert 16+3309+56*48==6013 and 16+3309+29*48==4717
    assert min(t for t in range(2000) if 1084416+6013*t<76861*t)==16
    assert min(t for t in range(2000) if 1084416+6013*t<136613*t)==9
    assert min(t for t in range(2000) if 1084416+6013*t<70656+6765*t)==1349
    print("6013 B online, 1084416 B enrollment; strict crossover 16 grouped / 9 independent / 1349 finite bank")

if __name__=="__main__":
    H,E,hm=fixture()
    arithmetic_rank_control(H,E,hm)
    weighted_guess_control()
    prices()
