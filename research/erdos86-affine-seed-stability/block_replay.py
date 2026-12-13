#!/usr/bin/env python3
from collections import Counter,defaultdict
from itertools import combinations
from random import Random
from replay import data,fr,seed,gf2rank

def test(n,count,rng,es,sq,per):
    m=1<<(n-1)
    active=list(range(n))
    rng.shuffle(active)
    blocks=[active[i:i+1] for i in range(count)]
    for v in active[count:]:blocks[rng.randrange(count)].append(v)
    who={v:i for i,B in enumerate(blocks) for v in B}
    out=[set() for B in blocks]
    for u,v in combinations(range(count),2):
        if rng.randrange(2):u,v=v,u
        out[u].add(v)
    rows=[sum(1<<w for w in blocks[who[v]] if w!=v)+
         sum(1<<w for j in out[who[v]] for w in blocks[j])
         for v in range(n)]
    coeff=rng.randrange(1<<n)
    S=seed(es,rows,coeff)
    assert len(S)*2<=(n+1)*m
    assert not any(all(e in S for e in z) for z in sq)
    R={e for e in S if rng.randrange(19)==0}
    G=S-R;A=set()
    pool=list(set(es)-S)
    rng.shuffle(pool)
    for e in pool:
        if not any(all(f in G or f==e for f in z) for z in per[e]):
            G.add(e);A.add(e)
    assert not any(all(e in G for e in z) for z in sq)
    reps=[{min(blocks[j]) for j in Js} for Js in out]
    rc=Counter(who[i] for x,i in R)
    easy,hard=Counter(),Counter()
    adeg=defaultdict(Counter)
    count_blockers=0
    for x,i in A:
        I=who[i]
        adeg[I][x]+=1
        adeg[I][x^(1<<i)]+=1
        checks=[j for j in reps[I] if fr(rows,coeff,x,j)]
        for j in checks:
            i_op=(x^(1<<j),i)
            j_l=(x&~(1<<j),j)
            j_r=(j_l[0]^(1<<i),j)
            assert {i_op,j_l,j_r}<=S
            assert {i_op,j_l,j_r}&R
        count_blockers+=len(checks)
        (easy if 16*len(checks)<=len(out[I]) else hard)[I]+=1
    assert count_blockers<=len(R)*(n-1)
    for I,B in enumerate(blocks):
        assert sum(a*(a-1)//2 for a in adeg[I].values())<=rc[I]*(len(B)-1)
    for K in range(1,n+1):
        elig=[i for i,B in enumerate(blocks) if len(B)<=K]
        assert sum(easy[i] for i in elig)<=64*K*m
        assert sum(len(out[i])*hard[i] for i in elig)<=16*len(R)*(n-1)

if __name__=='__main__':
    rng=Random(4462);ct=0
    for n in range(2,10):
        es,sq,per=data(n)
        for q in range(1,n+1):
            for _ in range(8):
                test(n,q,rng,es,sq,per);ct+=1
    print('independent block-affine seed and edit controls:',ct)
