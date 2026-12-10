#!/usr/bin/env python3
from random import Random
from itertools import combinations
from math import comb
from replay import data

def test(n,s,rng,es,sq,per):
    # A block slice; distinct weights can be retained in each direction.
    H={(x,i) for x,i in es if i<s}
    sel=[rng.getrandbits(s) for i in range(s)]
    fixed=(1<<s)-1
    H={e for e in H if sel[e[1]]>>(e[0]&fixed).bit_count()&1}
    counts=[sum(mask>>k&3==3 for mask in sel) for k in range(s-1)]
    W=1<<(s-2)
    base=sum(comb(s-1,k)*(mask>>k&1) for mask in sel for k in range(s))
    assert len(H)==base*(1<<(n-s))
    face_ct=sum(comb(s-2,k)*p*(p-1)//2 for k,p in enumerate(counts))
    assert sum(all(e in H for e in z) for z in sq)==face_ct*(1<<(n-s))
    G=set()
    pool=list(H);rng.shuffle(pool)
    for e in pool:
        if not any(all(f in G or f==e for f in z) for z in per[e]):G.add(e)
    assert not any(all(e in G for e in z) for z in sq)
    R=len(H)-len(G)
    c=1<<(n-s)
    assert R*(s-1)>=face_ct*c
    excess=len(H)-(s+1)*W*c
    assert excess<=0 or excess*excess<=2*W*c*R*(s-1)

if __name__=='__main__':
    rng=Random(9103);ct=0
    for n in range(2,10):
        es,sq,per=data(n)
        for _ in range(50):
            s=rng.randint(2,n)
            test(n,s,rng,es,sq,per);ct+=1
        S={e for e in es if e[1]==0 or e[0].bit_count()%2==0}
        assert len(S)==(n+1)*(1<<(n-2))
        assert not any(all(e in S for e in z) for z in sq)
    print('literal weight table controls:',ct,'extremal single-block attainment through cube dimension 9')
