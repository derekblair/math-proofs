from collections import Counter
from itertools import product

def span(a):
    V={0}
    for x in a:
        V |= {y^x for y in V}
    return sum(1<<x for x in V)
def vecs(V): return [x for x in range(V.bit_length()) if V>>x&1]
def rank(V): return V.bit_count().bit_length()-1

def build(b):
    V=sorted({span([x for x in range(1<<b) if A>>x&1]) for A in range(1<<(1<<b))})
    J={(U,W):span(vecs(U|W)) for U,W in product(V,repeat=2)}
    EXT={(L,h):[W for W in V if W&L==L and rank(W)==max(rank(L),b-h)]
         for L,h in product(V,range(b+1))}
    return V,J,EXT

profiles=classes=traces=0
for b,k in [(1,4),(2,4),(3,2),(3,3)]:
    V,J,EXT=build(b)
    for L in product(V,repeat=k):
        ranks=[rank(x) for x in L]
        R=1
        for L_i in L: R=J[R,L_i]
        R=rank(R)
        for h in product(range(b+1),repeat=k):
            agg={1}
            for L_i,h_i in zip(L,h):
                agg={J[A,W] for A in agg for W in EXT[L_i,h_i]}
            best=max(map(rank,agg))
            s=sum(max(r,b-u) for r,u in zip(ranks,h))
            leak=s-best
            assert leak==sum(ranks)-R+max(0,s-sum(ranks)-(b-R))
            assert (leak==0)==(sum(ranks)==R and s<=b)
            profiles+=1
            if b*k>6: continue
            Ws=next(Ws for Ws in product(*(EXT[Li,hi] for Li,hi in zip(L,h)))
                    if rank(span([z for W in Ws for z in vecs(W)]))==best)
            # Literal observations rather than symbolic union degrees.
            Ocount=Counter(); Wcount=Counter(); ZO=Counter(); ZW=Counter()
            for z in product(range(1<<b),repeat=k-1):
                for x in range(1<<b):
                    u=[x]
                    for w in z: u.append(u[-1]^w)
                    obs=lambda ss: tuple(tuple((v&w).bit_count()%2 for w in vecs(S))
                                         for v,S in zip(u,ss))
                    oo,ww=obs(L),obs(Ws)
                    Ocount[oo]+=1; Wcount[ww]+=1
                    ZO[z,oo]+=1; ZW[z,ww]+=1
                    traces+=1
            # Every tuple here is uniform on an image or joint image.
            for C in [Ocount,Wcount,ZO,ZW]:
                assert len(set(C.values()))==1 and len(C)&(len(C)-1)==0
            Hz=b*(k-1)
            assert Hz+len(Ocount).bit_length()-len(ZO).bit_length()==sum(ranks)-R
            assert Hz+len(Wcount).bit_length()-len(ZW).bit_length()==leak
            classes+=1
print('all-subspace optimal-public-extension profiles',profiles)
print('literal official and complete leakage classes',classes,'input traces',traces)

sizes=0
for k,b in [(2,8),(3,6),(4,5),(5,4)]:
    for r in product(range(b+1),repeat=k):
        if list(r)!=sorted(r): continue
        for R in range(max(r),min(b,sum(r))+1):
            for d in range(1,5):
                for ell in range(4):
                    a=next(p for p in range(b+1)
                           if sum(max(0,b-ri-d*p) for ri in r)<=b-R+ell)
                    c=max(0,max(((s-1)*b+R-sum(r[:s])-ell+s*d-1)//(s*d)
                                for s in range(1,k+1)))
                    assert a==c
                    sizes+=1
print('integer threshold and additional leakage budget profiles',sizes)

def peak(b,r,d):
    R=sum(r)
    assert R<=b
    return next(p for p in range(b+1) if sum(max(ri,b-d*p) for ri in r)<=b)
assert [peak(32,r,3) for r in [(8,8,8,8),(0,0,16,16),(0,0,0,16),(4,4,4,4)]]==[8,11,9,8]
print('five-of-roster, two reads, b=32: exact peak words 8,11,9,8')
