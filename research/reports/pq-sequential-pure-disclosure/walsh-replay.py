"""Exact rational check of Walsh-label transport through PSD split/query trees."""
from fractions import Fraction as F
from random import Random
from collections import defaultdict

def parity(x):return (-1)**x.bit_count()

def diag(V,n):
    D=1<<n
    return tuple(sum(sum(v[x]*parity(x&z)for x in range(D))**2 for v in V)/D
        for z in range(D))

def active(z,J):
    return sum(((z>>j)&1)<<i for i,j in enumerate(J))

def aggregate(W,J):
    R=[F(0)]*(1<<len(J))
    for z,x in W.items():R[active(z,J)]+=x
    return tuple(R)

def retain_vectors(V,bit,answer):
    return [tuple(x for i,x in enumerate(v)if i>>bit&1==answer) for v in V]

def split_by_target(W,J,T,Old):
    ans={}
    for z,mass in W.items():
        i=active(z,J)
        if mass:
            assert Old[i]>0
            if T[i]:ans[z]=mass*T[i]/Old[i]
    return ans

def rotate(V,rng):
    V=list(V)
    for _ in range(min(6,len(V))):
        if len(V)<2:break
        i,j=rng.sample(range(len(V)),2)
        a,b=V[i],V[j]
        V[i]=tuple((3*x+4*y)/5 for x,y in zip(a,b))
        V[j]=tuple((-4*x+3*y)/5 for x,y in zip(a,b))
    return V

def main():
    rng=Random(83640);boards=nodes=leaves=cuts=0
    for _ in range(140):
        n=rng.randrange(2,6);t=rng.randrange(n+1)
        D=1<<n;a=[rng.randrange(4)for _ in range(D)]
        if not sum(a):continue
        # The rank-one factors have rational entries. Overall normalizing
        # factor D*sum(a_z²) cancels all split ratios; keep masses exact.
        V=[tuple(F(c*parity(x&z))for x in range(D))for z,c in enumerate(a)if c]
        P=diag(V,n);W={i:m for i,m in enumerate(P)if m}
        final=defaultdict(lambda:defaultdict(F))
        def go(J,V,W):
            nonlocal nodes,leaves,cuts
            Q=diag(V,len(J));assert Q==aggregate(W,J)
            nodes+=1
            if len(J)==n-t:
                for z,x in W.items():final[J][z]+=x
                leaves+=1
                return
            # Partition a rotated rank-one decomposition by coarse outcomes.
            # This includes genuinely non-diagonal splits in the Walsh basis.
            V=rotate(V,rng); assert Q==diag(V,len(J))
            groups=defaultdict(list)
            for v in V:groups[rng.randrange(len(J))].append(v)
            for b,V1 in groups.items():
                d=diag(V1,len(J));W1=split_by_target(W,J,d,Q)
                J1=J[:b]+J[b+1:]
                marginal=aggregate(W1,J1)
                ds=[]
                for f in (0,1):
                    V2=retain_vectors(V1,b,f);d2=diag(V2,len(J1))
                    if sum(d2):go(J1,V2,split_by_target(W1,J1,d2,marginal))
                    ds.append(d2);cuts+=1
                assert tuple(x+y for x,y in zip(*ds))==marginal
        go(tuple(range(n)),V,W)
        assert tuple(sum(w.get(z,0) for w in final.values())for z in range(D))==P
        boards+=1
    print(boards,"exact phase-state split trees;",nodes,"Walsh marginal certificates;",
          cuts,"computational conditional traces;",leaves,"terminal marginals")
if __name__=="__main__":main()
