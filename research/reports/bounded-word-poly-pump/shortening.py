"""Construct length-residue shortening certificates from Boolean subset dynamics."""
from itertools import product
from random import Random

def step(v,M):
    return tuple(sum(x*y for x,y in zip(v,col))for col in zip(*M))
def run(w,A,v):
    for a in w:v=step(v,A[a])
    return v
def support(v):
    return tuple(i for i,x in enumerate(v)if x)
def subset_next(S,M):
    return tuple(j for j,col in enumerate(zip(*M))if any(col[i]for i in S))
def residue_data(A,s):
    # At each length maps a reachable support to one exact witness prefix.
    R={(s,):()}; seen={};j=0
    while frozenset(R)not in seen:
        seen[frozenset(R)]=(j,R)
        R={subset_next(S,M):w+(a,) for S,w in R.items()for a,M in enumerate(A)}
        j+=1
    c,witnesses=seen[frozenset(R)]
    return c,j-c,witnesses
def f(v,F):return sum(v[i]for i in F)

def main():
    rng=Random(477206);tests=positive=mins=nontrivial=0
    for _ in range(440):
        d=rng.randrange(1,6)
        A=tuple(tuple(tuple(rng.choice((0,0,1))for _ in range(d))for _ in range(d))for _ in range(2))
        s=rng.randrange(d);F={i for i in range(d)if rng.randrange(2)}
        u=tuple(int(i==s)for i in range(d))
        c,p,W=residue_data(A,s)
        V={S:run(w,A,u) for S,w in W.items()}
        K=max(1,max(max(v)for v in V.values()))
        nontrivial+=p>1
        for _ in range(50):
            n=c+rng.randrange(25);N=n+p*rng.randrange(6)
            w=tuple(rng.randrange(2)for _ in range(N));i=N-n+c
            v=run(w[:i],A,u);S=support(v)
            assert S in W
            z=W[S]+w[i:];assert len(z)==n
            assert all(a<=K*b for a,b in zip(V[S],v))
            fN=f(run(w,A,u),F);fn=f(run(z,A,u),F)
            assert bool(fN)==bool(fn) and fn<=K*fN
            tests+=1;positive+=fN>0
        m=[]
        for n in range(9):
            q=[f(run(w,A,u),F)for w in product(range(2),repeat=n)]
            m.append(min((x for x in q if x),default=0))
        for n in range(c,9):
            for N in range(n,9,p):
                assert bool(m[n])==bool(m[N])
                if m[N]:assert m[n]<=K*m[N]
                mins+=1
    print(tests,"pointwise shortenings with",positive,"positive runs;",
          mins,"literal exact-minimum comparisons;",nontrivial,"instances with period > 1")
if __name__=='__main__':main()
