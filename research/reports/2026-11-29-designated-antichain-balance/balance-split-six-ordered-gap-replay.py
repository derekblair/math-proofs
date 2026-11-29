"""Exact synthetic-template counts for ordered two-slot harmonic competition."""
from functools import lru_cache
from itertools import product
from random import Random
rng=Random(4656493)
T=tuple(range(6)); S=({1:[0],2:[1],4:[2],3:[0,1],5:[0,2],6:[1,2]})
bit={e:1<<j for j,e in enumerate(S)}; E=list(S); pairs=[3,5,6]
FULL=(1<<len(E))-1
def harmonic(A,B,C):
    q=A*B-C*(A+B)
    return q<=0 or 4*C*C*A*B>=q*q
def instance():
    D=list(range(6,6+rng.randrange(2,6))); U=list(range(len(D)+6,len(D)+6+rng.randrange(2,5)))
    N=list(range(U[-1]+1,U[-1]+1+rng.randrange(1,4))); n=N[-1]+1
    obs={i:rng.choice([0,*E]) for i in D+U}
    p=[0]*n
    def put(a,b):p[b]|=1<<a
    for a,b in product(D,U):put(a,b)
    for a,b in zip(T,T[1:]):put(a,b)
    for L,side in ((D,0),(U,1),(N,2)):
        for i,a in enumerate(L):
            for b in L[i+1:]:
                ok=side==2 or (obs[a]&obs[b])==(obs[a] if side==0 else obs[b])
                if ok and rng.randrange(3):put(a,b)
    for X,Y in ((D,N),(N,U)):
        for a,b in product(X,Y):
            if rng.randrange(2):put(a,b)
    @lru_cache(None)
    def W(I,J,K,L):
        q=p.copy()
        for a in D:
            g=bit.get(obs[a],0)
            step=2 if g&J else 1 if g&I else 0
            q[step]|=1<<a
        for b in U:
            g=bit.get(obs[b],0)
            step=3 if g&L else 4 if g&K else 5
            q[b]|=1<<step
        @lru_cache(None)
        def count(x):
            if x==(1<<n)-1:return 1
            return sum(count(x|1<<i) for i,pre in enumerate(q) if not(x>>i&1) and not(pre&~x))
        return count(0)
    r=[0,0,0]
    for i in range(30):
        j=bit[pairs[i%3]]; a=rng.randrange(FULL+1)|j; b=rng.randrange(FULL+1)|j
        k=rng.randrange(FULL+1);l=k&rng.randrange(FULL+1)
        A,B,C=W(a,j,k,l),W(b,j,k,l),W(a&b,j,k,l)
        assert 0<C<=min(A,B) and harmonic(A,B,C)
        A,B,C=W(k,l,a,j),W(k,l,b,j),W(k,l,a&b,j)
        assert 0<C<=min(A,B) and harmonic(A,B,C)
        r[0]+=2
        other=bit[pairs[(i+1)%3]]; b|=other
        for flip in (0,1):
            fn=lambda x,y:W(x,y,k,l) if not flip else W(k,l,x,y)
            assert fn(a,j)*fn(b,other)<=6*fn(a&b,j&other)*fn(a|b,j|other)
            r[1]+=1
            x,y=S[pairs[i%3]]
            if i&1:x,y=y,x
            I=sum(bit[e] for e in E if 1<<x&e);J=j
            C=fn(0,0);Si=fn(I,0);db=fn(I,J)-Si
            pure=fn(J,J)-fn(J,0)
            assert 0<=pure<=db
            assert (db+pure)**2*C<=4*((C+Si)**2-C*Si)*pure
            r[2]+=1
    return r
if __name__=='__main__':
    print('120 actual fixtures; ordered harmonic, approx TP2, pure-pair reverse:',*[sum(v) for v in zip(*(instance() for _ in range(120)))])
