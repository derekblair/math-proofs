"""Independent reference for the polynomial-space exact poset counter.

No memoization in the algorithm under test. Test-only oracle uses subset DP.
Python integers hold exact factorials and bitsets. Vertices are numbered in a
topological order; input edges are transitively closed here.
"""
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from random import Random

def bits(S):
    while S:
        z=S & -S
        yield z.bit_length()-1
        S-=z

class Poset:
    def __init__(self,n,edges):
        self.n=n
        self.full=(1<<n)-1
        self.pred=[0]*n
        for u,v in edges:
            assert 0<=u<v<n
            self.pred[v]|=1<<u
        for v in range(n):
            for u in tuple(bits(self.pred[v])):
                self.pred[v]|=self.pred[u]
        self.succ=[0]*n
        for v in range(n):
            for u in bits(self.pred[v]):
                self.succ[u]|=1<<v
        self.fact=[factorial(i) for i in range(n+1)]
        self.nodes=0
        self.max_depth=0

    def ideal_masks(self,S,k,pred,succ):
        """Polynomial-delay, fixed-size ideals of the induced poset on S."""
        # Each feasible unresolved induced order has a prefix of any requested
        # size; excluding a vertex makes its unresolved successors impossible.
        def visit(remaining,chosen,need):
            if need==0:
                yield chosen
                return
            have=remaining.bit_count()
            if need>have:
                return
            if have==need:
                yield chosen|remaining
                return
            x=next(v for v in bits(remaining) if not (pred[v]&remaining))
            u=1<<x
            yield from visit(remaining^u,chosen|u,need-1)
            yield from visit(remaining & ~(u|succ[x]),chosen,need)
        yield from visit(S,0,k)

    def F(self,Q,A,pred,succ,depth=0):
        self.nodes+=1
        self.max_depth=max(self.max_depth,depth)
        q,a=Q.bit_count(),A.bit_count()
        if q==0:
            return [comb(a,k)*self.fact[k] for k in range(a+1)]
        if q==1:
            e=sum(not bool(pred[v]&Q) for v in bits(A))
            # For l free choices and r constrained: choose them, permute
            # their satellites, then insert the core before all r.
            return [sum(comb(e,l)*comb(a-e,k-l)*self.fact[k+1]//(k-l+1)
                        for l in range(max(0,k-(a-e)),min(e,k)+1))
                    for k in range(a+1)]
        out=[0]*(a+1)
        for L in self.ideal_masks(Q,q//2,pred,succ):
            R=Q^L
            E=sum(1<<v for v in bits(A) if not (pred[v]&R))
            B=A^E
            lf=self.F(L,E,pred,succ,depth+1)
            rf=self.F(R,B,pred,succ,depth+1)
            rsize=R.bit_count()
            for i,left in enumerate(lf):
                for j in range(len(lf)-i):
                    pick=comb(len(lf)-1-i,j)
                    for r,right in enumerate(rf):
                        insert=self.fact[rsize+r+j-1]//self.fact[rsize+r-1]
                        out[i+j+r]+=left*right*pick*insert
        return out

    def exact(self):
        def from_top(S,pred,succ):
            A=sum(1<<v for v in bits(S) if not (succ[v]&S))
            return self.F(S^A,A,pred,succ)[A.bit_count()]
        return sum(from_top(I,self.pred,self.succ)*from_top(self.full^I,self.succ,self.pred)
                   for I in self.ideal_masks(self.full,self.n//2,self.pred,self.succ))

def oracle(P):
    @lru_cache(None)
    def count(S):
        if not S:
            return 1
        return sum(count(S^(1<<v)) for v in bits(S) if not P.pred[v]&S)
    return count

def verify(P,check_direct=False):
    o=oracle(P)
    assert P.exact()==o(P.full)
    if check_direct:
        for k in range(P.n+1):
            a=set(P.ideal_masks(P.full,k,P.pred,P.succ))
            b={sum(1<<v for v in S) for S in combinations(range(P.n),k)
               if all(all(u in S for u in bits(P.pred[v])) for v in S)}
            assert a==b
    return P.nodes

def verify_profile(P,Q,A):
    f=P.F(Q,A,P.pred,P.succ)
    o=oracle(P)
    for i,e in enumerate(f):
        assert e==sum(o(Q|sum(1<<v for v in S)) for S in combinations(bits(A),i))

def main():
    exhaustive=reference=profiles=nodes=0
    for n in range(6):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            p=Poset(n,[e for j,e in enumerate(pairs) if mask>>j&1])
            nodes+=verify(p,True)
            exhaustive+=1
    rng=Random(0x37bc11)
    for trial in range(500):
        n=rng.randrange(1,13)
        density=rng.randrange(11)
        p=Poset(n,[(u,v) for u,v in combinations(range(n),2) if rng.randrange(11)<density])
        nodes+=verify(p)
        reference+=1
        q=rng.randrange(n+1)
        Q=(1<<q)-1
        A=((1<<n)-1)^Q
        p=Poset(n,[(u,v) for u,v in combinations(range(n),2)
                   if u<q and rng.randrange(11)<density])
        verify_profile(p,Q,A)
        profiles+=1
    for n in range(1,14):
        for j in range(n+1):
            p=Poset(n,[(u,v) for u in range(j) for v in range(j,n)])
            assert p.exact()==factorial(j)*factorial(n-j)
            reference+=1
            nodes+=p.nodes
    c=Poset(6,[(0,1),(1,2),(0,4),(0,5),(1,5)])
    assert c.F(7,56,c.pred,c.succ)==[1,9,33,48]
    from fractions import Fraction as R
    cap=R(24889,10000)
    assert R(5,2)**64*R(24,25)**7<cap**64
    assert R(16,3)**64*R(95,48)**14<cap**128
    print(dict(exhaustive=exhaustive,structured_or_random=reference,
               satellite_profiles=profiles,recursive_nodes=nodes))

if __name__=="__main__":
    main()
