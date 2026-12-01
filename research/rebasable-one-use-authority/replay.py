"""Abstract exact tree/frontier accounting, no crypto or network tests."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb

def frontier(h,A):
    def visit(lo,hi):
        if all(x<lo or x>=hi for x in A):
            return [(lo,hi)]
        if hi-lo==1:
            return []
        mid=(lo+hi)//2
        return visit(lo,mid)+visit(mid,hi)
    return visit(0,1<<h)

checks=0; distribution=0
for h in range(1,4):
    N=1<<h
    sizes={}
    for q in range(1,N):
        for A in combinations(range(N),q):
            F=frontier(h,A); sizes[q]=max(sizes.get(q,0),len(F))
            outside=list(set(range(N))-set(A)); M=len(outside)
            cap=sorted((hi-lo for lo,hi in F),reverse=True)
            assert sum(cap)==M
            for b in range(M+1):
                vals=[]
                for B in combinations(outside,b):
                    # An exact subtree bitvector is an injective stand-in for
                    # its digest, not an implementation of a cryptosystem.
                    result=sum(tuple(x in B for x in range(lo,hi)) != (False,)*(hi-lo)
                               for lo,hi in F)
                    by_map=len({j for x in B for j,(lo,hi) in enumerate(F) if lo<=x<hi})
                    assert result==by_map
                    if B:
                        assert set(frontier(h,A+B)) <= set(F) | set(frontier(h,B))
                    vals.append(result); checks+=1
                mean=sum((1-Q(comb(M-ci,b),comb(M,b)) for ci in cap),Q(0))
                assert Q(sum(vals),len(vals))==mean
                assert min(vals)==next(k for k in range(len(cap)+1) if sum(cap[:k])>=b)
                assert max(vals)==min(b,len(F)); distribution+=1
    for q,v in sizes.items():
        k=q.bit_length()-1
        assert v==2**(k+1)+(h-k-2)*q
print("exact disjoint old/new proof comparison cases:",checks)
print("exact extrema/expectation checks:",distribution)
assert 256*(20-8)*32==98304 and 32*32==1024 and 98304//1024==96
print("example witness replacement arithmetic: exact")
