"""Direct vertex DFS independently checks the two-factor formulas."""
from itertools import combinations
from fractions import Fraction
from math import comb

def edge(a,b):
    return min(a,b),max(a,b)

def scan(n):
    a=[edge(i,(i+1)%n) for i in range(n)]
    b=[edge(i,(i+2)%n) for i in range(n)]
    es=a+b
    assert len(set(es))==2*n
    F=(1<<(2*n))-1
    bit=[1<<j for j in range(2*n)]
    R=[[] for _ in range(n)]
    for j,(u,v) in enumerate(es):R[u].append((v,bit[j]));R[v].append((u,bit[j]))
    H=set()
    def go(u,S,m,first):
        if not S:
            if first<u:
                for v,j in R[u]:
                    if v==0:H.add(m|j)
            return
        for v,j in R[u]:
            if S>>v&1:go(v,S^(1<<v),m|j,first if u else v)
    go(0,(1<<n)-2,0,0)
    z=[(1<<n)-1 if n%2 else None]
    for i in range(n):
        # Near-neighbor component after a single adjacent transposition.
        z.append(((1<<n)-1)^(bit[i]|bit[(i+2)%n])^bit[n+i]^bit[n+(i+1)%n])
    model=set(c for m in z if m is not None for c in (m,F^m))
    D={x for x in H if F^x in H}
    assert model==D and len(D)==2*(n+n%2)
    packing=1+sum(Fraction(n,n-2*k)*comb(n-2*k,k) for k in range(1,n//3+1))
    assert len(H)==packing+len(D)//2
    kept=0
    for C in D:
        for mark in combinations([j for j in range(2*n) if C>>j&1],3):
            if len({v for j in mark for v in es[j]})!=6:continue
            key=sum(bit[j] for j in mark)
            assert any(H0!=C and H0&key==key for H0 in D)
            kept+=1
    print(n,'Hamilton decompositions',len(D)//2,'all Hamilton cycles',len(H),
          'disjoint triples checked',kept,flush=True)

if __name__=='__main__':
    for n in range(5,19):scan(n)
