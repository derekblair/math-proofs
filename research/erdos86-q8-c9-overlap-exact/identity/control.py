"""Check an exact projected direction identity on non-realizability fixtures."""
from collections import Counter
from itertools import combinations
from random import Random

def edge(x,i): return min(x,x^(1<<i)), i
def square(x,i,j):
    return x & ~(1<<i) & ~(1<<j), *sorted((i,j))
E=[(x,i) for x in range(128) for i in range(7) if not(x>>i&1)]
S=[(x,i,j) for i,j in combinations(range(7),2) for x in range(128) if not(x>>i&1 or x>>j&1)]
rng=Random(25262026)
cases=[]
for _ in range(140):
    cases.append(rng.sample(E,9))
for h in range(7):
    X=[e for e in E if e[1]==h]
    nong=[e for e in E if e[1]!=h]
    for e in (2,3,4):
        cases.append(rng.sample(X,e)+rng.sample(nong,9-e))
h_edges=[(x,0) for x in range(128) if not(x&1)]
j_lower=[(x,1) for x in range(128) if not(x&3)]
cases += [h_edges[:9], h_edges[:7]+[(0,1),(1,1)], j_lower[:9], j_lower[:8]+[(1,1)]]
hits=0; extras=Counter()
for C in cases:
    D=frozenset(s for s in S if sum(e in C for e in (
        (s[0],s[1]),(s[0]^(1<<s[2]),s[1]),(s[0],s[2]),(s[0]^(1<<s[1]),s[2])))%2)
    U=rng.sample([s for s in S if s not in D],10)
    for h in range(7):
        Z={x for x,i in C if i==h}
        z=len(Z)
        internal=sum(x^(1<<j) in Z for x in Z for j in range(7) if j!=h)//2
        B=set()
        for x in Z:
            for j in range(7):
                if j!=h and x^(1<<j) not in Z: B.add(square(x,h,j))
        assert len(B)==6*z-2*internal
        other=Counter(square(x,h,i) for x,i in C if i!=h)
        assert max(other.values(),default=0)<=2
        dup=sum(k==2 for k in other.values())
        out=sum(k==1 and q not in B for q,k in other.items())
        overlap=sum(h in q[1:] for q in U)
        actual=z+sum(h in q[1:] for q in D)+2*overlap
        assert actual==8*z-2*internal-9+2*(dup+out+overlap)
        hits+=1; extras[(dup>0,out>0)]+=1
assert set(extras)=={(False,False),(False,True),(True,False),(True,True)}
print("projected direction equalities",hits,"from",len(cases),"fixtures; duplicate/outside cases",sorted(extras.items()))
