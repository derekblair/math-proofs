from itertools import combinations
from random import Random
from gram_rank import recover,rankrows,basis,gram
from engine import all_stats_crt,all_stats,coeffs,literal

def graph(n,edges):
    G=[set() for _ in range(n)]
    for i,j in edges:G[i].add(j);G[j].add(i)
    return G

def rank_Q(A):
    from fractions import Fraction
    M=[[Fraction(x) for x in row] for row in A]
    if not M:return 0
    j=0
    for i in range(len(M[0])):
        k=next((k for k in range(j,len(M)) if M[k][i]),None)
        if k is None:continue
        M[j],M[k]=M[k],M[j]
        for k in range(j+1,len(M)):
            q=M[k][i]/M[j][i]
            for c in range(i,len(M[k])):M[k][c]-=q*M[j][c]
        j+=1
    return j

rng=Random(8818)
bad=0
for _ in range(240):
    n=rng.randrange(1,15);m=rng.randrange(1,15);p=rng.randrange(101)
    rows=[{x for x in range(n) if rng.randrange(100)<p} for _ in range(m)]
    D,C,V=recover(rows,n)
    r=len(C[0])
    assert rank_Q([[int(i in R) for i in range(n)] for R in rows])==r
    bad+=len(rankrows(gram(basis(rows,n)),2))!=r
assert bad
print("PASS 240 sparse-gram factors and rational ranks;",bad,"rank drops at the first prime")
C,_=coeffs()
for i in range(52):
    n=rng.randrange(5,10);d=rng.randrange(101)
    G=graph(n,(q for q in combinations(range(n),2) if rng.randrange(100)<d))
    A=all_stats_crt(G);B,_=all_stats(G,False)
    assert A==B
    assert sum(A[x]*C[x] for x in C)==12*sum(literal(G,j,j,(j,)) for j in range(n))
print("PASS 52 integrated true C6 runs and both exact arithmetic paths")

# Two deliberately bad primes: determinant is 6 at a rank-one cut.
rows=[set(range(6)),set(range(6)),set()]
U=basis(rows,6)
assert len(U)==1 and all(not rankrows(gram(U),p) for p in (2,3))
D,A,V=recover(rows,6)
assert D==6 and A==[(6,),(6,),(0,)]
assert rankrows(gram(U),5)==[0]
print("PASS targeted primes 2 and 3 both erase true rank one; exact census recovers rank and factors")
