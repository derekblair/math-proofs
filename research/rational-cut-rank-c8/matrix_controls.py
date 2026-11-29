from random import Random
from paired import blocked
rng=Random(8217)
for _ in range(156):
    x,y,z=(rng.randrange(1,10) for _ in range(3));p=rng.choice((2,3,5,103,1009));s=rng.choice((1,2,4,8))
    A=[[rng.randrange(p) for _ in range(y)] for _ in range(x)]
    B=[[rng.randrange(p) for _ in range(z)] for _ in range(y)]
    brute=[[sum(A[i][k]*B[k][j] for k in range(y))%p for j in range(z)] for i in range(x)]
    assert blocked(A,B,s,p)==brute
print("PASS 156 arbitrary rectangular exact Strassen blocks, including small primes 2 and 3")
