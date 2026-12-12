from itertools import permutations
from math import prod
from random import Random

def det(A):
    n=len(A)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)) *
               prod(A[i][p[i]] for i in range(n)) for p in permutations(range(n)))

def adj(A):
    n=len(A)
    return [[(-1)**(i+j)*det([[A[k][l] for l in range(n) if l!=i]
                             for k in range(n) if k!=j]) for j in range(n)] for i in range(n)]

rng=Random(1764)
c=0
while c<350:
    n=rng.randrange(1,6)
    A=[[rng.randrange(2) for _ in range(n+1)] for _ in range(n+1)]
    M=[x[:-1] for x in A[:-1]];D=det(M)
    if not D:continue
    J=adj(M)
    u=[sum(x[j]*A[j][-1] for j in range(n)) for x in J]
    v=[sum(A[-1][j]*J[j][k] for j in range(n)) for k in range(n)]
    t=A[-1][-1]*D-sum(x*y for x,y in zip(A[-1],u))
    assert t==det(A)
    B=[]
    for i in range(n):
        B.append([])
        for j in range(n):
            d,w=divmod(t*J[i][j]+u[i]*v[j],D)
            assert not w;B[-1].append(d)
        B[-1].append(-u[i])
    B.append([-x for x in v]+[D])
    assert B==adj(A)
    c+=1
print('PASS 350 fraction-free adjugate extensions against literal determinant minors')
