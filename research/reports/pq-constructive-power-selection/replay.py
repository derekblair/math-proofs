from fractions import Fraction as F
from itertools import product
from random import Random

def normalize(v):
    return [F(x,sum(v)) for x in sorted(v,reverse=True)]

def check(f,g):
    q=len(f)
    L=[i for i in range(q) if f[i]>g[i]]
    R=[i for i in range(q) if f[i]<g[i]]
    if not L or not R or max(L)>=min(R):return None
    d=[abs(a-b) for a,b in zip(f,g)]
    D=sum(d[i] for i in L)
    assert D==sum(d[j] for j in R)
    A=[[F(0)]*q for i in range(q)]
    B=[[F(0)]*q for i in range(q)]
    tests=0
    for i,j in product(L,R):
        w=d[i]*d[j]/(D*(f[i]-f[j]))
        A[i][j]=A[j][i]=w
        for x,y in ((i,j),(j,i)):
            forward=d[x]/abs(f[x]-f[y])
            reverse=f[x]*d[y]/(g[y]*abs(f[x]-f[y]))
            assert 0<=forward<=1
            assert 0<=reverse<=1
            assert d[y]/D*forward==A[x][y]
            B[y][x]=d[x]/D*reverse
            tests+=2
    for i in range(q):
        A[i][i]=1-sum(A[i])
        B[i][i]=1-sum(B[i])
        assert A[i][i]>=0 and B[i][i]>=0
    for j in range(q):
        assert sum(A[i][j] for i in range(q))==1
        assert sum(A[i][j]*f[i] for i in range(q))==g[j]
        for i in range(q):assert B[j][i]*g[j]==A[i][j]*f[i]
    return tests

def main():
    rng=Random(5184)
    hits=terms=0
    for _ in range(1200):
        q=rng.randrange(2,21)
        a=normalize([rng.randint(1,101) for j in range(q)])
        b=normalize([rng.randint(1,101) for j in range(q)])
        if rng.randrange(2):
            u=F(rng.randint(1,10),10)
            b=[u*x+(1-u)/q for x in a]
        for f,g in ((a,b),(b,a)):
            r=check(f,g)
            if r is not None:
                hits+=1;terms+=r;break
    assert hits>500
    print(f'{hits} rational single-crossing kernels; {terms} exact forward/reverse probability bounds and balance checks.')

if __name__=='__main__':main()
