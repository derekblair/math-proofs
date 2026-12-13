from itertools import product
from random import Random
from replay9 import magnus

def mul(a,b,p):
    n=len(a)
    return [[sum(a[i][k]*b[k][j] for k in range(n))%p for j in range(n)] for i in range(n)]

def gen(v,p):
    n=len(v)+1
    a=[[int(i==j) for j in range(n)] for i in range(n)]
    b=[row[:] for row in a]
    for i,x in enumerate(v):
        a[i][i+1]=x
        q=1
        for j in range(i+1,n):
            q=-q*v[j-1]%p
            b[i][j]=q
    return a,b

def test():
    rng=Random(330)
    checks=0
    for c,p in product(range(1,8),(2,7,257,65537)):
        for _ in range(60):
            vs={z:[rng.randrange(p) for _ in range(c)] for z in '12'}
            g={z:gen(v,p) for z,v in vs.items()}
            W=[]
            for i in range(rng.randrange(1,25)):
                W.append(rng.choice([z for z in '012' if not W or z!=W[-1]]))
            W=''.join(W)
            n=c+1
            mat=[[int(i==j) for j in range(n)] for i in range(n)]
            for i,z in enumerate(W):
                if z!='0':
                    mat=mul(mat,g[z][i%2],p)
            ex=magnus(W,c)
            for i in range(n):
                for j in range(i+1,n):
                    ans=0
                    for u,m in ex.items():
                        if len(u)!=j-i: continue
                        t=m
                        for k,z in enumerate(u,i):
                            t=t*vs[z][k]%p
                        ans=(ans+t)%p
                    assert mat[i][j]==ans,(c,p,W,i,j)
                    checks+=1
    print(f'PASS {checks} exact upper-triangular coefficient checks')

if __name__=='__main__':
    test()
