from fractions import Fraction as F
from itertools import accumulate, product
from random import Random
from math import prod

def concave_hull(data):
    U=[]
    for x,y in enumerate(data):
        U.append((x,y))
        while len(U)>=3:
            (x0,y0),(x1,y1),(x2,y2)=U[-3:]
            if (y1-y0)*(x2-x1)>=(y2-y1)*(x1-x0): break
            U.pop(-2)
    R=[]
    for (x0,y0),(x1,y1) in zip(U,U[1:]):
        R+= [y0+F(x-x0,x1-x0)*(y1-y0) for x in range(x0,x1)]
    return R+[U[-1][1]]

def increments(s):
    return [b-a for a,b in zip(s,s[1:])]

def check(f,target,err):
    q=len(f)
    A=[F(0),*accumulate(f)]
    B=[F(0),*accumulate(target)]
    lower=[F(0)]+[max(b,a-err) for a,b in zip(A[1:-1],B[1:-1])]+[F(1)]
    R=concave_hull(lower)
    r=increments(R)
    assert r==sorted(r,reverse=True) and min(r)>=0 and sum(r)==1
    assert all(b<=z<=a<=z+err for a,b,z in zip(A,B,R))
    d=[a-b for a,b in zip(A,R)]
    t=[e/(x-y) for e,x,y in zip(d[1:-1],f,f[1:])]
    T=[[F(0)]*q for _ in range(q)]
    for i,w in enumerate(t):
        T[i][i+1]=T[i+1][i]=w
    for i in range(q):
        leave=sum(T[i])
        assert 0<=leave<=1
        T[i][i]=1-leave
    for j in range(q):
        assert sum(T[i][j] for i in range(q))==1
        assert sum(T[i][j]*f[i] for i in range(q))==r[j]
    return T

def main():
    rng=Random(62509)
    checked=0
    conditional=0
    for q in range(2,40):
        for _ in range(32):
            K=sorted(rng.sample(range(1,500),q),reverse=True)
            f=[F(k,sum(K)) for k in K]
            a=F(rng.randrange(0,10),10)
            target=[a*x+(1-a)/q for x in f]
            gap=min(x-y for x,y in zip(f,f[1:]))
            T=check(f,target,gap/100)
            j=rng.randrange(q)
            rj=sum(T[i][j]*f[i] for i in range(q))
            assert rj>0
            posterior=[T[i][j]*f[i]/rj for i in range(q)]
            assert sum(posterior)==1
            beta=rj**3
            err=sum(f[i]*(1-T[i][i]) for i in range(q))
            for z in product(range(2),repeat=3):
                # Bound any fixed pattern of moved/held bins conditioned
                # on the same observed intermediate atom at all 3 sites.
                if not any(z):continue
                actual=prod((1-posterior[j]) if x else posterior[j] for x in z)
                assert actual*beta<=3*err
                conditional+=1
            checked+=1
    print(f'{checked} exact adjacent-transport fixtures; {conditional} conditional-loss checks')
if __name__=='__main__':main()
