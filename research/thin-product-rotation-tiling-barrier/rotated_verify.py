from itertools import product
from random import Random

n=0; wide=0
for q in [2,3,5,7]:
    V=list(product(range(q),repeat=2))
    h=len(V)
    E={(i,j) for i,(x,y) in enumerate(V) for j,(a,c) in enumerate(V) if (y-a*x-c)%q==0}
    r=Random(q+111)
    for _ in range(10000):
        R=r.randrange(1,250)
        D=r.randrange(1,max(1,int(R**.17))+1)
        u=r.sample(range(h),r.randrange(1,min(h,D)+1))
        v=r.sample(range(h),r.randrange(1,min(h,R)+1))
        K=range(r.randrange(1,min(R,12)+1))
        W={(k,b) for b in v for k in K if r.randrange(3)}
        z=len(W)
        for reverse in [False,True]:
            e=sum(((b,a) if reverse else (a,b)) in E for a in u for k,b in W)
            assert e <= z or (e-z)**2 <= D*D*R*z
            assert e <= z or (e-z)**2*D <= R**4
            n+=1; wide+=(D>1)
assert wide>0
print(n,'seeded exact-contribution rotated coverage checks')
