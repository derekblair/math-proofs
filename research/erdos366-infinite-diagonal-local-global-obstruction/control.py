from math import gcd, isqrt

a,b,q,r=2,3,341,101
assert q==11*31 and q*a**3-r*b**3==1 and gcd(q,r)==1
assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in (11,31,101))

def lift(p,k,z,c,goal):
    m=p
    assert (c*z**3-goal)%p==0
    for _ in range(1,k):
        assert (c*z**3-goal)%m==0
        w=(c*z**3-goal)//m
        z+=m*((-w)*pow(3*c*z*z,-1,p)%p)
        m*=p
        assert (c*z**3-goal)%m==0
    return z%m

def local(p,k):
    m=p**k
    if q%p==0:
        return 0,lift(p,k,b,-r,1)*pow(r,-1,m)%m
    if r%p==0:
        return lift(p,k,a,q,1)*pow(q,-1,m)%m,0
    return (a*pow(q,-1,m))%m,(b*pow(r,-1,m))%m

N=0
for p in (2,3,5,7,11,13,31,101):
    for k in (1,2,3,5,8):
        X,Y=local(p,k)
        assert (q**4*X**3-r**4*Y**3-1)%p**k==0
        N+=1
print(N, 'exact local prime-power tests passed')
