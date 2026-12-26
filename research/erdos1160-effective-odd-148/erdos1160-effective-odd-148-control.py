from fractions import Fraction as F
from math import factorial
rho, R, sigma = F(84,53), F(485,306), F(23,10)
assert 3**53 > 2**84 and 3**306 < 2**485
assert 5**10 > 2**23 and 5**20 > 3**29
assert 2**8 > 3**5 and 8**4 > 3**3
def ceil_log(x, p):
    k, power = 0, 1
    while power < x:
        k, power = k+1, power*p
    return k
def floor_log(x, p):
    k, power = 0, 1
    while power*p <= x:
        k, power = k+1, power*p
    return k
def higman(m):
    z = (-3,-2,-1)[m%3]
    r,d = (2*m+z)//3,(m-z)//3
    assert r+d==m and 1<=d<=r
    return (r*r*d+r*d)//2-d*d-r*r
def gate(m,a):
    W=a*R
    assert 0<=W<=m
    A=max(a,m//sigma)
    return max(F(m)**3/sigma**2,W**3/rho**2+(m-W)**3/sigma**2)/8+(8*A+279+F(1,3))*m
def block_bound(a,B):
    jmax, ellmax = min(a,floor_log(B,3)),floor_log(B,5)
    T=ceil_log(B**40,3)
    best, models = 0, 0
    for ell in range(1,ellmax+1):
        for j in range(min(jmax,(T-5*ell)//40)+1):
            k,L = a-j,ell+j
            D=C=0
            for i in range(L):
                if i==0: q=40*k
                elif i<=ell: q=40*k+T-58*(ell-i)
                else: q=40*(k+i-ell)+T
                D+=q
                C+=(i+1)*q
            assert C>=0 and D>=0
            extra=ceil_log(factorial(L)//factorial(j),3)
            extra+=ceil_log(jmax+1,3)+ceil_log(a+1,3)+ceil_log(ellmax+1,3)
            def exponent(d):
                return 40*(d*k*(k-d)//2+extra)+D*d+C
            idx=(20*k*k+D)//(40*k) if k else 0
            ranks={max(1,min(k,d)) for d in (idx,idx+1)} if k else {0}
            val=max(map(exponent,ranks))
            assert val==max(exponent(d) for d in (range(1,k+1) if k else [0]))
            best=max(best,val)
            models+=1
    assert models>0
    return F(best,40)*R,models
blocks=models=0
worst=None
for m in range(148,236):
    E=higman(m)
    assert E>F(m)**3/(8*rho**2)+F(m,3)
    candidates=[a for a in range(1+(m*53)//84) if a*R<=m and gate(m,a)<E]
    alpha=max(candidates)
    assert alpha>=0 and gate(m,alpha)<E
    all_a=list(range(alpha+1,1+floor_log(2**m,3)))
    expected=[a for a in all_a if 5*3**a<=2**m]
    seen=[]
    for a in all_a:
        B=2**m//3**a
        if B<5: continue
        assert a>alpha and B>=5
        upper,n=block_bound(a,B)
        assert E>upper,(m,a,B,E,upper)
        item=(E-upper,m,a,B)
        if worst is None or item<worst: worst=item
        seen.append(a)
        blocks+=1
        models+=n
    assert seen==expected
assert worst is not None
print("m=148..235", "blocks="+str(blocks), "integer_models="+str(models))
print("minimum_margin",worst)
print("ODD-148-UNIFORM-ENVELOPE-PASS")
