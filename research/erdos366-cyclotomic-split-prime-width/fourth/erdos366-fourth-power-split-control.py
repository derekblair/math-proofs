from math import gcd,isqrt

def factor(N):
    f={}
    p=2
    while p*p<=N:
        while N%p==0:
            f[p]=f.get(p,0)+1
            N//=p
        p+=1
    if N>1: f[N]=1
    return f

U,V=[1],[0]
for n in range(102):
    U.append(U[-1]+2*V[-1])
    V.append(U[-2]+V[-1])
for k in range(50):
    t=U[2*k+1]
    j=k if k%2 else k+1
    assert t*t-2*V[2*k+1]**2==-1
    assert t*t-1==8*U[k]*V[k]*U[k+1]*V[k+1]
    assert V[j]%2==1
    assert gcd(V[j],t*t+1)==1
    assert gcd(V[j],U[k]*U[k+1]*V[2*k+1-j])==1
    assert U[j]**2-2*V[j]**2==-1
small=[U[2*k+1] for k in (0,1,6,7)]
assert small==[1,7,47321,275807] and V[7]==169
assert factor(7**4-1)=={2:5,3:1,5:2}
assert (47321**4-1)%5==0 and (47321**4-1)%25!=0
assert (275807**4-1)%17==0 and (275807**4-1)%289!=0
for t in range(2,401):
    for s,m in [(-1,4),(1,8)]:
        got=any(p%m==1 and v%2 for p,v in factor(t**4+s).items())
        assert got==(not(s==-1 and t==7))
print('50 exact Pell splits, four terminal indices, and 798 direct fourth-neighbor factorizations passed.')
