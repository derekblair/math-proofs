from math import gcd,isqrt

def primes_to(B):
    s=bytearray([1])*(B+1)
    s[0]=s[1]=0
    for p in range(2,isqrt(B)+1):
        if s[p]: s[p*p::p]=bytes((B-p*p)//p+1)
    return [p for p,c in enumerate(s) if c]

B=5000
P=primes_to(isqrt(B**3+1))
def odd_split_factors(n):
    ans=[]
    for p in P:
        if p*p>n: break
        v=0
        while n%p==0:
            n//=p
            v+=1
        if v%2 and p%3==1: ans.append(p)
    if n>1 and n%3==1: ans.append(n)
    return ans

# Factor x^3 +- 1 directly, without using either cyclotomic or Pell split.
ex=[]
for x in range(2,B+1):
    for s in (-1,1):
        n=x**3+s
        if not odd_split_factors(n):
            ex.append((x,s,n))
assert ex==[(2,1,9),(23,1,12168)]
print("Direct exact neighbor factorizations",2*(B-1),"exceptions",ex)

U,V=[1],[0]
for i in range(100):
    U.append(2*U[-1]+3*V[-1])
    V.append(U[-2]+2*V[-1])
for k in range(50):
    n=2*k+1
    assert 3*V[n]-1==2*((3*V[n]-1)//2)
    assert V[n]-1==2*U[k+1]*V[k]
    assert V[n]+1==2*U[k]*V[k+1]
    assert gcd(U[k+1],V[k]) in (1,2)
    assert gcd(U[k],V[k+1]) in (1,2)
    for s in (-1,1):
        x=(3*V[n]+s)//2
        assert x*x-s*x+1==3*(U[n]//2)**2
print("Pell indices and factorizations",50)
