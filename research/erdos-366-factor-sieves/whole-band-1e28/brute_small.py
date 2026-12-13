from math import isqrt

A=5000
need=isqrt(A**3+1)
bits=bytearray(need+1)
primes=[]
for p in range(2,need+1):
    if not bits[p]:
        primes.append(p)
        if p*p<=need:
            bits[p*p::p]=bytes([1])*((need-p*p)//p+1)

def powerful(n):
    for p in primes:
        if p*p>n:break
        if n%p:continue
        n//=p
        if n%p:return False
        while n%p==0:n//=p
    return n==1

assert [a for a in range(2,A+1) if powerful(a**3-1)]==[]
assert [a for a in range(2,A+1) if powerful(a**3+1)]==[2,23]
print('Independent direct factorization: 4,999 bases each sign; no forward; exactly two reverse.')
