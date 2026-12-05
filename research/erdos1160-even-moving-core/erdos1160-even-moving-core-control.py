import hashlib, sys
from math import comb, prod
from functools import lru_cache
data=sys.stdin.buffer.read()
assert hashlib.sha256(data).hexdigest()=="18f2473a8e76b4bf690504e6f5f07e8f924885cde70ba3a382235449414092ff"
rows=data.decode().splitlines()
assert len(rows)==50000
@lru_cache(None)
def gl(t,q):
    return prod(q**t-q**i for i in range(t))
@lru_cache(None)
def gaussian(n,k):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return gaussian(n-1,k-1)+2**k*gaussian(n-1,k)
@lru_cache(None)
def inv(s):
    return sum(gaussian(s,b)*gaussian(s-b,b)*gl(b,2) for b in range(s//2+1))
@lru_cache(None)
def count(k,non):
    if k<0:return 0
    answer=0
    for s in range(k+1):
        for t in range((k-s)//2+1):
            w=k-s-2*t
            for y in range(w//2+1):
                x=w-2*y; c=s+x
                if 4*c>3*k:continue
                E=x*(s*(s+1)//2+t*t)+2*y*(s*t+t*(t+1)//2)
                E+=s*comb(x,2)+2*(s+t)*comb(y,2)+(2*t+1)*x*y
                U=comb(x+y,x)*2**E
                if non:
                    U*=inv(s)*(gl(t,4)//gl(t,2))*2**((s+t)*w+c)
                answer+=U
    return answer
small=[1,1,2,5,14,51,267,2328,56092,10494213,49487367289]
special={6:1543,7:20169,8:1090235,9:408641062}
used=set()
def lower(m):
    if m<=10:return small[m]
    z=(-3,-2,-1)[m%3];r,d=(2*m+z)//3,(m-z)//3
    return 2**((r*r*d+r*d)//2-d*d-r*r)
for a in range(80):
    L=lower(a+2); U=count(a,False)+count(a-1,True)
    if U>=L:
        n=3*2**a
        assert a in special and int(rows[n-1])==special[a]<L
        used.add(a)
    print(a,U.bit_length(),L.bit_length(),a in used)
assert used==set(special)
for x in range(4):
    a=x+80
    assert 505*a**3-34560*a*a-436224*a-452608==505*x**3+86640*x*x+3730176*x+2025472
print("ODD-COMPLEMENT-MOVING-CORE-ALL-HEIGHTS-PASS")
