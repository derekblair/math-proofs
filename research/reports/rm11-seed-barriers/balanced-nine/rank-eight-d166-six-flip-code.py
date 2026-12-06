from itertools import product
from math import comb
n=25
J=(8,10,11,12)
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def K(r,w):return sum((-1)**i*C(w,i)*C(n-w,r-i) for i in range(r+1))
M=[[K(r,0)+K(r,n),*[2*K(r,j) for j in J]] for r in range(0,n+1,2)]
seen=0
for a in range(16):
    for b in range(256-a):
        for c in range(256-a-b):
            v=(a,b,c,255-a-b-c)
            if sum(x*(n-2*j)**2 for x,j in zip(v,J))!=256*n-n*n:
                continue
            seen+=1
            moments=[q[0]+sum(x*y for x,y in zip(q[1:],v)) for q in M]
            assert any(x<0 or x%512 for x in moments)
assert seen>0
v=[((8-2*i+1)%3)-1 for i in range(8)]
assert [i for i in range(8) if v[i]*(-1)**i==1]==[2,3]
assert {t for t in range(-6,7) if abs(54-6*t) in {4,12,20,36}}=={3}
print(f"All {seen} code moments and the five-spike peak signs checked.")
