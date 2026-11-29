"""Exact coefficient checks for the large displacement image reduction."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
import runpy,sys
d=runpy.run_path(sys.argv[1] if len(sys.argv)>1 else "../verify_slit.py")
R=d["R"]
def reduce_row(w,k):
    z=Counter()
    for (i,j),c in w:z[i,j%k]+=c
    return tuple(tuple(z[i,j] for j in range(k))for i in (0,1))
def aug(row,i):return sum(c for (z,j),c in row if z==i)
def cyclo(v):return(v[0]-v[2],v[1]-v[2])
r2=[x for x in R[2] if aug(x,1)==-1]
assert len(r2)==3
# In (a,d) coordinates this is -(I+T)a-d = -Ta-b.
assert {reduce_row(x,2) for x in r2}=={((-1,-1),(-1,0))}
r3=list(R[3]);assert len(r3)==4
assert {reduce_row(u,3)[0] for u in r3}=={(-1,-1,-1)}
assert {cyclo(reduce_row(u,3)[1]) for u in r3}=={(0,0),(0,-1),(1,0),(-1,-1)}
assert [reduce_row(u,3)[1] for u in r3 if cyclo(reduce_row(u,3)[1])==(0,0)]==[(-1,-1,-1)]
assert Counter((aug(x,0),aug(x,1))for x in r3)==Counter({(-3,-2):2,(-3,-1):1,(-3,-3):1})
assert max(Fraction(4,5),Fraction(1,27)+Fraction(1,5)+Fraction(2,5),Fraction(5,27)+Fraction(3,5)+Fraction(1,5))<1
assert max(Fraction(4,5),Fraction(1,27)+Fraction(1,3)+Fraction(2,5),Fraction(5,27)+Fraction(1,3)+Fraction(1,5))<1
assert max(Fraction(1,27)+Fraction(1,9)+Fraction(2,3),Fraction(5,27)+Fraction(3,9)+Fraction(1,3))<1
print("PASS: residual gap-2 and gap-3 exact rows and all three large-image bounds")
W='01012012012012102012102102102012'
def scale(A,j,k=1):
    a,b=PRE[j%3]
    return tuple((k*(x*a-y*b),k*(x*b+y*a-y*b))for x,y in A)
def plus(A,B,k=1):return tuple(tuple(x+k*y for x,y in zip(a,b))for a,b in zip(A,B))
PRE=[(1,0),(0,1),(-1,-1)]
n=0;s=r=0;w=[];B=[(0,0,0,((0,0),(0,0)))]
for l in map(int,W):
    if l==1:w.append((r,1-2*s));n+=1-2*s
    elif l==2:
        assert(s,r)in((0,0),(1,1));r^=1
    s^=1;v=[(0,0),(0,0)];q=0
    for t,k in reversed(w):
        x,y=PRE[(q-(k<0))%3];u,z=v[t];v[t]=(u+k*x,z+k*y);q+=k
    B.append((s,r,n,tuple(v)))
assert B[-1]==(0,0,3,((0,0),(0,0)))
L=set();pure=set()
for x,y in combinations(B[:-1],2):
    if x[:2]!=y[:2]:continue
    r=(y[2]-x[2])%3
    D=scale(plus(x[3],y[3],-1),-x[2])
    if r==0:pure.add(D)
    else:L.add(scale(D,1,-1) if r==2 else D)
assert len(pure)==8 and all(u==(-x,-y)for (x,y),u in pure)
assert all(D in {scale(((0,0),(1,0)),r,z)[1] for r in range(3) for z in (-2,-1,1,2)}
           |{scale(((0,0),(-1,1)),r,z)[1] for r in range(3)for z in (-1,1)}
           for a,D in pure)
assert len(L)==14
counts=[]
for k in (0,1,2):
    H=[]
    for a,b in L:
        x,y=sum(a)%3,sum(b)%3
        if (x==y==0 if k==0 else (x+k*y)%3==0):H.append((a,b))
    counts.append(len(H))
assert counts==[0,0,4]
print("PASS: order-three return tape, pure unit/rank checks, mixed profile (0,0,4)")

assert all((x*x+x+1)%5 for x in range(5))
assert max(Fraction(4,25),Fraction(1,25)+Fraction(1,5)+Fraction(2,25),
           Fraction(5,25)+Fraction(3,5)+Fraction(1,25))<1
print("PASS: irreducible mod-five quadratic and size-25 bounds")
