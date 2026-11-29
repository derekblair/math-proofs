"""Check remaining order-three monodromy on a prime displacement group."""
from itertools import combinations
import runpy,sys
W="01012012012012102012102102102012"
def plus(a,b,z=1):return (a[0]+z*b[0],a[1]+z*b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1])
U=(0,1);V=(-1,-1)
assert mul(U,V)==(1,0)
base=runpy.run_path(sys.argv[1] if len(sys.argv)>1 else '../verify_slit.py')
part=base["R"][3]
special=[]
for row in part:
 z=(0,0)
 for (i,j),c in row:
    if i==1:z=plus(z,((1,0),U,V)[j%3],c)
 if z==(0,0):
    s=sum(c for (i,j),c in row if i==0)
    t=sum(c for (i,j),c in row if i==1)
    assert (s-t,t)==(0,-3)
 special.append(z)
assert sorted(special)==sorted([(0,0),(0,-1),(1,0),(-1,-1)])
print("PASS: three nonzero cyclotomic gap-3 clashes and the exact −3b exception.")
for b in ((0,1),(1,0),(2,0)):
 s=r=x=y=0;z=(0,0);P=[(s,r,x,y,z)]
 for c in map(int,W):
    d=1-2*s
    if c==2:
       assert (s,r) in ((0,0),(1,1));r^=1
    if c==1:
       u,v=(1,0) if r==0 else b
       x=(x+d*u)%3;y=(y+d*v)%3
       z=plus(mul(U,z),(r,0)) if s==0 else mul(V,plus(z,(r,0),-1))
    s^=1;P.append((s,r,x,y,z))
 assert P[0]==P[-1]
 C=set()
 for a,b in combinations(P[:-1],2):
    if a[:4]!=b[:4]:continue
    u,v=plus(a[4],b[4],-1)
    C.add(u*u-u*v+v*v)
 assert C and C<={1,3,4,7}
 print("PASS cyclotomic C32, norms", sorted(C))
