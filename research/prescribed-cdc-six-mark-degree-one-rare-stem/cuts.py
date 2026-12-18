from fractions import Fraction as F
from itertools import product
P={}
for line in open('POLYGONS.txt'):
    a,b,n,*v=map(int,line.split())
    assert len(v)==2*n
    P[a,b]=list(zip(v[::2],v[1::2]))
products=[]
compatible=lambda d,e: all(x+y>=4 for x,y in zip(d,e))
for d,e in product(P,repeat=2):
    if min(d)>=1 and compatible(d,e):
        products.extend(F(x[0]*y[0],512**2) for x,y in product(P[d],P[e]))
assert min(products)==F(-7,32) and max(products)==F(3,8)
assert max(a for a,b in P[3,3])==32
assert P[1,1]==[(-512,0)]
for d,S in P.items():
    if min(d)>=2:
        assert all(a<512 and 512+a-2*abs(b)>0 for a,b in S)
for d,sgn in [((1,2),-1),((2,1),1)]:
    assert all(a<512 and 512+a+sgn*2*b>0 for a,b in P[d])
    for e in P:
        if compatible(d,e):assert all(512+a+2*abs(b)<=1024 for a,b in P[e])
assert F(25,64)>F(3,8) and F(15,32)>F(7,16) and F(1,2)>F(7,16)
print(len(products),'robust compatible vertex products; exact range',min(products),max(products))
