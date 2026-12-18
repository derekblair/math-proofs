from fractions import Fraction as F
from itertools import product
import sys
L=128
Q={}
for line in open(sys.argv[1]):
    a,b,n,*t=map(int,line.split())
    Q[a,b]=tuple((F(s,L),F(t,L)) for s,t in zip(t[::2],t[1::2]))
    assert len(Q[a,b])==n
assert (len(Q),sum(map(len,Q.values())))==(9,26)
assert Q[0,1]==((1,1),) and Q[1,0]==((1,-1),)
def convex_has(P,x):
    def side(o,a,b):
        return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    if len(P)==1:return P[0]==x
    if len(P)==2:return side(*P,x)==0 and all(min(a,b)<=c<=max(a,b) for a,b,c in zip(*P,x))
    return all(side(a,b,x)>=0 for a,b in zip(P,P[1:]+P[:1]))
for (d,X),(e,Y) in product(Q.items(),repeat=2):
    k=tuple(min(3,d[i]+e[i],1+d[1-i]+e[1-i]) for i in (0,1))
    for (a,b),(u,v) in product(X,Y):
        assert convex_has(Q[k],(b*v,(a*v+b*u)/2))
A=max(a for a,b in Q[3,3])
B=max(a+2*b for k in [(3,2),(3,3)] for a,b in Q[k])
C=max(a-2*b for k in [(2,3),(3,3)] for a,b in Q[k])
assert A==F(7,32) and B==C==F(3,8)
assert (1-A)/2==F(25,64) and (3-B)/4==F(21,32)
print('exact rational vertex-product audit; all unbounded cut-Fourier hulls closed; rare bounds 25/64 and 21/32')
