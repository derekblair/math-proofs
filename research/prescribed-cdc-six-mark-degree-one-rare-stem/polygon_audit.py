from fractions import Fraction as F
from itertools import product
import sys
L=512
Q={}
for line in open(sys.argv[1]):
    a,b,n,*t=map(int,line.split())
    Q[a,b]=tuple((F(s,L),F(t,L)) for s,t in zip(t[::2],t[1::2]))
    assert len(Q[a,b])==n
assert (len(Q),sum(map(len,Q.values())))==(12,46)
assert Q[0,1]==((1,1),) and Q[1,0]==((1,-1),)
def convex_has(P,x):
    def side(o,a,b):
        return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    if len(P)==1:return P[0]==x
    if len(P)==2:return side(*P,x)==0 and all(min(a,b)<=c<=max(a,b) for a,b,c in zip(*P,x))
    return all(side(a,b,x)>=0 for a,b in zip(P,P[1:]+P[:1]))
for (d,X),(e,Y) in product(Q.items(),repeat=2):
    k=tuple(min(4,d[i]+e[i],1+d[1-i]+e[1-i]) for i in (0,1))
    for (a,b),(u,v) in product(X,Y):
        assert convex_has(Q[k],(b*v,(a*v+b*u)/2))
S=[a+2*b for k in [(4,3),(4,4)] for a,b in Q[k]]
assert (min(S),max(S))==(F(-7,32),F(3,8))
assert (1+min(S))/4==F(25,128) and (1+max(S))/4==F(11,32)
print('exact clipped-four hull closure and rare zero lower 25/128, upper 11/32')
