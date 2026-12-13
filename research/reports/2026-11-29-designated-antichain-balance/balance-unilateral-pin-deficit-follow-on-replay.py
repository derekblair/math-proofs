#!/usr/bin/env python3
"""Exact coefficient replay for the unilateral 7/6 and 4/3 deficits."""
from fractions import Fraction as F
from math import comb

def add(*a):
    return [sum(x[i] if i<len(x) else 0 for x in a) for i in range(max(map(len,a)))]

def prod(a,b):
    q=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            q[i+j]+=x*y
    return q

def scale(a,k):
    return [k*x for x in a]

def shift(a,t):
    return [sum(a[j]*comb(j,i)*t**(j-i) for j in range(i,len(a))) for i in range(len(a))]


# 7/6: direct degree-six positivity from two explicit squares.
row=add(prod([F(29,6),F(3,2)],[F(11,6),1]),
        scale(prod([F(89,30),F(11,9)],[F(89,30),F(11,9)]),-1))
assert row==[F(3,50),F(179,540),F(1,162)]
b=scale([9-F(289,30),6,1],F(18,67))
w=add([F(19,5)],scale(b,F(11,9)))
p=scale(add(prod(prod(w,w),[4,4,1]),
            scale(prod(add(prod(b,b),scale(b,3),[3]),[5,2]),-4)),1010025)
assert p==[1253380,2355592,-6137780,469920,3509400,1159200,108900]
s=scale(prod([F(-3,5),0,1],[F(-3,5),0,1]),3475000)
t=[0]+scale(prod([F(-11,5),1],[F(-11,5),1]),465000)
r=[2380,104992,78220,4920,34400,1159200,108900]
assert add(s,t,r)==p and min(r)>0
assert F(7,6)/6==F(7,36)
print('7/6 certificate:',p)

# 4/3: enhanced pure-pair reverse bound retains (w+K)^2.
row=add(prod([F(14,3),F(3,2)],[F(5,3),1]),
        scale(prod([F(11,4),F(11,9)],[F(11,4),F(11,9)]),-1))
assert row==[F(31,144),F(4,9),F(1,162)]
b=scale([9-F(109,12),6,1],F(18,67))
w=add([F(41,12)],scale(b,F(11,9)))
z=[4,4,1];r=[5,2];t=add(prod(w,z),r)
p=scale(add(prod(t,t),scale(prod(prod(add(prod(b,b),scale(b,3),[3]),r),z),-4)),646416)
assert p==[70913920,103591808,38079792,-5612488,4627993,11485920,5406288,1020672,69696]
assert min(p[:2])>0 and p[2]+p[3]>0 and min(p[4:])>0
tail=shift(p,1)
assert tail==[229583601,278995500,268349406,275510940,183754153,69260736,14502480,1578240,69696]
assert min(tail)>0 and F(4,3)/6==F(2,9)
print('4/3 certificate:',p)

# 29/20: same enhanced reverse, prove polynomial positivity with two
# exact unit-interval Bernstein tests and a positive translated-power tail.
def bern(p):
    n=len(p)-1
    return [sum(F(p[j]*comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]

row=add(prod([F(91,20),F(3,2)],[F(31,20),1]),
        scale(prod([F(53,20),F(11,9)],[F(53,20),F(11,9)]),-1))
assert row==[F(3,100),F(143,360),F(1,162)]
u0=F(29,10)
b=scale([u0*u0-F(35,4),2*u0,1],F(18,67))
w=add([F(16,5)],scale(b,F(11,9)))
z=prod([u0-1,1],[u0-1,1]);r=[2*u0-1,2];t=add(prod(w,z),r)
p=scale(add(prod(t,t),scale(prod(prod(add(prod(b,b),scale(b,3),[3]),r),z),-4)),28056250000)
assert p==[1819419469129,2095985964580,-321764305800,-1317366119000,-293090887500,
           329595100000,202509500000,41880000000,3025000000]
mins=[min(bern(shift(p,i))) for i in (0,1)]
assert mins==[1819419469129,F(17377376333378,7)] and min(mins)>0
tail=shift(p,2)
assert tail==[19138642223089,62730898913380,93273905680200,70796830781000,
              30267830112500,7632829100000,1127629500000,90280000000,3025000000]
assert min(tail)>0 and F(29,20)/6==F(29,120)
print('29/20 certificate:',p,'Bernstein minima:',mins,'tail:',tail)
