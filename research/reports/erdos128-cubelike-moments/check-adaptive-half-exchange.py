#!/usr/bin/env python3
"""Check a strict separation between a fixed and adaptive exchange step."""
from fractions import Fraction as F

n=8
edges=[(0,2),(1,2),(2,7),(6,7),(1,5),(3,6),(5,7),(0,4)]
E=set(edges)|{(b,a) for a,b in edges}
A={0,3,5,6}
B=set(range(n))-A
assert not any((a,b) in E and (b,c) in E and (a,c) in E
               for a in range(n) for b in range(n) for c in range(n))
def subs(X):
    X=sorted(X)
    return [{x for j,x in enumerate(X) if mask>>j&1} for mask in range(1,1<<len(X))]
def cost(X,Y):
    return F(sum((i,j) in E for i in X for j in Y),n**2)
def exchange(S,T):
    u,v=F(len(S),n),F(len(T),n)
    d=u*cost(A,T)-v*cost(A,S)
    q=v*v*cost(S,S)+u*u*cost(T,T)-2*u*v*cost(S,T)
    z=(1-2*u)*(1-2*v)
    assert 0<=2*(1+z)*max(u,v)<=1
    return d,q,z
for S in subs(A):
    for T in subs(B):
        d,q,z=exchange(S,T)
        assert d>=0 and d+q>=0
S=A-{i for i in range(n) if (i,7) in E}
T=B&{i for i in range(n) if (i,0) in E}
assert S=={0,3} and T=={2,4}
d,q,z=exchange(S,T)
assert (d,q,z)==(F(1,256),F(-1,256),F(1,4))
assert d+(1+z)*q==F(-1,1024)
print('225 exact fixed-step exchanges pass; adaptive exchange margin:',d+(1+z)*q)
