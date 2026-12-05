"""Balanced four-port relations of robust forest poles with two marks."""
import twomark_types as A
from itertools import product
from collections import Counter
P=((1,1,1,1),(1,1,2,2),(1,2,1,2),(1,2,2,1))
def body(S,p,q):return S[0][3*(p-1)+q-1]
def cut(S):return (S[1][1],S[1][4],S[1][0])
def leaf(S):return (S[2],S[1],1)
def rel(X,Q):
 n=1
 for value in X:n=A.xor(n,value)
 return n&1
K={}
pairs=dict()
for x,y in product(A.W,repeat=2):
 if min(a+b for a,b in zip(cut(x),cut(y)))<4:continue
 r=sum(rel([body(x,p,q),body(y,i,j)],None)<<k for k,(p,q,i,j)in enumerate(P))
 pairs[r]=pairs.get(r,0)+1
print('c2 2+2 robust relation distribution',sorted(pairs.items()))
tri={}
for x,y,z in product(A.W,A.B,A.B):
 if min(a+b+c for a,b,c in zip(cut(x),leaf(y),leaf(z)))<4:continue
 r=sum(rel([body(x,p,q),A.shift(y[0],i),A.shift(z[0],j)],None)<<k for k,(p,q,i,j)in enumerate(P))
 tri[r]=tri.get(r,0)+1
print('c3 2+1+1 robust relation distribution',sorted(tri.items()))
quad={}
for w,x,y,z in product(A.B,repeat=4):
 if min(sum(t[i]for t in (w,x,y,z))for i in (1,2))<4:continue
 r=sum(rel([A.shift(w[0],p),A.shift(x[0],q),A.shift(y[0],i),A.shift(z[0],j)],None)<<k for k,(p,q,i,j)in enumerate(P))
 quad[r]=quad.get(r,0)+1
print('c4 1+1+1+1 robust relation distribution',sorted(quad.items()))
