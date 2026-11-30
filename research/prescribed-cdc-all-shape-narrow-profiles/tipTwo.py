from itertools import product
from collections import Counter,defaultdict
import sys
L=(0,2,1,3);R=(0,3,1,2)
def step(X,Y,point=False):
 return frozenset((*(a[p]^b[q] for p,q in zip(x[:2],y)), *([a[x[2]]] if point else [])) for x,y in product(X,Y) for a,b in ((L,R),(R,L)))
U=[frozenset([(1,0)]),frozenset([(0,1)])]; S=set(U)
for X in U:
 for Y in U:
  Z=step(X,Y)
  if Z not in S:U.append(Z);S.add(Z)
P=[frozenset([(1,0,1)])]; T=set(P)
for X in P:
 for Y in U:
  Z=step(X,Y,True)
  if Z not in T:P.append(Z);T.add(Z)
C=[]
for X in P:
 d=Counter(row[:2] for row in X)
 if len(d)==4:C.append(Counter(d.values()))
print('unrestricted projected2',len(U),'pointed',len(P),'final profiles',len(C))
print(Counter(tuple(sorted(x.items())) for x in C),flush=True)
def ones(x):
 while x:
  j=(x&-x).bit_length()-1;x&=x-1;yield j
def create(sh):
 t=(1<<256)-1
 m=sum(1<<j for j in range(256) if j&sh==0)
 return m,t^m
M=[create(1<<i) for i in range(8)]
def shift(X,s):
 for i in ones(s):
  a,b=M[i];q=1<<i;X=((X&a)<<q)|((X&b)>>q)
 return X
def g(x,b):
 p,v=divmod(x,16)
 return 16*v+(p^(v if b else 0))
C=defaultdict(Counter)
out=open(sys.argv[2],'w') if len(sys.argv)>2 else None
for n in open(sys.argv[1]):
 k,w,*F=map(int,n.split())
 if k!=5:
  if out:out.write(n)
  continue
 F=[16*((x//32)&15)+(x&15) for x in F]; Y=[sum(1<<g(x,b) for x in F) for b in (False,True)]
 S=sum(1<<x for x in F)
 m=w-max((S&shift(Y[0],t)).bit_count() for t in range(256))
 # tau stability means unordered gauge-to-gauge distance minima identical.
 C[w][m]+=1
 if out and 4*w+2*m<=256:out.write(n)
for x,z in sorted(C.items()):print(x,dict(sorted(z.items())))

assert sum(sum(d.values()) for d in C.values())==503
assert sum(c for w in C for d,c in C[w].items() if 4*w+2*d<=256)==333
assert sum(C[64].values())==44 and min(C[64])==2
assert len(U)==6 and len(P)==32 and len(C)>=1
