from itertools import combinations
import json
from collections import deque
from functools import cache
o=json.load(open('witness.json'));E=[tuple(t) for t in o['edges']];cols=tuple(t[2] for t in E)
M={int(x):y for x,y in o['marks'].items()};S=o['track'];n=len(E)+1
V=[{} for _ in range(n)]
for j,(x,y,_) in enumerate(E):V[x][y]=V[y][x]=j
assert all(len(V[x])==(1 if x in M else 3) for x in range(n))
assert len(M)==n//2+1
assert V[o['center'][1]].get(S[0]) is not None and V[o['center'][2]].get(S[1]) is not None
def balanced(a):
 z=[0]*5
 for x,m in M.items():z[m]^=a[next(iter(V[x].values()))]
 assert z==[0]*5
 assert all(set(a[j] for j in V[x].values())=={1,2,3} for x in range(n) if x not in M)
balanced(cols)
U=[set(t) for t in V];marks=M.copy()
for L in o['tails']:
 v=[z for z in L if M[z]==0]
 assert len(v)>=2
 marks[v[-1]]=5
 assert {marks[z] for z in L}==set(range(6))
for x in S:
 del marks[x]
 z=len(U);U.extend(({x},{x}));U[x].update((z,z+1));marks[z]=0;marks[z+1]=5
@cache
def mask(x,p):
 if x in marks:return 1<<marks[x]
 m=0
 for y in U[x]-{p}:m|=mask(y,x)
 return m
I={(x,y) for x,A in enumerate(U) for y in A if mask(x,y)==mask(y,x)==63}
assert {x for x,A in enumerate(U) if sum((x,y) in I for y in A)==3}==set(o['center'][::3])
assert all((x,y) in I for x,y in zip(o['center'],o['center'][1:]))
assert len(set().union(*(set(t) for t in o['tails'])))==sum(map(len,o['tails']))
def paths(a,c,d):
 seen=set();out=[]
 for x in M:
  if x in seen or a[next(iter(V[x].values()))] not in (c,d):continue
  u,p=x,-1;L=[]
  while (zs:=[(y,j) for y,j in V[u].items() if y!=p and a[j] in (c,d)]):
   [(y,j)]=zs;L.append(j);p,u=u,y
  seen.update((x,u));out.append((x,u,L))
 return out
def cycle(P,e,skip=()):
 x,y,_=P[e];a,b=M[x],M[y]
 A={a:[]};Q=deque([a])
 while Q:
  u=Q.popleft()
  if u==b:return [e]+A[u]
  for j,(x,y,_) in enumerate(P):
   if j==e or j in skip:continue
   for f,t in ((M[x],M[y]),(M[y],M[x])):
    if f==u and t not in A:A[t]=A[u]+[j];Q.append(t)
def stem(a):return tuple(a[next(iter(V[x].values()))] for x in S)
def lock(a):
 assert stem(a)[0]==stem(a)[1];c=stem(a)[0];out=[]
 for d in (1,2,3):
  if c==d:continue
  P=paths(a,c,d)
  es=[j for j,(x,y,_) in enumerate(P) if x in S or y in S]
  if len(es)==1:out.append('same');continue
  e,f=es
  out.append('free' if cycle(P,e,[f]) else 'cut')
 return out
assert stem(cols)==(1,1) and lock(cols)==['cut','same']
def switch(a,c,d,P,es):
 b=list(a)
 for e in es:
  for j in P[e][2]:b[j]^=c^d
 balanced(b)
 return tuple(b)
for c,d in combinations((1,2,3),2):
 P=paths(cols,c,d)
 for e in range(len(P)):
  chosen=cycle(P,e)
  assert chosen is not None
  a=switch(cols,c,d,P,chosen)
  assert stem(a)[0]==stem(a)[1]
  cc=stem(a)[0]
  for dd in (1,2,3):
   if dd==cc:continue
   Q=paths(a,cc,dd)
   F=[j for j,(x,y,_) in enumerate(Q) if x in S or y in S]
   if len(F)!=2:continue
   if not (nextc:=cycle(Q,F[0],F[1:])):continue
   b=switch(a,cc,dd,Q,nextc);assert stem(b)[0]!=stem(b)[1]
   from itertools import product
   solutions=[]
   for zs in product(*(tuple(t for t in (1,2,3) if t!=h) for h in stem(b))):
    loads=[0]*6
    for v,m in marks.items():
     color=0 if v>=n else b[next(iter(V[v].values()))]
     if v>=n:
      k=(v-n)//2;color=zs[k] if (v-n)%2==0 else zs[k]^stem(b)[k]
     loads[m]^=color
    if not any(loads): solutions.append(zs)
   assert len(solutions)==1
   print('literal B2 four-anchor fixture: initially locks both palettes, two switches unlock', (c,d,chosen),(cc,dd,nextc),stem(b))
   quit()
raise AssertionError('no two switches')
