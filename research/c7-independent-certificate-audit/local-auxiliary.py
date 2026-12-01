import json,itertools as it
from collections import Counter
D=json.load(open('base_c7.json'));X=set(D['X']);N=7**5
powers=[7**j for j in range(5)]
def nb(i):
 x=[(i//v)%7 for v in powers]
 return it.product(*[(((v-1)%7)*w,v*w,((v+1)%7)*w) for v,w in zip(x,powers)])
def close(i):return (sum(v) for v in nb(i))
def hood(S):return set().union(*(set(close(i)) for i in S))
H,V=hood(D['PH']),hood(D['PV']);bad=H&V
neutral=lambda x:int(x not in H and x not in V)
allowed=set(range(N))-bad
assert X<=allowed and all(set(close(i))&X=={i} for i in X)
X0=X.copy()
def score(S):return len(S),sum(map(neutral,S))
print('baseline',score(X),'allowed',len(allowed),flush=True)

A=sorted(X);pos={x:k for k,x in enumerate(A)};W=sum(neutral(x)<<k for k,x in enumerate(A))
base=score(X);NBS={}
opts=[]
for i in sorted(allowed-X):
 n=set(close(i)); S=n&X
 if len(S)<=4:
  NBS[i]=n;opts.append((i,sum(1<<pos[x] for x in S),neutral(i)))
print('eligible',Counter(m.bit_count() for i,m,p in opts),flush=True)
for maxr in (3,4):
 T=[r for r in opts if r[1].bit_count()<=maxr]
 Xs=[i for i,m,v in T];os=[m for i,m,v in T];ns=[v for i,m,v in T]
 B=[sum(1<<j for j,x in enumerate(Xs) if x not in NBS[y]) for y in Xs]
 best=None; nodes=[0]*5
 def rec(A,mask,p,more):
  global best
  rem=mask.bit_count()
  nodes[len(A)]+=1
  s=(len(X)-rem+len(A),base[1]-(mask&W).bit_count()+p)
  if s>base and (not best or s>best[0]):
   best=(s,A,mask);print('MOVE candidate',maxr,s,[Xs[i] for i in A],flush=True)
  if len(A)>=maxr:return
  while more:
   bit=more&-more;i=bit.bit_length()-1;more^=bit
   tmp=mask|os[i]
   if tmp.bit_count()<=maxr:
    rec(A+[i],tmp,p+ns[i],more&B[i])
 rec([],0,0,(1<<len(T))-1)
 print('done',maxr,nodes,best,flush=True)
 assert best is None
