"""Independent exhaustive checks over small decorated cyclic words."""
from itertools import product,combinations_with_replacement
from collections import Counter,defaultdict
from neutral import U,M,N,Q,L,KEY,edge,mate,step,maximum,directions,tail_bound,cap,bit,EDGES
from fractions import Fraction
Z=[(U,U,0),(M,M,1),(N,Q,2),(Q,N,2),(L,L,3)]
DS=list(directions(1))
rows=defaultdict(set); num=0
masks=[bit((U,Q)),bit((M,L)),bit((N,Q))|bit((Q,L)),bit((Q,Q))|bit((L,L)),
       bit((U,N))|bit((U,Q))|bit((U,L)),
       sum(bit(e) for e in EDGES if e[0]==e[1]),
       sum(bit(e) for e in EDGES if Q in e or L in e)]
summary=defaultdict(lambda:[0]*len(masks))
SE=[[e for e in EDGES if mask&bit(e)] for mask in masks]
for d in range(3,8):
 for word in product(Z,repeat=d):
  num+=1
  q=Counter(z[2] for z in word)
  f=(d,q[0],q[1],q[2]+q[3],q[3])
  E=Counter(edge(x[1],y[0]) for x,y in zip(word,word[1:]+word[:1]))
  v=tuple(E[e]-E[mate(e)] for e in KEY)
  assert sum(v[:3])+2*v[3]==f[3]-3*f[4]
  rows[f].add(v)
  for i,es in enumerate(SE):summary[f][i]=max(summary[f][i],sum(E[e] for e in es))
  assert tuple(-x for x in v)==tuple(sum(step(*mate(e))[i]*a for e,a in E.items()) for i in range(4))
calls=0
for f,vs in rows.items():
 for w in DS:
  ans=max(sum(a*b for a,b in zip(w,v)) for v in vs)
  assert maximum(f,w)==ans,(f,w,ans,maximum(f,w))
  q,l=tail_bound(w)
  assert ans<=q*f[3]+l*f[4]
  calls+=1
es=list(combinations_with_replacement(range(5),2))
assert all(mate(mate(e))==e for e in es)
print('checked',num,'decorated words',len(rows),'face types',calls,'exact signed potential maxima')
assert all(cap(f,m)==summary[f][i] for f in rows for i,m in enumerate(masks))
print('checked',len(rows)*len(masks),'exact decorated slot capacities')
print('all 15 signatures satisfy the mate involution; every sampled local profile satisfies the old S/long identity')
