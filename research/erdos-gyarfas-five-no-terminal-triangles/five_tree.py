from itertools import combinations, product
from collections import defaultdict
from scout3 import D
from cap5 import matrices

P5=list(combinations(range(5),2))
P4=list(combinations(range(5),4))

def fits5(dist):
 d=lambda i,j:dist[min(i,j),max(i,j)]
 out=set()
 for m in range(5):
  q=[x for x in range(5) if x!=m]
  a=q[0]
  for b in q[1:]:
   c,e=[x for x in q if x not in (a,b)]
   twice=[0]*5
   twice[a]=d(a,b)+d(a,m)-d(b,m);twice[b]=d(b,a)+d(b,m)-d(a,m)
   twice[c]=d(c,e)+d(c,m)-d(e,m);twice[e]=d(e,c)+d(e,m)-d(c,m)
   twice[m]=d(m,a)+d(m,c)-d(a,c)
   A=d(a,m)+d(b,c)-d(a,b)-d(m,c)
   B=d(c,m)+d(e,a)-d(c,e)-d(m,a)
   if any(x<0 or x%2 for x in [*twice,A,B]):continue
   w=[x//2 for x in twice];s=A//2;t=B//2
   group={a:5,b:5,m:6,c:7,e:7}
   def middle(i,j):
    X={group[i],group[j]}
    return (s if 5 in X and len(X)>1 else 0)+(t if 7 in X and len(X)>1 else 0)
   if any(w[i]+w[j]+middle(i,j)!=d(i,j) for i,j in P5):continue
   h={5:5 if s else 6,6:6,7:7 if t else 6}
   E=[(i,h[group[i]],w[i]+1) for i in range(5)]
   if s:E.append((5,6,s))
   if t:E.append((6,7,t))
   out.add(tuple(E))
 return sorted(out)

def positioned5(L,gap):
 for row in matrices(tuple(sorted(gap)),5):
  delta=dict(zip(P5,row)); exact={}; lower={}
  for i,j,k,l in P4:
   slow=delta[i,j]+delta[k,l]
   B=delta[i,k]+delta[j,l]
   C=delta[i,l]+delta[j,k]
   key=(j,k)
   if B==C:
    lower[key]=max(lower.get(key,0),(B-slow+1)//2)
    continue
   num=min(B,C)-slow
   if num<0 or num%2 or (key in exact and exact[key]!=num//2):break
   exact[key]=num//2
  else:
   low=[max(delta[i,i+1]+2,lower.get((i,i+1),0)) for i in range(4)]
   spans=[]
   for i in range(4):
    H=range(low[i],L-sum(low)+low[i]+1)
    if (i,i+1) in exact:
      n=exact[i,i+1];H=(n,) if n in H else ()
    spans.append(H)
   # g1 and g2 are most commonly fixed by 4-point forced equalities.
   for g1,g2 in product(spans[1],spans[2]):
    if g1+g2<lower.get((1,3),0) or ((1,3) in exact and g1+g2!=exact[1,3]):continue
    for g0 in spans[0]:
     for g3 in spans[3]:
      h=g0+g1+g2+g3
      if h>L:break
      V=(0,g0,g0+g1,g0+g1+g2,h)
      E=[V[j]-V[i]-delta[i,j] for i,j in P5]
      if any(w<2 or D(w+V[j]-V[i]) for w,(i,j) in zip(E,P5)):continue
      K=[(i,j) for (i,j),w in zip(P5,E) if delta[i,j]>0 and (w==2 or D(w))]
      if not K:continue
      for arcs in fits5(dict(zip(P5,(w-2 for w in E)))):
       yield V,E,K,arcs
