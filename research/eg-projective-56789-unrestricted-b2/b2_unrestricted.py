from geom import *
from collections import Counter
pair={(1,2),(3,4)}
def norm(r):return min(q[i:]+q[:i] for q in (r,r[::-1]) for i in range(len(q)))
group=[]
for t,z in product(range(4),(1,-1)):
 h={0:0,**{i:((t+z*(i-1))%4)+1 for i in range(1,5)}}
 if {e(h[a],h[b]) for a,b in pair}==pair:group.append(h)
assert len(group)==4
def normrow(J,R,h):
 return tuple(sorted(e(h[a],h[b]) for a,b in J)),tuple(sorted(norm(tuple(h[v] for v in V)) for V in R[2:]))
for J,b,R in json.load(open('b2_regions.json')):
 X=[normrow(J,R,h) for h in group]
 if X[0]!=min(X):continue
 H=[h for h,x in zip(group,X) if x==X[0]]
 forced={0,1}
 more=[i for i,r in enumerate(R) if i not in forced and len(r)==3]
 for t in range(len(more)+1):
  for choice in combinations(more,t):
   fill=forced|set(choice)
   seats={v:[(i,j) for i,r in enumerate(R) if i not in fill for j,x in enumerate(r) if x==v] for v in range(5)}
   for T in product(((7,4),(8,3),(9,2),(9,3)),repeat=4):
    degrees=[7,*[d for d,m in T]]
    if any(tuple(T[h[i]-1] for i in range(1,5))<T for h in H):continue
    rules=[]
    for v in range(5):
     d0=degrees[v]-(4-sum(v in e for e in J))
     rules.append([dict(zip(seats[v],z)) for z in compositions(d0,len(seats[v]))])
    for P in product(*rules):
     D={a:b for M in P for a,b in M.items()};G,F,C=patch(R,D,fill,degrees)
     M0=sum(1<<C[i] for i in range(2))
     print(len(G),len(J),*(m for d,m in T),M0)
     for u,adj in enumerate(G):
      print(sum(1<<i for i in range(5) if u in F[i]),len(adj),*sorted(adj))
