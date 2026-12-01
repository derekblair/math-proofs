from geom import *
A={tuple(map(tuple,J)):dict(W) for J,W in json.load(open('h3_unrestricted_fast.json'))}
D={'B':(7,4),'O':(8,3),'N':(9,2),'M':(9,3)}
grp=[{i:(t+d*i)%6 for i in range(6)} for t in range(6) for d in (1,-1) if (t%2==0)==(d==1)]
def norm(r):return min(q[i:]+q[:i] for q in (r,r[::-1]) for i in range(len(q)))
def keyed(J,R,h):
 return tuple(sorted(e(h[a],h[b]) for a,b in J)),tuple(sorted(norm(tuple(h[v] for v in C)) for C in R))
for J,R in json.load(open('wheel6_regions.json')):
 family=[keyed(J,R,h) for h in grp]
 if family[0]!=min(family):continue
 H=[h for h,x in zip(grp,family) if x==family[0]]
 key=tuple(map(tuple,J))
 if key not in A:continue
 R=[(0,i+1,(i+1)%6+1) for i in range(6)]+R
 R=[tuple(p) if i<6 else tuple(v+1 for v in p) for i,p in enumerate(R)]
 J=[(a+1,b+1) for a,b in J]
 forced=set(range(6))
 more=[i for i,r in enumerate(R) if i not in forced and len(r)==3]
 for choice in product((0,1),repeat=len(more)):
  fill=forced|{i for i,b in zip(more,choice) if b}
  seats={v:[(i,j) for i,r in enumerate(R) if i not in fill for j,x in enumerate(r) if x==v] for v in range(1,7)}
  for w,words in sorted(A[key].items()):
   if any(''.join(w[h[i]] for i in range(6))<w for h in H):continue
   types=[D[x] for x in w]
   deg=[6]+[d for d,m in types]
   factor=[]
   for v in range(1,7):
    n=deg[v]-3-sum(v in eb for eb in J)
    factor.append([dict(zip(seats[v],r)) for r in compositions(n,len(seats[v]))])
   for P in product(*factor):
    L={x:y for z in P for x,y in z.items()}
    G,F,C=patch(R,L,fill,deg)
    marked=sum(1<<C[i] for i in range(6) if i%2)
    far=[next(iter((F[i+1]&F[(i+1)%6+1])-{C[i]})) for i in range(6)]
    allowed=sum(1<<sum(q<<i for i,q in enumerate(f)) for f in words)
    print(len(G),len(J),*(m for d,m in types),marked,*far,allowed)
    for u,row in enumerate(G):
     print(sum(1<<i for i in range(7) if u in F[i]),len(row),*sorted(row))
