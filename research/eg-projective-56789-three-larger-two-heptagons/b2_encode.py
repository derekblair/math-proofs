from geom import *
for J,b,R in json.load(open('b2_regions.json')):
 forced={0,1}
 more=[i for i,r in enumerate(R) if i not in forced and len(r)==3]
 for t in range(len(more)+1):
  for choice in combinations(more,t):
   fill=forced|set(choice)
   seats={v:[(i,j) for i,r in enumerate(R) if i not in fill for j,x in enumerate(r) if x==v] for v in range(5)}
   for T in product(((7,4),(8,3),(9,2),(9,3)),repeat=4):
    degrees=[7,*[d for d,m in T]]
    if any(degrees[v]==9 and 4-sum(v in p for p in J)>3 for v in range(1,5)):continue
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
