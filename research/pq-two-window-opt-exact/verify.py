import json
from itertools import combinations, product
p=json.load(open('TWO-WINDOW-CERT.json'))
assert {(j['n'],j['w']) for j in p}=={(n,w) for n in range(3,9) for w in range(1,n)} and len(p)==27
for i in p:
 n,w,H,D=(i[key] for key in ('n','w','supports','clique'))
 raw=[set(range(a,a+w)) for a in range(n-w+1)]+[set()]
 demands=set()
 for x,y in product(raw,repeat=2):
  live=[u for u in range(n) if u not in x|y]
  for a in live:
   if a-1 in live:continue
   b=a
   while b+1 in live:b+=1
   demands.add((sum(1<<u for u in live),sum(1<<u for u in range(a,b+1))))
 assert len(H)==len(set(H)) and len(D)==len(set(tuple(r) for r in D)) and len(D)<=len(H)
 assert all(tuple(d) in demands for d in D)
 assert all((c&~m) or (f&~l) for (l,c),(m,f) in combinations(D,2))
 assert all(any(c&h==c and h&l==h for h in H) for l,c in demands)
 # Fix the certified clique in distinct colors without loss of generality.
 nodes=sorted((l,c) for l,c in demands if not any(f==c and m!=l and m&l==m for m,f in demands))
 E=[sum(1<<j for j,(m,f) in enumerate(nodes) if (c&~m) or (f&~l)) for l,c in nodes]
 steps=0
 if len(D)<len(H):
  witness=[nodes.index(tuple(d)) for d in D]
  color_mask=[1<<q for q in witness]
  K=len(H)-1
  def can_color(todo):
   global steps
   steps+=1
   if not todo:return True
   candidates=[]
   for v in range(len(nodes)):
    if todo>>v&1:
     banned=[j for j,c in enumerate(color_mask) if E[v]&c]
     candidates.append((len(banned),(E[v]&todo).bit_count(),v,banned))
   _,_,v,banned=max(candidates)
   rest=todo^(1<<v)
   for j,c in enumerate(color_mask):
    if j in banned:continue
    color_mask[j]=c|(1<<v)
    possible=can_color(rest)
    color_mask[j]=c
    if possible:return True
   if len(color_mask)<K:
    color_mask.append(1<<v)
    possible=can_color(rest)
    color_mask.pop()
    if possible:return True
   return False
  assert not can_color(((1<<len(nodes))-1)^sum(color_mask))
 adjacent_depth=((n+2)**2)//4-1
 print(n,w,'real histories demands',len(demands),'optimum',len(H),'lower-check nodes',steps,('immediate-window depth '+str(adjacent_depth) if w==1 else ''))
