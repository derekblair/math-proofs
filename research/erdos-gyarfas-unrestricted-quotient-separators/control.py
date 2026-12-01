from itertools import product
def edgeset_list(V,E):
 G={v:set() for v in V}
 for v,w in E:
  assert v!=w and w not in G[v]
  G[v].add(w);G[w].add(v)
 return G
def paths(G,a,b):
 def walk(v,seen):
  if v==b:
   yield len(seen)-1
   return
  for w in G[v]-seen:
   yield from walk(w,seen|{w})
 return set(walk(a,{a}))
def cycles(G):
 L=set()
 for v in G:
  def walk(w,seen):
   if len(seen)>=3 and v in G[w]:L.add(len(seen))
   for x in G[w]-seen:
    if x>v:walk(x,seen|{x})
  walk(v,{v})
 return L
def duplicate(V,E,a,b):
 def f(v,layer):return v if v==a or layer==0 else v+len(V)
 F={(min(f(v,t),f(w,t)),max(f(v,t),f(w,t))) for v,w in E for t in range(2)}
 assert len(F)==2*len(E)
 F.add((b,b+len(V)))
 U={f(v,t) for v in V for t in range(2)}
 assert len(U)==2*len(V)-1 and len(F)==2*len(E)+1
 return edgeset_list(U,F)
V=range(5)
P=list(product(range(2),range(2,5)))
n=0; t={0:0,1:0,2:0}
for code in range(1<<len(P)):
 E=[e for i,e in enumerate(P) if code>>i&1]
 G=edgeset_list(V,E)
 old=cycles(G)
 for a,b in P:
  L=paths(G,a,b)
  assert all(l%2 for l in L)
  extra={1+p+q for p,q in product(L,repeat=2)}
  assert all(l%2 for l in extra)
  got=cycles(duplicate(V,E,a,b))
  assert got==old|extra,(code,a,b,old,extra,got)
  assert len(L)<=2
  t[len(L)]+=1;n+=1
assert n==384 and all(t.values())
print("EG-ODD-DUPLICATION-EXACT-CONTROLS",n,"length-support-strata",t)
