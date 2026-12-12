from itertools import combinations
CORE={tuple(sorted((i,(i+1)%8)))for i in range(8)}
CORE.update((min(a,b),max(a,b)) for a,b in [(1,8),(8,9),(9,2),(5,10),(10,11),(11,6),(10,12),(12,13),(13,4)])
MARK={2,4,6};SUPER={3,7}
G={v:[] for v in range(14)}
for a,b in CORE:G[a].append(b);G[b].append(a)
assert all(len(z)<=3 for z in G.values())
block={}
D=set()
def add(a,b):D.add(tuple(sorted((a,b))))
c=0
baseE=((0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,3),(1,6),(4,6))
for v,ne in G.items():
 if v in MARK:
  V=list(range(c,c+3));c+=3
  for a,b in combinations(V,2):add(a,b)
  block[v]=dict(zip(sorted(ne),V))
 elif v in SUPER:
  V=list(range(c,c+7));c+=7
  for a,b in baseE:add(V[a],V[b])
  assert len(ne)==2
  block[v]=dict(zip(sorted(ne),(V[2],V[5]))) # both are the marked ports
 else:
  block[v]={u:c for u in ne};c+=1
for a,b in CORE:add(block[a][b],block[b][a])
H={v:set() for v in range(c)}
for a,b in D:H[a].add(b);H[b].add(a)
def cycle_counts(H):
 sizes={}
 for root in H:
  def f(v,path):
   for w in H[v]:
    if w==root and len(path)>=3 and path[1]<v:sizes[len(path)]=sizes.get(len(path),0)+1
    elif w>root and w not in path:f(w,path+(w,))
  f(root,(root,))
 return sizes
sizes=cycle_counts(H)
assert not set(sizes)&{4,8,16,32,64}
assert sum(len(w) for w in H.values())==2*len(D)
assert all(2<=len(w)<=3 for w in H.values())
print('original open-port patch',c,'vertices',len(D),'edges',sum(len(w)==2 for w in H.values()),'ports')
print('cycle counts',sorted(sizes.items()))
print('Tariff donor capacity 2; receives requests of 1+1+1/2 = 5/2.')
