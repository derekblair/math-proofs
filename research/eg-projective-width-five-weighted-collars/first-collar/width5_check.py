from itertools import product
from collections import Counter
n=5
def e(a,b):return tuple(sorted((a,b)))
def arcs(w):return {e(a,b) for a,b in zip(w,w[1:]+w[:1])}
base=tuple(range(5)); E=arcs(base)
nooses=Counter()
hard=[]
for signs in product((0,1),repeat=5):
 signed=tuple(i for s in (0,1) for i in base if signs[i]==s)
 best=min(sum(a!=b or a==s for a,b,s in zip(bits,bits[1:]+(1-bits[0],),signs))
          for bits in product((0,1),repeat=5))
 overlap=len(arcs(signed)&E)
 nooses[overlap,best]+=1
 if best>=3:hard.append(signs)
assert nooses=={(5,1):10,(3,2):10,(2,2):10,(0,3):2}
assert hard==[(0,1,0,1,0),(1,0,1,0,1)]
print('Signed mask collar counts',sorted(nooses.items()))
signed=(0,2,4,1,3); ports={0,1,2,3}
def pairings_with_shift(w):
 idx=[i for i,x in enumerate(w) if x in ports]
 out={}
 for off in (0,1):
  p=idx[off:]+idx[:off]
  matching=tuple(sorted(e(w[p[q]],w[p[q+1]]) for q in (0,2)))
  out[matching]=sum((p[q+1]-p[q])%len(w) for q in (0,2))
 return out
I=pairings_with_shift(signed)
G=pairings_with_shift(base)
assert I=={((0,2),(1,3)):2,((0,3),(1,2)):3}
assert G=={((0,1),(2,3)):2,((0,3),(1,2)):3}
for t in I:
 m,tlen=next((m,k) for m,k in I.items() if m!=t)
 assert any(q!=t and qlen==tlen for q,qlen in G.items())
print('Four-port planar/base shifts',sorted(I.items()),sorted(G.items()))
T={e(i,(i+2)%5):0 for i in range(5)}
T.update({(i,5+i):0 for i in range(5)})
T.update({e(5+i,5+(i+1)%5):1<<i for i in range(5)})
A=[{v if u==i else u for u,v in T if i in (u,v)} for i in range(10)]
profiles=set()
for a in range(10):
 def dfs(path,k,m):
  x=path[-1]
  if len(path)>=3 and a in A[x] and path[1]<x:
   j=T[e(x,a)]
   profiles.add((m|j,k+(j==0)))
  for y in A[x]:
   if y<=a or y in path:continue
   j=T[e(x,y)]
   dfs((*path,y),k+(j==0),m|j)
 dfs((a,),0,0)
assert len(profiles)==57
lengths=Counter(m.bit_count()+k for m,k in profiles)
assert lengths=={5:12,6:10,8:15,9:20}
print('Weighted ring linear forms',len(profiles),sorted(lengths.items()))
def power(x):return x>=4 and not(x&(x-1))
def hit(w):return any(power(k+sum(w[i] for i in range(5) if (m>>i)&1)) for m,k in profiles)
def canon(w):return min(v[i:]+v[:i] for v in (w,w[::-1]) for i in range(5))
for b,raw,orbits in (
 (5,1,{(2,2,2,2,2)}),
 (6,22,{(1,2,6,6,5),(2,2,2,2,2),(2,6,6,6,6),(5,6,6,6,6),(6,6,6,6,6)}),
):
 bad=[w for w in product(range(1,b+1),repeat=5) if not hit(w)]
 assert len(bad)==raw and {canon(w) for w in bad}==orbits
 print('Weight bound',b,'raw obstructions',raw,'dihedral orbits',sorted(orbits))
H=[set() for _ in range(15)]
def add(a,b):H[a].add(b);H[b].add(a)
for i in range(5):
 add(i,(i+2)%5);add(i,5+i);add(5+i,10+i);add(10+i,5+(i+1)%5)
for d,expected,least in ((1,{2}|set(range(5,14)),12),(2,set(range(4,15)),13)):
 values=set()
 def search(q,V):
  if q==10+d:
   values.add(len(V)-1)
   return
  for r in H[q]-V:search(r,V|{r})
 search(10,{10})
 assert values==expected
 lo=next(t for t in range(1,129) if not any(power(t+x) for x in values))
 assert lo==least
 print('Hex collar terminal separation',d,'cap route lengths',sorted(values),'smallest permitted interior path',lo)
