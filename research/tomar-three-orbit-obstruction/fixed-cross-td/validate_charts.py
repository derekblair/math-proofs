import json,sys
from itertools import combinations, permutations, product
from collections import Counter,defaultdict
from pathlib import Path

def mask(y):return sum(1<<x for x in y)
def pts(y):return tuple(x for x in range(9)if y>>x&1)

def entries(td,fn):
 T=list(map(lambda s:tuple(map(int,s.split())),Path(td).read_text().splitlines()))
 assert len(T)==81 and all({t[f]for t in T[9*i:9*i+9]}==set(range(9))for f in range(3)for i in range(9))
 for a,b in combinations(range(3),2):assert {(t[a],t[b])for t in T}==set(product(range(9),repeat=2))
 dit={}
 for ln in Path(fn).read_text().splitlines():
  if not ln.startswith('CHART'):continue
  m,txt=ln[6:].split(maxsplit=1);m=int(m)
  K,R,alignment=map(json.loads,txt.split())
  groups=[[tuple(K[12*f+3*g:12*f+3*g+3])for g in range(4)]for f in range(3)]
  for G in groups:
   assert list(sorted(G))==G
   assert all(mask({x for t in q for x in pts(t)})==511 and len(q)==3 for q in G)
   assert Counter(p for A in G for t in A for p in combinations(pts(t),2))==Counter(combinations(range(9),2))
  o=next(i for i in range(4)if m>>(9+i)&1)
  assert (m>>9).bit_count()==1 and (m&511).bit_count()==3
  used=[set()for f in range(3)]
  l=[]
  assert len(R)==9 and len(set(tuple(x[0])for x in R))==9
  assert Counter(b for t,_ in R for b in t)==Counter(i for i in range(81)if not (m>>(i//9)&1))
  for t,miss in R:
   assert len(t)==6 and {i//9 for i in t}=={i for i in range(9)if not(m>>i&1)}
   L=[]
   for f in range(3):
    got=set(T[b][f]for b in t);assert len(got)==6 and miss[f]==511^mask(got)
    assert miss[f] not in used[f];used[f].add(miss[f])
    g=next(g for g in range(4)if miss[f] in groups[f][g]);L.append(g)
   l.append(L)
  omittedI=[next(g for g in range(4)if not (set(groups[f][g])&used[f]))for f in range(3)]
  assert omittedI[0]==o
  perms=list(permutations(range(4)))
  want={tuple(zip(range(4),A,B))for A,B in product(perms,repeat=2)
        if A[omittedI[1]]==o and B[omittedI[2]]==o and all(len({a,A[b],B[c]})==3 for a,b,c in l)}
  have=set(tuple(map(tuple,h))for h in alignment)
  assert have==want and len(have)>0
  # Actual public geometry's Gamma uses the 3 cross class triangle factors plus the omitted internal one.
  graph=[set()for _ in range(27)]
  def add(s):
   for i,j in combinations(s,2):graph[i].add(j);graph[j].add(i)
  for i,t in enumerate(T):
   if m>>(i//9)&1:add(tuple(x+9*f for f,x in enumerate(t)))
  for f in range(3):
   for t in groups[f][omittedI[f]]:add(tuple(x+9*f for x in pts(t)))
  rest=set(range(27));sizes=[]
  assert all(len(a)==8 for a in graph)
  while rest:
   a=min(rest);seen={a};Q=[a]
   for b in Q:
    for c in graph[b]-seen:seen.add(c);Q.append(c)
   rest-=seen;sizes.append(len(seen))
  # Unordered eight-dimensional class signature: cross triples use IDs <81; internal triples encoded separately.
  RC={frozenset((*t,*(81+f*512+x for f,x in enumerate(miss))))for t,miss in R}
  assert len(RC)==9 and all(len(x)==9 for x in RC)
  key=tuple(K),m,frozenset(RC)
  assert key not in dit
  dit[key]=(have,sorted(sizes))
 return dit

if __name__=='__main__':
 D=entries(sys.argv[1],sys.argv[2]);R=list(D)
 print('charts',len(D),'underlying STS profiles',len(set(k for k,_,_ in D)))
 print('omitted masks',sorted(Counter(m for _,m,_ in D).items()))
 print('type counts',Counter(tuple(t)for _,t in D.values()))
 counts=Counter();edges={};projections=defaultdict(set)
 for i,j in combinations(range(len(R)),2):
  k,a,U=R[i];l,b,V=R[j]
  if k!=l or (a&b).bit_count()!=1 or not (D[R[i]][0]&D[R[j]][0]):continue
  counts['projective pairs']+=1
  if all(len(x&y)<=1 for x,y in product(U,V)):
   edges[i,j]=a&b
   counts['compatible pairs']+=1
   if D[R[i]][1]!=[9,9,9] and D[R[j]][1]!=[9,9,9]:counts['both non-split']+=1
   projections[a,b].add(a&b)
 dt=[]
 for i,j,k in combinations(range(len(R)),3):
  a,b,c=[R[x][1]for x in (i,j,k)]
  if edges.get((i,j),0) and edges.get((i,j))==edges.get((i,k))==edges.get((j,k)) and (D[R[i]][0]&D[R[j]][0]&D[R[k]][0]):
    dt.append((i,j,k))
 print('counts',dict(counts),'compatible triples',len(dt))
 print('edge masks',sorted(set((R[i][1],R[j][1])for i,j in edges)))
 print('projection edges',sorted(set(tuple(sorted((a,b)))for a,b in projections)))
