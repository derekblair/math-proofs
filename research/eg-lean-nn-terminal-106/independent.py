"""Independent direct enumeration of the one seed's final patch domain.
No imports from the original Python verifier. Compares only model keys, never
inspecting acceptance, witness target, witness correctness, or Lean outputs.
"""
import sys,json,hashlib
from collections import Counter
from itertools import permutations,combinations,product
data=[json.loads(line) for line in open(sys.argv[1])]
g=data[0]
A=g['prior_adj']; F=list(map(set,g['face_sets'][:-1])); M=set(g['prior_marks'])
n=len(A)
assert len(F)==5
corner,=(F[0]&F[2])-F[1]
assert all(corner not in F[i] for i in (3,4))
edges={(u,v) for u in range(n) for v in A[u] if u<v}
owners={e:tuple(i for i,S in enumerate(F) if set(e)<=S) for e in edges}
assert max(map(len,owners.values()))<=2
fkeys=lambda row:json.dumps([row['adj'],row['marks'],row['face_sets'][-1],row['attachment_edges'],
  row['face_size'],row['face_marks'],row['gap_lengths'],row['directed_seams']],separators=(',',':'))
generated=Counter()
def accepts_pair_arithmetic(size,marks,edge):
 f,=owners[edge]; d=size+len(F[f])-2; m=marks+len(F[f]&M)-len(M&set(edge))
 return all(not d+m<=p<=d+2*m for p in (8,16,32))
def partitions(total,parts):
 if parts==0:
  if total==0:yield ()
 else:
  for cuts in combinations(range(1,total),parts-1):
   bounds=(0,*cuts,total)
   if total>=parts:yield tuple(y-x for x,y in zip(bounds,bounds[1:]))
def eset(x,y):return (min(x,y),max(x,y))
optional=[[None]+sorted(e for e,o in owners.items() if o==(f,)) for f in (1,3,4)]
eligible=[e for e,o in owners.items() if corner in e and o in ((0,),(2,))]
for pair in permutations(sorted(eligible),2):
 if [owners[e] for e in pair]!=[(0,),(2,)]:continue
 for optional_tuple in product(*optional):
  E=(*pair,*(e for e in optional_tuple if e is not None))
  if len(set(E))!=len(E):continue
  endpoints={v for e in E for v in e}
  for (p,q) in ((5,1),(8,1),(8,2),(9,0),(9,1)):
   if len(endpoints)>p or not all(accepts_pair_arithmetic(p,q,e) for e in E):continue
   for rest in permutations(E[1:]):
    # Fix the first directed seam to ascend; otherwise reversal duplicates it.
    for signs in product((False,True),repeat=len(rest)):
     W=(E[0],*(e[::-1] if flip else e for e,flip in zip(rest,signs)))
     gaps=tuple((a[1],b[0]) for a,b in zip(W,W[1:]+W[:1]))
     mult=Counter(v for e in W for v in e)
     if any(gaps.count((v,v))==0 for v,m in mult.items() if m>1):continue
     arcs=[(x,y) for x,y in gaps if x!=y]
     for sizes in partitions(p-len(E),len(arcs)):
      fresh=n; paths=[]
      for (x,y),length in zip(arcs,sizes):
       paths.append((x,*range(fresh,fresh+length-1),y));fresh+=length-1
      extra=[eset(x,y) for seq in paths for x,y in zip(seq,seq[1:])]
      if len(extra)!=len(set(extra)) or set(extra)&edges:continue
      ids=endpoints|set(range(n,fresh))
      if len(ids)!=p:continue
      graph=[[] for _ in range(fresh)]
      for x,y in edges|set(extra):graph[x].append(y);graph[y].append(x)
      graph=[sorted(row) for row in graph]
      if max(map(len,graph))>3:continue
      k=q-len(M&endpoints)
      if not 0<=k<=fresh-n:continue
      for block in combinations(range(n,fresh),k):
       record=dict(adj=graph,marks=sorted(M|set(block)),face_sets=[sorted(ids)],attachment_edges=E,
         face_size=p,face_marks=q,gap_lengths=sizes,directed_seams=W)
       generated[fkeys(record)]+=1
actual=Counter(fkeys(row) for row in data)
assert len(actual)==sum(actual.values())==106
assert actual==generated,(sum(actual.values()),sum(generated.values()),list((actual-generated).values()),list((generated-actual).values()))
print('Independent model-key coverage: 106 distinct marked terminal candidates, all keys and multiplicities match literal ledger.')
print('Seed SHA256',hashlib.sha256(json.dumps([A,sorted(M),[sorted(x) for x in F]],separators=(',',':')).encode()).hexdigest())

