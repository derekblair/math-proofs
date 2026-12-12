from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json, hashlib, sys
import pg33_fixture as G

def literal(p):
 if p in G.Z:return G.Z[p]
 if p in G.single:return 8+G.single[p]
 if p in G.twins:
  s,j=G.twins[p];return 24+2*G.d.index(s)+j
 return 36+(15^G.labels[p]).bit_length()-1
assert sorted(map(literal,range(40)))==list(range(40))
bit=lambda B:sum(1<<v for v in B)
idx=sorted(G.B)
lines=[bit(map(literal,L)) for L in idx]
ext=[v for v,L in zip(lines,idx) if not (G.labels[L[0]]&G.labels[L[1]]&G.labels[L[2]]&G.labels[L[3]])]
dims=[3,5,6,9,10,12]; U=(1<<40)-1
shared={s:bit([24+2*i,25+2*i]+[36+p for p in range(4) if not s>>p&1]) for i,s in enumerate(dims)}
assert len(ext)==84 and set(shared.values())<=set(lines)
assert Counter((i,j) for L in lines for i,j in combinations([k for k in range(40) if L>>k&1],2))==Counter(combinations(range(40),2))
def cover(universe, rows):
 index={i:[j for j,W in enumerate(rows) if W>>i&1] for i in range(universe.bit_length()) if universe>>i&1}
 def visit(left,prefix):
  if not left:
   yield tuple(prefix);return
  col=min(([j for j in C if rows[j]&left==rows[j]] for i,C in index.items() if left>>i&1),key=len)
  for j in col:yield from visit(left^rows[j],prefix+[j])
 return visit(universe,[])
geometry={}
for p,L in shared.items():
 ran=[B for B in lines if not L&B]
 assert len(ran)==81
 geometry[p]=(ran,[tuple(ran[j] for j in J) for J in cover(U^L,ran)])
domains=[]
a=lambda W:sum((B&255).bit_count()==2 for B in W)
baseline=[(0,12),(1,32),(2,24),(4,4)]
for p in (3,5,9):
 L,K=shared[p],shared[15^p]
 R=[B for B in ext if not B&(L|K)]
 S=[frozenset([L,K]+[R[j] for j in J]) for J in cover(U^L^K,R)]
 survives=[]
 for s in S:
  result=[]
  for q in (p,15^p):
   ran,C=geometry[q];rr=[B for B in ran if B not in s]; assert len(rr)==72
   bs={B:1<<i for i,B in enumerate(rr)}
   bymask={sum(bs[B] for B in row):row for row in C if all(B in bs for B in row)}
   candidates=list(bymask)
   J=next(cover((1<<72)-1,candidates),None)
   if J is None:break
   result.append([bymask[candidates[j]] for j in J])
  if len(result)==2:survives.append((s,result))
 assert len(S)==len(survives)==72 and sorted(Counter(map(a,S)).items())==baseline
 print(p,len(S),baseline,len(survives))
 domains.append(survives)
counts=Counter(); witnesses={}
for w in product(*domains):
 ss=[s for s,_ in w]
 if max(len(s&t) for s,t in combinations(ss,2))>1:continue
 t=tuple(map(a,ss));counts[t]+=1
 if t not in witnesses:witnesses[t]=w
assert len(counts)==60 and counts[0,0,0]==656
print('surviving ordered profiles',len(counts),'total compatible triples',sum(counts.values()),'0,0,0 triples',counts[0,0,0])
def check_partition(parts,target):
 remain=target
 for b in parts:
  assert b&remain==b
  remain^=b
 assert remain==0
for t,w in witnesses.items():
 for p,(s,r) in zip((3,5,9),w):
  L,K=shared[p],shared[15^p];check_partition(s,U)
  assert len(s)==10 and s-{L,K}<=set(ext)
  for l,rs in zip((L,K),r):
   exact_tangents=set(B for B in lines if not l&B)
   assert len(exact_tangents)==81 and len(rs)==8
   for row in rs:
    assert len(row)==9;check_partition(row,U^l)
   assert Counter(B for row in rs for B in row)==Counter(exact_tangents-(s-{l}))
if len(sys.argv)>1:
 payload=[[list(a),[[sorted(s),r] for s,r in w]] for a,w in sorted(witnesses.items())]
 Path(sys.argv[1]).write_text(json.dumps(payload,separators=(',',':'))+'\n')
print('verified every emitted witness against coordinate PG(3,3) blocks')
