"""Emit kernel-checked pair and mixed-triple obstructions from the independently verified chart projection."""
import json
from itertools import combinations,product
from pathlib import Path
from validate_charts import entries

td='seed022.TD'; filename='TD3-SEED022-CERT.log'
Data=entries(td,filename); R=list(Data); assert len(R)==73 and len({k for k,_,_ in R})==1
assert all(T==[27]for U,T in Data.values())
key=R[0][0]
# Preserve that this is the only profile: all 36 internal blocks receive fixed unique identifiers.
idx={81+512*f+r:81+12*f+j for f in range(3)for j,r in enumerate(key[12*f:12*f+12])}
def bit(m):return [i for i in range(117)if m>>i&1]
def blockmask(x):return sum(1<<(i if i<81 else idx[i])for i in x)
def sortedSol(C):return sorted(blockmask(c)for c in C)
charts=[(m,sortedSol(t))for _,m,t in R]
edge=[]; cert=[]; tests=0
bad=lambda a,b:(a&b).bit_count()>1
for i,(m,A) in enumerate(charts):
 row=[]
 for j,(n,B) in enumerate(charts):
  if j<=i or (m&n).bit_count()!=1:
   row.append((0,0));continue
  tests+=1
  w=next(((u,v)for u,v in product(range(9),repeat=2)if bad(A[u],B[v])),None)
  if w is None:edge.append((i,j));row.append((0,0))
  else:row.append(w)
 cert.append(row)
assert len(edge)==2 and tests==806
assert {tuple(sorted([charts[i][0],charts[j][0]]))for i,j in edge}=={(4208,4236)}

T=[tuple(map(int,s.split()))for s in Path(td).read_text().splitlines()]
def triples(d,ua,ub,uc,m):
 if d==9:yield m;return
 for v in range(9*d,9*d+9):
  x,y,z=T[v]
  if ua>>x&1 or ub>>y&1 or uc>>z&1:continue
  yield from triples(d+1,ua|1<<x,ub|1<<y,uc|1<<z,m|1<<v)
V=list(triples(0,0,0,0,0));assert len(V)==33
def narrow(F,prev):
 if not F:
  yield prev;return
 ix=next((i for i in range(81)if F>>i&1))
 for p in V:
  if p>>ix&1 and F&p==p:yield from narrow(F^p,prev+[p])
thirds=list(narrow((1<<81)-1,[]));assert len(thirds)==5
assert all(any(bad(u,v)for u,v in product(charts[i][1]+charts[j][1],s))for i,j in edge for s in thirds)
print('''import Init.Data.Nat.Bitwise
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace TripledSeed
def bitsAtLeastTwo (n : Nat) : Bool := n != 0 && (n &&& (n-1)) != 0
def conflict (x y : Nat) : Bool := bitsAtLeastTwo (x &&& y)
def compatible (xs ys : List Nat) : Bool := xs.all fun x => ys.all (fun y => !conflict x y)
''')
print('def charts : Array (Nat × (List Nat)) := #'+str(charts))
print('def permitted : List (Nat × Nat) := '+str(edge))
print('def splitCandidates : List (List Nat) := '+str(sorted(thirds)))
print('''
def verifyRow (i : Nat) (xs : List (Nat × Nat)) : Bool :=
  xs.length == charts.size && xs.zipIdx.all fun (ij,j) =>
    let a := charts[i]!
    let b := charts[j]!
    if j <= i || (a.1 &&& b.1) == 0 || bitsAtLeastTwo (a.1 &&& b.1) ||
       permitted.contains (i,j) then true
       else conflict a.2[ij.1]! b.2[ij.2]!

def closeOffSplit : Bool := permitted.all fun (i,j) =>
  splitCandidates.all fun s => !(compatible charts[i]!.2 s && compatible charts[j]!.2 s)

def sameMasks : Bool := permitted.all fun (i,j) =>
  let a := charts[i]!.1
  let b := charts[j]!.1
  (a == 4208 && b == 4236) || (a == 4236 && b == 4208)
''')
for i,row in enumerate(cert):
 print(f'theorem block_{i:02} : verifyRow {i} {row} = true := by decide')
print('''theorem size : charts.size = 73 := by decide
theorem edges_project_to_one_pair : sameMasks = true := by decide
theorem no_two_connected_plus_split_at_table : closeOffSplit = true := by decide
#print axioms block_00
#print axioms block_72
#print axioms edges_project_to_one_pair
#print axioms no_two_connected_plus_split_at_table
end TripledSeed''')
