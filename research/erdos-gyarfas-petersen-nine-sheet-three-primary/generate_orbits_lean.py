"""Generate checked orbit witnesses for every nonzero first voltage."""
from pathlib import Path
from itertools import product
from collections import deque
import json
HERE=Path(__file__).resolve().parent
R=json.loads((HERE/'compressed.json').read_text())
E=sorted({tuple(sorted((i,(i+1)%5)))for i in range(5)}|{tuple(sorted((i+5,(i+2)%5+5)))for i in range(5)}|{(i,i+5)for i in range(5)})
T={(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9)}
adj=[set()for _ in range(10)];ta=[set()for _ in range(10)]
for a,b in E:adj[a].add(b);adj[b].add(a)
for a,b in T:ta[a].add(b);ta[b].add(a)
def autos(P=(),left=frozenset(range(10))):
 if not left:yield P;return
 for k in sorted(left):
  if all((j in adj[len(P)])==(P[j]in adj[k])for j in range(len(P))):
   yield from autos(P+(k,),left-{k})
A=list(autos());assert len(A)==120
paths={0:[0]};todo=deque([0])
while todo:
 a=todo.popleft()
 for b in sorted(ta[a]):
  if b not in paths:paths[b]=paths[a]+[b];todo.append(b)
chords=[e for e in E if e not in T]
def tr(v,p):
 G={}
 for (a,b),x in zip(chords,v):G[p[a],p[b]]=x;G[p[b],p[a]]=-x
 h=[sum(G.get((a,b),0)for a,b in zip(paths[j],paths[j][1:]))for j in range(10)]
 return tuple((G.get((a,b),0)+h[a]-h[b])%3 for a,b in chords)
chosen={};used={}
for i,x in enumerate(R):
 for a in A:
  v=tr(x['first'],a)
  for flip in (False,True):
   k=sum(((-x)%3 if flip else x)*3**j for j,x in enumerate(v))
   if k not in chosen:
    j=used.setdefault(a,len(used));chosen[k]=(k,i,j,flip)
assert set(chosen)==set(range(1,729))
print(len(used),'automorphisms suffice')
out=['''import Mathproofs.Combinatorics.PetersenCyclicNine

/-! Exact orbit certificates for normalized first-stage cyclic three-voltages. -/
namespace Mathproofs.PetersenCyclicNineOrbits
set_option maxHeartbeats 0
set_option maxRecDepth 16384

abbrev Move := Nat × Nat × Nat × Bool
''']
for n,data in [('base',E),('chords',chords),('treePaths',[paths[i]for i in range(10)]),
               ('reps',[d['first']for d in R]),('autos',[list(keys)for keys in used])]:
 typ='List (Nat × Nat)' if n in ('base','chords') else 'List (List Nat)'
 out.append(f'def {n} : {typ} := {data}\n')
out.append('''
def undirected (a b : Nat) : Bool :=
  base.any (fun (u,v) => (u == a && v == b) || (u == b && v == a))

def legalAuto (p : List Nat) : Bool :=
  p.length == 10 && p.eraseDups.length == 10 &&
    p.all (fun u => decide (u < 10)) &&
    base.all (fun (a,b) => undirected p[a]! p[b]!)

def arrowVoltage (v : List Nat) (a b : Nat) : Int :=
  match (chords.zip v).find? (fun ((u,w),_) =>
      (u == a && w == b) || (u == b && w == a)) with
  | none => 0
  | some ((u,_),c) => if u == a then Int.ofNat c else -(Int.ofNat c)

def pre (p : List Nat) (u : Nat) : Nat :=
  ((List.range 10).find? (fun i => p[i]! == u)).getD 0

def transported (v p : List Nat) (negate : Bool) : List Nat :=
  let g (a b : Nat) := arrowVoltage v (pre p a) (pre p b)
  let h (a : Nat) :=
    let w := treePaths[a]!
    ((w.zip w.tail).map (fun (i,j) => g i j)).sum
  let s : Int := if negate then -1 else 1
  chords.map (fun (a,b) => (s * (g a b + h a - h b) % 3).toNat)

def digits (n : Nat) : List Nat :=
  (List.range 6).map (fun i => n / 3^i % 3)

def check (r : Move) : Bool :=
  let (n,i,j,sign) := r
  decide (i < reps.length) && decide (j < autos.length) &&
    transported reps[i]! autos[j]! sign == digits n

theorem legalAutos : autos.all legalAuto = true := by decide
''')
N=56
for j,start in enumerate(range(1,729,N)):
 rows=[chosen[k]for k in range(start,min(start+N,729))]
 data=str(rows).replace('True','true').replace('False','false')
 out.append(f'def moves{j} : List Move := {data}\n')
 out.append(f'theorem verified{j} : moves{j}.all check = true := by decide\n')
out.append(f"def allMoves : List Move := {' ++ '.join(f'moves{j}'for j in range((728+N-1)//N))}\n")
out.append('''theorem completeOrbitIndices : allMoves.map Prod.fst = List.range' 1 728 := by decide

#print axioms legalAutos
#print axioms verified0
#print axioms verified12
#print axioms completeOrbitIndices

end Mathproofs.PetersenCyclicNineOrbits
''')
(HERE/'PetersenCyclicNineOrbits.lean').write_text('\n'.join(out))
