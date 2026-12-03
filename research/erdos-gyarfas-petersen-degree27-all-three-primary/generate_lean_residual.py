"""Generate the finite doubled-square checks for the eighteen residual graphs."""
import json,gzip
from pathlib import Path
H=Path(__file__).resolve().parent
R=json.loads(gzip.decompress((H/'charts.json.gz').read_bytes()))
# Normalized first-cover representative 1.
v=(0,0,0,0,1,2)
E=sorted({tuple(sorted((i,(i+1)%5)))for i in range(5)}|{tuple(sorted((i+5,(i+2)%5+5)))for i in range(5)}|{(i,i+5)for i in range(5)})
T={(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9)}
chords=[e for e in E if e not in T]
L=dict(zip(chords,v))
G=[(3*a+s,3*b+(s+L.get((a,b),0))%3)for a,b in E for s in range(3)]
def build(w):
 p=list(range(30));j=0;X=[]
 def root(i):
  while p[i]!=i:i=p[i]
  return i
 for a,b in G:
  x,y=root(a),root(b)
  if x!=y:p[x]=y;d=0
  else:d=w[j];j+=1
  X.extend((3*a+t,3*b+(t+d)%3)for t in range(3))
 assert j==16 and len(X)==135
 return X

def route(W,a,b,d):
 i=W.index(a);P=[a]
 while W[i]!=b:i=(i+d)%len(W);P.append(W[i])
 return P
def cat(*W):
 P=list(W[0])
 for w in W[1:]:
  assert P[-1]==w[0]
  P.extend(w[1:])
 assert P[0]==P[-1]
 return P[:-1]
def six(F):
 m,A,B,P,Q=F
 x0,x1=[route(A,P[0],Q[0],d)for d in (1,-1)]
 y0,y1=[route(B,P[-1],Q[-1],d)for d in (1,-1)]
 W=[cat(x1,x0[::-1]),cat(y0,y1[::-1])]
 W.extend(cat(x,Q,y[::-1],P[::-1])for x,y in ((x0,y0),(x1,y0),(x0,y1),(x1,y1)))
 assert list(map(len,W))==[2*m,2*m,4*m,4*m,4*m,4*m]
 return W
P=['''import Mathproofs.Combinatorics.PetersenCyclicNine
import Mathproofs.Combinatorics.AdditiveCircuitLift

/-! Exact cycle-and-incidence certificates for the 18 remaining second-stage
graphs in the degree-27 reduction. The affine elimination yielding these
graphs is in the companion replay. -/
namespace Mathproofs.PetersenDegree27Residual
open scoped BigOperators
open Mathproofs.PetersenCyclicNine
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def circuitTags (E : List Edge) (w : List Nat) : List (Int × Int) :=
  (steps w).filterMap (fun (a,b) => edgeTag E a b)

def incidenceTags (T : List (Int × Int)) (i : Fin 135) : F :=
  Int.cast <| (T.map (fun (k,s) => if k == (Int.ofNat i.val) then s else 0)).sum

def incidence135 (E : List Edge) (w : List Nat) : Fin 135 → F :=
  incidenceTags (circuitTags E w)

def longValid (E : List Edge) (w : List Nat) : Bool :=
  (w.length == 16 || w.length == 32) && w.eraseDups.length == w.length &&
    (steps w).all (fun (a,b) => (edgeTag E a b).isSome)

theorem dot_add {d : Nat} (a b w : Fin d → F) :
    dot (fun i => a i + b i) w = dot a w + dot b w := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem six_values (x y z : F) :
    x = 0 ∨ y = 0 ∨ z = 0 ∨ z+x = 0 ∨ z+y = 0 ∨ z+x+y = 0 :=
  (show ∀ x y z : F, x = 0 ∨ y = 0 ∨ z = 0 ∨ z+x = 0 ∨ z+y = 0 ∨ z+x+y = 0 from
    by decide) x y z

theorem six_hits (A : Fin 6 → Fin 135 → F)
    (h3 : ∀ i, A 3 i = A 2 i + A 0 i)
    (h4 : ∀ i, A 4 i = A 2 i + A 1 i)
    (h5 : ∀ i, A 5 i = A 2 i + A 0 i + A 1 i)
    (w : Fin 135 → F) : ∃ j : Fin 6, dot (A j) w = 0 := by
  have e3 : A 3 = fun i => A 2 i + A 0 i := funext h3
  have e4 : A 4 = fun i => A 2 i + A 1 i := funext h4
  have e5 : A 5 = fun i => A 2 i + A 0 i + A 1 i := funext h5
  rcases six_values (dot (A 0) w) (dot (A 1) w) (dot (A 2) w) with h | h | h | h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3, by rw [e3, dot_add]; exact h⟩
  · exact ⟨4, by rw [e4, dot_add]; exact h⟩
  · exact ⟨5, by rw [e5, dot_add, dot_add]; exact h⟩
''']
for i,(w,F) in enumerate(R['1']['last']):
 E=build(w); W=six(F)
 D={ (a,b):(k,1)for k,(a,b) in enumerate(E)} | { (b,a):(k,-1)for k,(a,b) in enumerate(E)}
 V=[]
 tags=[]
 for t in W:
  a=[0]*135
  T=[]
  for x,y in zip(t,t[1:]+t[:1]):
   k,s=D[x,y];a[k]=(a[k]+s)%3;T.append((k,s))
  V.append(a)
  tags.append(T)
 for j,x,y in ((3,1,0),(4,0,1),(5,1,1)):
  assert V[j]==[(z+x*a+y*b)%3 for z,a,b in zip(V[2],V[0],V[1])]
 P.append(f'''
def edges{i} : List Edge := {[(a,b,j)for j,(a,b) in enumerate(E)]}
def cycles{i} : Fin 6 → List Nat := ![{", ".join(str(w)for w in W)}]
def tags{i} : Fin 6 → List (Int × Int) := ![{", ".join(str(t)for t in tags)}]
def forms{i} (j : Fin 6) : Fin 135 → F := incidenceTags (tags{i} j)

theorem tags_ok{i} : ∀ j, circuitTags edges{i} (cycles{i} j) = tags{i} j := by decide
theorem forms_eq{i} (j : Fin 6) : forms{i} j = incidence135 edges{i} (cycles{i} j) := by
  unfold forms{i} incidence135
  rw [tags_ok{i} j]

theorem valid{i} : ∀ j, longValid edges{i} (cycles{i} j) = true := by decide
theorem eqA{i} : ∀ j, forms{i} 3 j = forms{i} 2 j + forms{i} 0 j := by decide
theorem eqB{i} : ∀ j, forms{i} 4 j = forms{i} 2 j + forms{i} 1 j := by decide
theorem eqAB{i} : ∀ j, forms{i} 5 j = forms{i} 2 j + forms{i} 0 j + forms{i} 1 j := by decide
theorem cover{i} (w : Fin 135 → F) :
    ∃ j, dot (incidence135 edges{i} (cycles{i} j)) w = 0 := by
  obtain ⟨j,h⟩ := six_hits forms{i} eqA{i} eqB{i} eqAB{i} w
  exact ⟨j, forms_eq{i} j ▸ h⟩
''')
P.append('''#print axioms six_values
#print axioms six_hits
#print axioms cover0
#print axioms cover17

end Mathproofs.PetersenDegree27Residual
''')
(H/'PetersenDegree27Residual.lean').write_text('\n'.join(P))
