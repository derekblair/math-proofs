"""Render the compact 87-circuit blocking certificates as a Lean module."""
import json
from pathlib import Path
BASE=Path(__file__).resolve().parent
R=json.loads((BASE/'compressed.json').read_text())
E=sorted({tuple(sorted((i,(i+1)%5)))for i in range(5)}|{tuple(sorted((i+5,(i+2)%5+5)))for i in range(5)}|{(i,i+5)for i in range(5)})
T={(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(4,9)}
chords=[e for e in E if e not in T]
def tower(v):
  lab=dict(zip(chords,v))
  p=list(range(30));j=0;out=[]
  def find(i):
    while p[i]!=i:i=p[i]
    return i
  for a,b in E:
    for s in range(3):
      u,w=3*a+s,3*b+(s+lab.get((a,b),0))%3
      x,y=find(u),find(w)
      if x==y:k=j;j+=1
      else:p[y]=x;k=-1
      out.append((u,w,k))
  assert j==16
  return out
def orient(edges, W, f):
  D={(a,b):(i,1)for a,b,i in edges} | {(b,a):(i,-1)for a,b,i in edges}
  V=[0]*16
  for a,b in zip(W,W[1:]+W[:1]):
    i,z=D[a,b]
    if i>=0:V[i]=(V[i]+z)%3
  if V==f:return W
  assert [(-v)%3 for v in V]==f
  return W[::-1]
def vec(X):
  return '!['+', '.join(vec(x) if isinstance(x,list) else str(x) for x in X)+']'
P=['''import Mathlib

/-! Compact blocking certificates for successive cyclic three-covers.
The finite check verifies the supplied circuits and their mod-three incidence,
as well as the projective blocking identities. Graph-cover classification
and the spanning-tree normalization are explained in the companion proof. -/
namespace Mathproofs.PetersenCyclicNine

open scoped BigOperators
abbrev Edge := Nat × Nat × Int
abbrev F := ZMod 3

def edgeTag (E : List Edge) (a b : Nat) : Option (Int × Int) :=
  (E.find? (fun (u,v,_) => (u == a && v == b) || (u == b && v == a))).map
    (fun (u,_,k) => (k, if u == a then 1 else -1))

def steps (w : List Nat) : List (Nat × Nat) :=
  w.zip (w.drop 1 ++ [w[0]!])

def valid (E : List Edge) (w : List Nat) : Bool :=
  (w.length == 8 || w.length == 16) && w.eraseDups.length == w.length &&
    (steps w).all (fun (a,b) => (edgeTag E a b).isSome)

def incidence (E : List Edge) (w : List Nat) (i : Fin 16) : F :=
  Int.cast <| (((steps w).filterMap (fun (a,b) => edgeTag E a b)).map
    (fun (k,s) => if k == (Int.ofNat i.val) then s else 0)).sum

def dot {d : Nat} (a b : Fin d → F) : F := ∑ i, a i * b i

def lin {r d : Nat} (B : Fin r → Fin d → F) (c : Fin r → F) : Fin d → F :=
  fun j => ∑ i, c i * B i j

theorem dot_lin {r d : Nat} (B : Fin r → Fin d → F) (c : Fin r → F)
    (w : Fin d → F) : dot (lin B c) w = dot c (fun i => dot (B i) w) := by
  unfold dot lin
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem certificate {r d k : Nat} (B : Fin r → Fin d → F)
    (C : Fin k → Fin r → F) (A : Fin k → Fin d → F)
    (rel : ∀ j i, A j i = lin B (C j) i)
    (blocks : ∀ u : Fin r → F, ∃ j : Fin k, dot (C j) u = 0)
    (v : Fin d → F) : ∃ j : Fin k, dot (A j) v = 0 := by
  obtain ⟨j, hj⟩ := blocks (fun i => dot (B i) v)
  have h : A j = lin B (C j) := funext (rel j)
  exact ⟨j, by rw [h, dot_lin]; exact hj⟩

set_option maxHeartbeats 0
set_option maxRecDepth 16384
''']
for i,d in enumerate(R):
  edges=tower(d['first']);B=d['basis'];C=d['coeffs'];A=d['forms'];W=[orient(edges,w,f)for w,f in zip(d['cycles'],A)]
  r=len(B);k=len(C)
  P.append(f'''
def edges{i} : List Edge := {edges}
def circuits{i} : Fin {k} → List Nat := {vec(W).replace("![","[",1) if False else '!['+', '.join(str(w) for w in W)+']'}
def basis{i} : Fin {r} → Fin 16 → F := {vec(B)}
def coeffs{i} : Fin {k} → Fin {r} → F := {vec(C)}

theorem valid{i} : ∀ j, valid edges{i} (circuits{i} j) = true := by decide
theorem rel{i} : ∀ j u, incidence edges{i} (circuits{i} j) u = lin basis{i} (coeffs{i} j) u := by decide
theorem block{i} : ∀ u : Fin {r} → F, ∃ j : Fin {k}, dot (coeffs{i} j) u = 0 := by decide
theorem cover{i} (v : Fin 16 → F) : ∃ j, dot (incidence edges{i} (circuits{i} j)) v = 0 :=
  certificate basis{i} coeffs{i} (fun j => incidence edges{i} (circuits{i} j)) rel{i} block{i} v
''')
P.append('''#print axioms dot_lin
#print axioms certificate
#print axioms cover0
#print axioms cover12

end Mathproofs.PetersenCyclicNine
''')
(BASE/'PetersenCyclicNine.lean').write_text('\n'.join(P))
