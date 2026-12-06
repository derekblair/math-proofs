module

public import K4D9U3.Box
public import K4D9R.Pat
public import K4D9Q.Defs

/-!
K4D9R.Job — interfaces for the (3,4) survivor jobs (native, Neon review pending). `JobsDone q cq E`: for every U-pattern
rep `F = REPS3[r]` no `HypJ` on the labelled Q = (q, cq) with `need = 40 + r − E`. `ClassDone q adj`: some edge list
`cq` realises `adj` on `{0..q-1}` and has `JobsDone` at `E = ec adj q`. `jobs_of`: `JobsDone` from `check43 = false` on
every box vector (each closed by a K4D9U3 CertX certificate). `adjS`: disjoint union of two row graphs.
-/

@[expose] public section
namespace K4D9R
open K4D9C3 K4D9U3 K4D9Q

universe u

def JobsDone (q : Nat) (cq : List (Nat × Nat)) (E : Nat) : Prop :=
  ∀ r < 4, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (uu e : Nat → V), ¬ HypJ G C uu e q cq (REPS3.getD r []) (40 + r - E)

def ClassDone (q : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ cq : List (Nat × Nat), (∀ a < q, ∀ b < q, adjQ cq a b = adj a b) ∧ (∀ p ∈ cq, p.1 < q ∧ p.2 < q) ∧
    JobsDone.{u} q cq (ec adj q)

def adjS (n1 : Nat) (g1 g2 : List Nat) (a b : Nat) : Bool :=
  if a < n1 ∧ b < n1 then adjR g1 a b else if n1 ≤ a ∧ n1 ≤ b then adjR g2 (a - n1) (b - n1) else false

def bx (r E : Nat) : List (List Nat) :=
  boxVecs (capU (REPS3.getD r []) 0) (capU (REPS3.getD r []) 1) (capU (REPS3.getD r []) 2) (40 + r - E)

theorem jobs_of {q : Nat} {cq : List (Nat × Nat)} {E : Nat}
    (h : ∀ r < 4, ∀ m ∈ bx r E, check43 q cq (REPS3.getD r []) m = false) : JobsDone.{u} q cq E := by
  intro r hr V _ _ G C _ _ uu e H
  have hc : classOK (REPS3.getD r []) (40 + r - E) (bx r E) = true := by
    unfold classOK bx
    exact List.all_eq_true.2 fun m hm => List.contains_iff_mem.2 hm
  have hb : ((bx r E).all fun m => (bx r E).contains m) = true :=
    List.all_eq_true.2 fun m hm => List.contains_iff_mem.2 hm
  exact job_bad H (uu 0) hc hb (h r hr)

/-- the four graphs on 3 vertices as row lists: empty, K2 + K1, P3, K3 -/
def L3all : List (List Nat) := [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 1, 3]]

end K4D9R
end
