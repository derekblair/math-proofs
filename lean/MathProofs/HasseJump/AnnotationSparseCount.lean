import MathProofs.HasseJump.AnnotationSparseTable
import MathProofs.HasseJump.AnnotationMass

/-! # Counting distinct selections with the finite implementation -/

namespace HasseJump.Clique.Verifier.Sparse
open Finset

variable {V K : Type} [DecidableEq K] [Fintype K]

def count (ks : List K) (t : Term V K) (p : List Bool) (j : ℕ) : ℕ :=
  let a := table ks t
  a.eval p fun x => if p.length ≤ a.width ∧ pass x.1 = true ∧ x.2 = j then 1 else 0

variable {ks : List K} {t : Term V K}

theorem count_spec (all : ∀ i, i ∈ ks) (t : Term V K) (p : List Bool) (j : ℕ) :
    count ks t p j = Counter.count ks t p j := by
  classical
  have h := table_matches all t
  let f := fun x : Counter.Row K =>
    if p.length ≤ (Counter.table ks t).width ∧ Script.Pass x.1 ∧ x.2 = j then 1 else (0 : ℕ)
  refine Eq.trans ?_ (h.eval p f)
  unfold count
  apply congrArg ((table ks t).eval p)
  funext x
  by_cases yes : p.length ≤ (table ks t).width ∧ pass x.1 = true ∧ x.2 = j
  · rw [if_pos yes]
    have good := yes
    rw [h.width,pass_iff] at good
    exact (if_pos good).symm
  · rw [if_neg yes]
    have bad := yes
    rw [h.width,pass_iff] at bad
    exact (if_neg bad).symm

theorem mass (all : ∀ i, i ∈ ks) (t : Term V K) (p : List Bool) :
    (∑ x ∈ (table ks t).query p, x.2) ≤ 2 ^ (table ks t).width := by
  have h := table_matches all t
  have eq := h.eval p (fun _ => 1)
  simp only [Ledger.eval,mul_one] at eq
  rw [eq,h.width]
  exact (Counter.table_correct all t).mass p

theorem multiplicity (all : ∀ i, i ∈ ks) {p : List Bool} {x : Row K × ℕ}
    (hx : x ∈ (table ks t).query p) : x.2 ≤ 2 ^ (table ks t).width :=
  (single_le_sum (f := fun y : Row K × ℕ => y.2) (fun _ _ => Nat.zero_le _) hx).trans (mass all t p)

variable [Fintype V] [DecidableEq V] {D : V → V → Prop} {lt : V → V → Prop}
  [DecidableRel lt] [IsStrictOrder V lt]

theorem count_eq (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (p : List Bool) (j : ℕ) :
    count ks t p j = (Counter.family ks t lt p j).card :=
  (count_spec all t p j).trans (Counter.count_eq term reach all p j)

end HasseJump.Clique.Verifier.Sparse
