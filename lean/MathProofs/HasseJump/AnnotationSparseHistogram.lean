import MathProofs.HasseJump.AnnotationSparseCount

/-! # All sizes from one prefix query

Discard the report after testing it. The distinguished key none collects
failures, including every candidate for a prefix longer than the word.
-/

namespace HasseJump.Clique.Verifier.Sparse
open Finset

variable {V K : Type} [DecidableEq K] [Fintype K]

def bucket (p : List Bool) (n : ℕ) (x : Row K) : Option ℕ :=
  if p.length ≤ n ∧ pass x.1 = true then some x.2 else none

def histogram (ks : List K) (t : Term V K) (p : List Bool) : Finset (Option ℕ × ℕ) :=
  let b := table ks t
  (b.map (bucket p b.width)).query p

def column (h : Finset (Option ℕ × ℕ)) (j : ℕ) : ℕ :=
  ∑ x ∈ h, x.2 * (if x.1 = some j then 1 else 0)

theorem column_eq (ks : List K) (t : Term V K) (p : List Bool) (j : ℕ) :
    column (histogram ks t p) j = count ks t p j := by
  let b := table ks t
  change (b.map (bucket p b.width)).eval p (fun x => if x = some j then 1 else 0) =
    b.eval p (fun x => if p.length ≤ b.width ∧ pass x.1 = true ∧ x.2 = j then 1 else 0)
  rw [Ledger.eval_map]
  apply congrArg (b.eval p)
  funext x
  by_cases len : p.length ≤ b.width
  · by_cases good : pass x.1 = true <;> simp [bucket,len,good]
  · simp [bucket,len]

theorem histogram_unique (ks : List K) (t : Term V K) (p : List Bool) :
    Set.InjOn Prod.fst (histogram ks t p : Set (Option ℕ × ℕ)) :=
  ((table ks t).map (bucket p (table ks t).width)).unique p

theorem histogram_positive (ks : List K) (t : Term V K) (p : List Bool) :
    ∀ x ∈ histogram ks t p, 0 < x.2 :=
  ((table ks t).map (bucket p (table ks t).width)).positive p

/-- The failure bucket keeps all remaining mass, even for an overlong request. -/
theorem histogram_mass (ks : List K) (t : Term V K) (p : List Bool) :
    (∑ x ∈ histogram ks t p, x.2) = ∑ x ∈ (table ks t).query p, x.2 := by
  have eq := Ledger.eval_map (bucket p (table ks t).width) (table ks t) p (fun _ => 1)
  simpa only [histogram,Ledger.eval,mul_one] using eq

theorem column_overlong (ks : List K) (t : Term V K) (p : List Bool)
    (long : (table ks t).width < p.length) (j : ℕ) : column (histogram ks t p) j = 0 := by
  rw [column_eq]
  simp [count,Ledger.eval,not_le_of_gt long]

theorem histogram_eq [Fintype V] [DecidableEq V] {ks : List K} {t : Term V K}
    {D : V → V → Prop} {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (all : ∀ i, i ∈ ks) (p : List Bool) (j : ℕ) :
    column (histogram ks t p) j = (Counter.family ks t lt p j).card :=
  (column_eq ks t p j).trans (count_eq term reach all p j)

end HasseJump.Clique.Verifier.Sparse
