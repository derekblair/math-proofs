import MathProofs.HasseJump.ExpressionProbeColumns
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Selecting actual exterior tests by increases in prefix rank

When a column does not raise the dimension, the two nested spaces
are equal. Each retained column can be charged to the distinct dimension
just before its insertion.
-/

namespace HasseJump.Clique.Search.Probe
open Finset
open scoped Classical

variable {n : ℕ} (G : Fin n → Fin n → Prop) [DecidableRel G] (S : Finset (Fin n))

noncomputable def pivots := (univ \ S).filter fun x =>
  dim G S x.val < dim G S (x.val+1)

private theorem growing {i j : ℕ} (le : i ≤ j) : space G S i ≤ space G S j := by
  have sub : before S i ⊆ before S j := by
    intro x hx
    unfold before at hx ⊢
    obtain ⟨out,lt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨out,lt.trans_le le⟩
  unfold space
  exact Submodule.span_mono (Set.image_mono (coe_subset.mpr sub))

private theorem pivot_span (m : ℕ) : space G S m ≤
    Submodule.span (ZMod 2) (column G S '' (↑(pivots G S) : Set (Fin n))) := by
  induction m with
  | zero =>
    unfold space
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ before S 0 at hx
    unfold before at hx
    exact (Nat.not_lt_zero x.val (mem_filter.mp hx).2).elim
  | succ m ih =>
    by_cases inc : dim G S m < dim G S (m+1)
    · unfold space at ih ⊢
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      change x ∈ before S (m+1) at hx
      unfold before at hx
      obtain ⟨out,early⟩ := mem_filter.mp hx
      by_cases old : x.val < m
      · have seen : x ∈ before S m := mem_filter.mpr ⟨out,old⟩
        exact ih (Submodule.subset_span ⟨x,seen,rfl⟩)
      · have at_m : x.val = m := by omega
        have rise : dim G S x.val < dim G S (x.val+1) := by
          rw [at_m]
          exact inc
        have hit : x ∈ pivots G S := mem_filter.mpr ⟨out,rise⟩
        exact Submodule.subset_span ⟨x,hit,rfl⟩
    · have eq : space G S m = space G S (m+1) :=
        Submodule.eq_of_le_of_finrank_le (growing G S (Nat.le_succ m)) (le_of_not_gt inc)
      exact eq.ge.trans ih

private theorem pivot_lt {x : Fin n} (hx : x ∈ pivots G S) {j : ℕ} (lt : x.val < j) :
    dim G S x.val < dim G S j := by
  have step : dim G S x.val < dim G S (x.val+1) := (mem_filter.mp hx).2
  exact step.trans_le (Submodule.finrank_mono (growing G S (Nat.succ_le_of_lt lt)))

theorem pivots_spec (sym : ∀ x y, G x y → G y x) :
    Tests G S (pivots G S) ∧ (pivots G S).card ≤ cutRank G S := by
  have sub : pivots G S ⊆ univ \ S := by
    unfold pivots
    exact filter_subset _ _
  refine ⟨column_tests G S sym (pivots G S) sub (pivot_span G S n),?_⟩
  rw [← dim_full G S,← card_range (dim G S n)]
  apply card_le_card_of_injOn (fun x : Fin n => dim G S x.val)
  · intro x hx
    exact mem_range.mpr (pivot_lt G S hx x.isLt)
  · intro x hx y hy e
    change dim G S x.val = dim G S y.val at e
    rcases Nat.lt_trichotomy x.val y.val with lt | eq | gt
    · exact ((pivot_lt G S hx lt).ne e).elim
    · exact Fin.ext eq
    · exact ((pivot_lt G S hy gt).ne e.symm).elim

end HasseJump.Clique.Search.Probe
