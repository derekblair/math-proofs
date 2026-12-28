import MathProofs.HasseJump.ExpressionCutExact
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Deciding both budgets with one bit per vertex subset

In each round all rows read only the preceding table. Different
partitions of the same support are interchangeable because its
outside rows depend on the support alone.
-/

namespace HasseJump.Clique.Search.Cuts
open Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  (G : V → V → Prop) [DecidableRel G] (k b : ℕ)

def step (prev : Finset (Finset V)) : Finset (Finset V) :=
  (univ : Finset V).powerset.filter fun S => load G S ≤ k ∧
    (S.card ≤ 1 ∨ ∃ A ∈ S.powerset, A.Nonempty ∧ (S \ A).Nonempty ∧
      A ∈ prev ∧ S \ A ∈ prev ∧ load G A + load G (S \ A) ≤ b)

def table : ℕ → Finset (Finset V)
  | 0 => ∅
  | n+1 => step G k b (table n)

def test := decide ((univ : Finset V) ∈ table G k b (Fintype.card V + 1))

variable {G k b} {S : Finset V} {n : ℕ}

theorem sound (h : S ∈ table G k b n) : Plan G k b S := by
  induction n generalizing S with
  | zero => exact (notMem_empty _ h).elim
  | succ n ih =>
    rw [table,step,mem_filter] at h
    obtain ⟨_,cap,small | ⟨A,sub,a,c,l,r,pair⟩⟩ := h
    · exact .base small cap
    · have union := union_sdiff_of_subset (mem_powerset.mp sub)
      have sep : Disjoint A (S \ A) := disjoint_left.mpr fun _ m z => (mem_sdiff.mp z).2 m
      have p := Plan.split (ih l) (ih r) a c sep (by rwa [union]) pair
      rwa [union] at p

theorem Plan.stored (p : Plan G k b S) (fuel : S.card < n) : S ∈ table G k b n := by
  induction p generalizing n with
  | @base S small cap =>
    cases n with
    | zero => omega
    | succ n =>
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S),cap,.inl small⟩
  | @split A B _ _ a c sep cap pair il ir =>
    cases n with
    | zero => omega
    | succ n =>
      rw [card_union_of_disjoint sep] at fuel
      have ha := card_pos.mpr a
      have hc := card_pos.mpr c
      rw [table,step,mem_filter]
      refine ⟨mem_powerset.mpr (subset_univ _),cap,.inr
        ⟨A,mem_powerset.mpr subset_union_left,a,?_⟩⟩
      rw [union_sdiff_cancel_left sep]
      exact ⟨c,il (by omega),ir (by omega),pair⟩

theorem table_iff (fuel : S.card < n) : S ∈ table G k b n ↔ Plan G k b S :=
  ⟨sound,fun p => p.stored fuel⟩

theorem test_iff : test G k b = true ↔ Plan G k b univ := by
  rw [test,decide_eq_true_eq]
  exact table_iff (by rw [card_univ]; omega)

theorem capacity (G : V → V → Prop) [DecidableRel G] (k b n : ℕ) :
    (table G k b n).card ≤ 2 ^ Fintype.card V := by
  have sub : table G k b n ⊆ (univ : Finset V).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  simpa only [card_powerset,card_univ] using card_le_card sub

/-- Includes both orders of every split and both empty-side tests.
This counts available choices, without charging a table lookup. -/
theorem choices (S : Finset V) :
    (∑ A ∈ S.powerset, A.powerset.card) = 3^S.card := by
  simpa only [card_powerset,one_pow,mul_one,show (2:ℕ)+1=3 from rfl] using
    sum_pow_mul_eq_add_pow (2 : ℕ) 1 S

end HasseJump.Clique.Search.Cuts
