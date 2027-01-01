import MathProofs.HasseJump.ExpressionCoreGridBase
import Mathlib.Data.Nat.Choose.Bounds

/-! # Lower bounds for the number of completions of a trace

A hint has to exclude small sides and the complements of small sides.
Consequently it is the smaller of its two bit counts that matters.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Finset
open Profiles (target)
open Probe (cutRank)

variable {p : Poset} {j s l b : ℕ} {T W : Finset (Fin p.code.N)}

theorem completions (sub : W ⊆ T) (room : W.card + s ≤ j) :
    (p.code.N - T.card).choose s ≤ (sides p j T W).card := by
  let R := (univ \ T).powersetCard s
  have size : R.card = (p.code.N - T.card).choose s := by
    simp [R,card_sdiff_of_subset]
  rw [← size]
  have free (U) (hu : U ∈ R) : ∀ x ∈ U, x ∉ T :=
    fun _ hx => (mem_sdiff.mp ((mem_powersetCard.mp hu).1 hx)).2
  refine card_le_card_of_injOn (fun U => W ∪ U) ?_ ?_
  · intro U hu
    refine mem_sides.mpr ⟨?_,(Probe.rank_le_load _ _).trans ((Cuts.load_le _ _).trans
      ((card_union_le _ _).trans ?_))⟩
    · ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.2.resolve_right (fun a => free U hu x a h.1),
        fun h => ⟨sub h,.inl h⟩⟩
    · rw [(mem_powersetCard.mp hu).2]
      exact room
  · intro U hu V hv eq
    change W ∪ U = W ∪ V at eq
    ext x
    constructor
    · intro u
      have m : x ∈ W ∪ V := eq ▸ mem_union_right W u
      exact (mem_union.mp m).resolve_left (fun w => free U hu x u (sub w))
    · intro v
      have m : x ∈ W ∪ U := eq.symm ▸ mem_union_right W v
      exact (mem_union.mp m).resolve_left (fun w => free V hv x v (sub w))

theorem flip (hw : W ⊆ T) :
    (sides p j T (T \ W)).card ≤ (sides p j T W).card := by
  refine card_le_card_of_injOn (fun U => univ \ U) ?_ ?_
  · intro U hu
    obtain ⟨a,r⟩ := mem_sides.mp hu
    refine mem_sides.mpr ⟨?_,?_⟩
    · ext x
      have eq : x ∈ T ∩ U ↔ x ∈ T \ W := by rw [a]
      have m : x ∈ W → x ∈ T := fun h => hw h
      simp only [mem_inter,mem_sdiff,mem_univ,true_and] at eq ⊢
      tauto
    · exact (Probe.rank_complement (target false p) (fun _ _ e => Or.symm e) U).le.trans r
  · intro U _ V _ eq
    have h := congrArg (fun A => univ \ A) eq
    simpa using h

theorem hard_of_rank {S : Finset (Fin p.code.N)}
    (many : b < (p.code.N - l).choose s)
    (rank : l / 2 + s ≤ cutRank (target false p) S) : Hard p b l S := by
  intro T small
  have count := many.trans_le (Nat.choose_le_choose _ (Nat.sub_le_sub_left small _))
  have sub : T ∩ S ⊆ T := inter_subset_left
  by_cases low : (T ∩ S).card ≤ l / 2
  · exact count.trans_le (completions sub (by omega))
  have le : (T \ (T ∩ S)).card ≤ l / 2 := by
    rw [card_sdiff_of_subset sub]
    omega
  exact count.trans_le ((completions sdiff_subset (by omega)).trans (flip sub))

theorem mass_large (j : ℕ) (room : s ≤ j) :
    p.code.N.choose s ≤ mass p j := by
  simpa [mass] using (completions (p := p) (W := ∅) (T := ∅) (s := s) (j := j)
    (by simp) (by simpa using room))

end HasseJump.Clique.Search.Cores.Traces.Grid
