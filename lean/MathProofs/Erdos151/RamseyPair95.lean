import MathProofs.Erdos151.RamseySixPair93

/-! When the blank bound is tight, deleting a six leaves precisely
117 edges. A second deletion to order 25 now costs 67 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums

open Frozen
variable {X : Point → Finset Point} {L : Point → Label} {K : Label}

local notation "mark" => (fun a : Fin 6 => @Sum.inr Point (Option (Fin 6)) (some a))

theorem single_deletion (r : ResidualGraph 118 134 X) (L : Point → Label) (b : Fin 6) :
    dual (rebuild r L) univ (mark b) = lifted L (univ \ {b}) := by
  ext w
  rcases w with x|(_|c)
  · rw [mem_dual,mem_lifted_pt,mem_inside]
    simp only [mem_univ,ne_eq,Sum.inl_ne_inr,not_false_eq_true,rebuild,edges,true_and]
    constructor
    · intro h a i
      exact mem_sdiff.mpr ⟨mem_univ _,by rw [mem_singleton]; rintro rfl; exact h i⟩
    intro u i
    exact (mem_sdiff.mp (u i)).2 (mem_singleton_self _)
  · simp [mem_dual,rebuild,edges,root_not_lifted]
  simp [mem_dual,rebuild,edges,mem_lifted_mark]

def bonus95 (L : Point → Label) (K : Label) :=
  if hasSixRow L K ∧ (restoredOrder L K = 25 ∨ restoredOrder L K = 26) then 2
  else pairBonus L K

def Floors95 (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ K ∈ pairs, 18 * restoredOrder L K + 2 * bonus95 L K ≤
    mass A (Frozen.inside L (univ \ K)) +
      2 * (∑ x ∈ Frozen.inside L (univ \ K), (L x).card) + 320 + 2 * pairLoss L K

set_option synthInstance.maxSize 2048 in
theorem floors95 (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (tight : 270 ≤ (∑ x, (X x).card) + 2*(blank L).card) :
    Floors95 r.graph L := by
  intro K i
  unfold bonus95
  split
  next hit =>
    obtain ⟨⟨a,b,ne,rfl,small⟩,size⟩ := hit
    rcases size with q|q
    · have four : (univ \ ({a,b} : Label)).card = 4 := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
          card_pair_eq_two_iff.mpr ne]
      have n : (lifted L (univ \ {a,b})).card = 25 := by
        rw [card_lifted,four]
        exact q
      have m : mark a ∈ dual (rebuild r L) univ (mark b) :=
        mem_dual.mpr ⟨mem_univ _,fun e => ne (mark_injective e),fun e => e⟩
      have first := dual_size (G := rebuild r L) (mem_univ (mark b))
      rw [show (univ : Finset World).card = 41 by simp,mark_degree r L b,small] at first
      have budget := (budget117_of_six ok r small).2
      rw [← single_deletion r L b] at budget
      rw [← rebuild_mass_inside r L (univ \ {a,b})]
      rw [← two_deletions r L a b] at n ⊢
      have second := dual_size (G := rebuild r L) m
      have h := (rebuild_thin ok r).away (mem_univ (mark b))
      have := h.seven67_small (by omega) m n (by omega)
      omega
    have := six_pair_floor ok r b a ne small q
    omega
  exact (pair_floors ok r K i).2

end Erdos151.MarkSums
