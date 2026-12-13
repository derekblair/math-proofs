import MathProofs.Sheehan.PortCut
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Distance-three packings in quartic skeletons

Two centres are at distance at least three precisely when their closed
neighbourhoods are disjoint. A maximal packing covers the skeleton by
balls of radius two. Each ball contains at most seventeen vertices.
-/

namespace Sheehan.WeakDomination

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def closedNbr (v : V) : Finset V := insert v (G.neighborFinset v)

private noncomputable def withinTwo (v : V) : Finset V :=
  insert v ((G.neighborFinset v).biUnion fun w => (closedNbr G w).erase v)

private lemma closedNbr_card (h : IsFourRegularSimple G) (v : V) :
    (closedNbr G v).card = 5 := by
  rw [closedNbr, card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree, h]

private lemma withinTwo_card (h : IsFourRegularSimple G) (v : V) :
    (withinTwo G v).card ≤ 17 := by
  apply (card_insert_le _ _).trans
  have hb := card_biUnion_le_card_mul (G.neighborFinset v)
    (fun w => (closedNbr G w).erase v) 4 (by
      intro w hw
      have hv : v ∈ closedNbr G w :=
        mem_insert_of_mem ((G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hw).symm)
      rw [card_erase_of_mem hv, closedNbr_card G h])
  rw [G.card_neighborFinset_eq_degree, h] at hb
  exact Nat.succ_le_succ hb

private lemma separated (x v : V) (hx : x ∉ withinTwo G v) :
    Disjoint (closedNbr G x) (closedNbr G v) := by
  apply disjoint_left.mpr
  intro w hxw hvw
  apply hx
  by_cases he : x = v
  · exact mem_insert.mpr (Or.inl he)
  apply mem_insert_of_mem
  rcases mem_insert.mp hvw with rfl | hw
  · have hadj := (G.mem_neighborFinset _ _).mp
      ((mem_insert.mp hxw).resolve_left (Ne.symm he))
    exact mem_biUnion.mpr ⟨x, (G.mem_neighborFinset _ _).mpr hadj.symm,
      mem_erase.mpr ⟨he, mem_insert_self _ _⟩⟩
  refine mem_biUnion.mpr ⟨w, hw, mem_erase.mpr ⟨he, ?_⟩⟩
  rcases mem_insert.mp hxw with rfl | hw'
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw').symm)

/-- Every packing has density at most one fifth. -/
theorem packing_upper (h : IsFourRegularSimple G) (P : Finset V)
    (hP : (P : Set V).PairwiseDisjoint (closedNbr G)) :
    5 * P.card ≤ Fintype.card V := by
  have hb := card_le_univ (P.biUnion (closedNbr G))
  rw [card_biUnion hP] at hb
  simpa [closedNbr_card G h, mul_comm] using hb

/-- Some distance-three packing contains at least the ceiling of the order
divided by seventeen. The skeleton need not be connected. -/
theorem packing_lower (h : IsFourRegularSimple G) :
    ∃ P : Finset V, (P : Set V).PairwiseDisjoint (closedNbr G) ∧
      Fintype.card V ≤ 17 * P.card := by
  let packs := univ.filter fun P : Finset V => (P : Set V).PairwiseDisjoint (closedNbr G)
  have he : ∅ ∈ packs := mem_filter.mpr ⟨mem_univ _, by simp⟩
  obtain ⟨P, hP, hmax⟩ := exists_max_image packs card ⟨_, he⟩
  have hp := (mem_filter.mp hP).2
  refine ⟨P, hp, ?_⟩
  have hsub : univ ⊆ P.biUnion (withinTwo G) := by
    intro x _
    by_contra hx
    have hfar (v : V) (hv : v ∈ P) : x ∉ withinTwo G v :=
      fun hm => hx (mem_biUnion.mpr ⟨v, hv, hm⟩)
    have hn : x ∉ P := fun hm => hfar x hm (mem_insert_self _ _)
    have hi : insert x P ∈ packs := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact separated G _ _ (hfar b hb')
      · exact (separated G _ _ (hfar a ha')).symm
      · exact hp ha' hb' hab
    have hh := hmax _ hi
    rw [card_insert_of_notMem hn] at hh
    omega
  have hb := (card_le_card hsub).trans
    (card_biUnion_le_card_mul P (withinTwo G) 17 (fun v _ => withinTwo_card G h v))
  simpa only [card_univ, mul_comm] using hb

end Sheehan.WeakDomination
