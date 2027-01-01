import MathProofs.HasseJump.BagDetourLink

/-! # Recovering the missing exceptions from representatives

Fix the guessed deletions Q (clique plus one exception). Every
remaining exception can be reached from every representative through
its own component. A cheap separating deletion must hit all but
one of those disjoint regions if it leaves any exception alive.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Multiway
open Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {R Q E Y : Area n}
  {C : Fin n → Area n}

def hit (R Y : Area n) (C : Fin n → Area n) :=
  R.filter fun r => (C r ∩ Y).Nonempty

theorem hit_le (apart : (↑R : Set (Fin n)).PairwiseDisjoint C) :
    (hit R Y C).card ≤ Y.card := by
  have dis : (↑(hit R Y C) : Set (Fin n)).PairwiseDisjoint (fun r => C r ∩ Y) := by
    intro x hx y hy ne
    exact (apart (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne).mono
      inter_subset_left inter_subset_left
  have sub : (hit R Y C).biUnion (fun r => C r ∩ Y) ⊆ Y := by
    intro z hz
    obtain ⟨_,_,m⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp m).2
  calc
    _ = ∑ _r ∈ hit R Y C, (1 : ℕ) := by simp
    _ ≤ ∑ r ∈ hit R Y C, (C r ∩ Y).card :=
      sum_le_sum fun _ h => card_pos.mpr (mem_filter.mp h).2
    _ = ((hit R Y C).biUnion (fun r => C r ∩ Y)).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub

def SeparatesReps (G : Fin n → Fin n → Bool) (R Q Y : Area n) :=
  Disjoint R (Q ∪ Y) ∧ ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ¬ Link G (univ \ (Q ∪ Y)) r s

theorem recover (sym : ∀ x y, G x y = G y x)
    (apart : (↑R : Set (Fin n)).PairwiseDisjoint C)
    (outside : ∀ r ∈ R, Disjoint (C r) Q) (free : Disjoint E Q)
    (full : ∀ r ∈ R, ∀ z ∈ E, Link G (C r) r z)
    (many : E.card + 2 ≤ R.card) (cheap : Y.card ≤ E.card)
    (cut : SeparatesReps G R Q Y) : Y = E := by
  have small := hit_le (Y := Y) apart
  have sub : hit R Y C ⊆ R := filter_subset _ _
  have count : 1 < (R \ hit R Y C).card := by
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨r,m,s,h,ne⟩ := one_lt_card.mp count
  have safe (u : Fin n) (k : u ∈ R \ hit R Y C) : C u ⊆ univ \ (Q ∪ Y) := by
    obtain ⟨i,j⟩ := mem_sdiff.mp k
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro b
    rcases mem_union.mp b with a | a
    · exact disjoint_left.mp (outside u i) hx a
    exact j (mem_filter.mpr ⟨i,⟨x,mem_inter.mpr ⟨hx,a⟩⟩⟩)
  symm
  refine eq_of_subset_of_card_le ?_ cheap
  intro z hz
  by_contra missing
  have alive : z ∈ univ \ (Q ∪ Y) :=
    mem_sdiff.mpr ⟨mem_univ _,fun a => disjoint_left.mp free hz
      ((mem_union.mp a).resolve_right missing)⟩
  have left := (full r (mem_sdiff.mp m).1 z hz).mono (safe r m)
  have right := (full s (mem_sdiff.mp h).1 z hz).mono (safe s h)
  exact cut.2 r (mem_sdiff.mp m).1 s (mem_sdiff.mp h).1 ne
    (left.trans (right.flip sym) alive)

end HasseJump.Frontier.Detour.Leaf.Port.Multiway
