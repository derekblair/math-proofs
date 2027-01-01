import MathProofs.Erdos151.RamseyBudget127Walk
import MathProofs.Erdos151.RamseyRare83

/-! Each tight six would need a different loose six. Applying the
unique-walk bound at the tight vertex allows only one of its two
neighbors of degree six to continue to a different six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem leaf127 (h : Thin A univ 8) (m : mass A univ = 254)
    (none : ∀ y, ¬ refund A y) (many : 5 ≤ (sixes A).card) (t : tight A x) :
    ∃ y ∈ loose127 A, A.Adj x y ∧ ∀ z ∈ sixes A, A.Adj z y → z = x := by
  obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp (two_neighbors127 h m none many t)
  by_contra no
  have extend (y) (u : y ∈ neighborsIn A (sixes A) x) :
      ∃ z ∈ sixes A, z ≠ x ∧ y ∈ label A univ x z := by
    obtain ⟨six,e⟩ := mem_neighbors.mp u
    by_cases p : tight A y
    · obtain ⟨z,k,d⟩ := exists_mem_ne (two_neighbors127 h m none many p) x
      exact ⟨z,(mem_neighbors.mp k).1,d,mem_label.mpr ⟨mem_univ _,e,(mem_neighbors.mp k).2.symm⟩⟩
    have paid : y ∈ loose127 A :=
      mem_filter.mpr ⟨mem_univ _,(mem_sixes.mp six).le,p⟩
    by_contra stop
    apply no
    refine ⟨y,paid,e,?_⟩
    intro z k f
    by_contra diff
    exact stop ⟨z,k,diff,mem_label.mpr ⟨mem_univ _,e,f⟩⟩
  obtain ⟨v,k,r,l⟩ := extend a i
  obtain ⟨w,q,s,u⟩ := extend b j
  exact ne (h.unique_walk83 (by simp) (mem_univ _) (mem_univ _) (mem_univ _)
    t.1 (mem_sixes.mp k) (mem_sixes.mp q) t.2 r.symm s.symm l u).2

theorem four_sixes127 (h : Thin A univ 8) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) : (sixes A).card ≤ 4 := by
  by_contra! bad
  have many : 5 ≤ (sixes A).card := by omega
  have cost := allowance127 h m none
  have sub : sixes A ⊆ low A := fun _ i => mem_low.mpr (mem_sixes.mp i).le
  have := card_le_card sub
  have only : (loose127 A).card ≤ 1 := by omega
  have both : 1 < (sixes A \ loose127 A).card := by
    have := card_sdiff_add_card_inter (sixes A) (loose127 A)
    have := card_le_card (show sixes A ∩ loose127 A ⊆ loose127 A from inter_subset_right)
    omega
  have isTight (z) (i : z ∈ sixes A \ loose127 A) : tight A z := by
    obtain ⟨d,out⟩ := mem_sdiff.mp i
    by_contra fail
    exact out (mem_filter.mpr ⟨mem_univ _,(mem_sixes.mp d).le,fail⟩)
  obtain ⟨a,i,b,j,ne⟩ := one_lt_card.mp both
  obtain ⟨y,p,e,_⟩ := leaf127 h m none many (isTight a i)
  obtain ⟨z,q,_,unique⟩ := leaf127 h m none many (isTight b j)
  have eq := card_le_one_iff.mp only p q
  subst z
  exact ne (unique a (mem_sdiff.mp i).1 e)

theorem excess127 (h : Rows A L) (m : mass A univ = 254)
    (none : ∀ x, ¬ refund A x) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≤ 72 := by
  have floor := no_fives127 h.thin m none
  have small (x) : (L x).card ≤ 3 := by
    have := floor x
    have := h.degree x
    omega
  have sub : triples L ⊆ sixes A := by
    intro y i
    have := h.degree y
    have := mem_triple.mp i
    exact mem_sixes.mpr (le_antisymm (by omega) (floor y))
  rw [count_triples small]
  have := (card_le_card sub).trans (four_sixes127 h.thin m none)
  omega

end Erdos151.MarkSums.WalkDeficit
