import MathProofs.Erdos151.RamseyHeavyRows
import MathProofs.Erdos151.RamseyBlankCharge

/-! At (6,19,38) the weighted graph would have at least 24 edges.
A common neighbor for the multiple labels of a long mark then
forces two different omitted pairs to improve the supporting line. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}

theorem separated_pair (big : 7 ≤ (row L a).card) (lo : 6 ≤ (row L b).card)
    (sep : Disjoint (row L a) (row L b)) : 2 ≤ pairSurplus L {a,b} := by
  let S := Frozen.inside L (univ \ {a,b})
  have dis : Disjoint S (row L a ∪ row L b) := by
    apply disjoint_left.mpr
    intro x i j
    have miss := mem_inside.mp i
    rcases mem_union.mp j with m|m
    · exact (mem_sdiff.mp (miss (mem_filter.mp m).2)).2 (mem_insert_self _ _)
    exact (mem_sdiff.mp (miss (mem_filter.mp m).2)).2 (by simp)
  have n := card_le_univ (S ∪ (row L a ∪ row L b))
  rw [card_union_of_disjoint dis,card_union_of_disjoint sep,Fintype.card_fin] at n
  have table : ∀ k ≤ 25, 2 ≤ surplus k := by decide +kernel
  exact table (S.card + 4) (by omega)

theorem two_pairs (h : Rows A L) (long : ∀ i, 6 ≤ (row L i).card)
    (big : 7 ≤ (row L a).card) {x : Point} (many : 1 < (L x).card)
    (near : ∀ y ∈ row L a \ group L a, A.Adj x y) :
    4 ≤ ∑ K ∈ pairs, pairSurplus L K := by
  have live : (row L a \ group L a).Nonempty := by
    apply card_pos.mp
    have := h.private_cap a
    have sub : group L a ⊆ row L a := by
      intro y i
      exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp i).2]; simp⟩
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨y,i⟩ := live
  have out : a ∉ L x := fun u =>
    disjoint_left.mp (h.apart _ _ (near y i)) u (mem_filter.mp (mem_sdiff.mp i).1).2
  have one (d) (m : d ∈ L x) : ({a,d} : Label) ∈ pairs ∧ 2 ≤ pairSurplus L {a,d} := by
    have ne : a ≠ d := by rintro rfl; exact out m
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩,
      separated_pair big (long d) ?_⟩
    apply disjoint_left.mpr
    intro z j k
    have t := (mem_filter.mp k).2
    have n : z ∉ group L a := by
      intro p
      rw [(mem_filter.mp p).2,mem_singleton] at t
      exact ne t.symm
    exact disjoint_left.mp (h.apart _ _ (near z (mem_sdiff.mpr ⟨j,n⟩))) m t
  obtain ⟨b,u,c,v,bc⟩ := one_lt_card.mp many
  have ne : ({a,b} : Label) ≠ {a,c} := by
    intro eq
    have j : b ∈ ({a,c} : Label) := eq ▸ (show b ∈ ({a,b} : Label) by simp)
    exact bc (mem_singleton.mp ((mem_insert.mp j).resolve_left (by rintro rfl; exact out u)))
  have sub : ({({a,b} : Label),{a,c}} : Finset Label) ⊆ pairs :=
    insert_subset (one b u).1 (singleton_subset_iff.mpr (one c v).1)
  have bound := sum_le_sum_of_subset (f := pairSurplus L) sub
  have missing : ({a,b} : Label) ∉ ({({a,c} : Label)} : Finset Label) :=
    fun j => ne (mem_singleton.mp j)
  rw [sum_insert missing,sum_singleton] at bound
  have := (one b u).2
  have := (one c v).2
  omega

set_option maxHeartbeats 800000 in
theorem weighted_surplus (h : Rows A L) (long : ∀ i, 6 ≤ (row L i).card)
    (t : (blank L).card = 6) (s : (∑ x, (L x).card) = 38)
    (many : 48 ≤ weighted A (fun x => extra (L x).card)) :
    4 ≤ ∑ K ∈ pairs, pairSurplus L K := by
  have high : ∃ a, 7 ≤ (row L a).card := by
    by_contra! low
    have total := sum_le_sum (s := univ) fun a _ => show (row L a).card ≤ 6 from
      Nat.le_of_lt_succ (low a)
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,Frozen.sum_rows] at total
    omega
  obtain ⟨a,big⟩ := high
  let S := row L a \ group L a
  have sub : S ⊆ supportOf (fun x => extra (L x).card) := by
    intro y i
    obtain ⟨j,n⟩ := mem_sdiff.mp i
    have u := (mem_filter.mp j).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change 0 < (L y).card - 1
    by_contra! small
    have eq : L y = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr u)
      (by rw [card_singleton]; omega)).symm
    exact n (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have ind : Independent A S := by
    intro y z i j e
    exact disjoint_left.mp (h.apart y z e) (mem_filter.mp (mem_sdiff.mp i).1).2
      (mem_filter.mp (mem_sdiff.mp j).1).2
  have size : 3 ≤ S.card := by
    have := h.private_cap a
    have inc : row L a ⊆ S ∪ group L a := by
      intro y m
      by_cases n : y ∈ group L a
      · exact mem_union_right _ n
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,n⟩)
    have := (card_le_card inc).trans (card_union_le _ _)
    omega
  have ten : (∑ x, extra (L x).card) = 10 := by rw [extra_weight,t,s]
  obtain ⟨x,i,p⟩ := Heavy.common h.thin.tf ten many sub ind size
  have n : 0 < (L x).card - 1 := (mem_filter.mp i).2
  exact two_pairs h long big (x := x) (by omega) p

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
theorem exclude_six_nineteen {X : Point → Finset Point} (p : ActiveCuts.Inputs World)
    (long : ∀ a, 6 ≤ (row L a).card)
    (m : (∑ x, (X x).card) = 262) (t : (blank L).card = 6) (q : (once L).card = 19)
    (s : (∑ x, (L x).card) = 38) : layerTest 9 6 30 118 134 X L false = false := by
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    exfalso
    let g := residual_of_layer ok
    have h := of_layer g ok
    have w := weighted_bound h.thin.tf (fun x => extra (L x).card)
    rw [extra_weight,s,t] at w
    have bound : 48 + (∑ K ∈ pairs, pairSurplus L K) ≤
        weighted g.graph (fun x => extra (L x).card) := by
      have edge := contact_bound h (covers_blanks ok)
      have lines := sum_lines_surplus p ok g
      have vertex := vertex_bound h (r := 10) (Or.inl rfl)
      have massEq := g.mass_eq.trans m
      omega
    have := weighted_surplus h long t s (by omega)
    omega

end Erdos151.MarkSums
