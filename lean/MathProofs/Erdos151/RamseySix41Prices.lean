import MathProofs.Erdos151.RamseySix41Low

/-! At four blank edges each blank sees the full groups exactly four
times. Each closed blank sees every small group exactly once. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

def smallHits (A : SimpleGraph Point) (L : Point → Label) (x : Point) :=
  ∑ i ∈ smallMarks L, hits A L x i

def fullHits (A : SimpleGraph Point) (L : Point → Label) (x : Point) :=
  ∑ i ∈ univ \ smallMarks L, hits A L x i

structure Priced (A : SimpleGraph Point) (L : Point → Label) : Prop extends SixBudget A L where
  eight : mass A (blank L) = 8
  free : ∀ r ∈ blank L, r ∈ freeBlanks A L ↔ deg A L r = 2
  range : ∀ r ∈ blank L, deg A L r = 1 ∨ deg A L r = 2

theorem price (p : SixBudget A L) (q : mass A (blank L) = 8)
    (i : x ∈ freeBlanks A L) (j : y ∈ freeBlanks A L) (e : A.Adj x y)
    (dx : 2 ≤ deg A L x) (dy : 2 ≤ deg A L y) : Priced A L := by
  have line := leaf_degrees p q (mem_filter.mp i).1 (mem_filter.mp j).1 e dx dy
  have pair := eq_of_subset_of_card_le (pair_inside i j)
    (by rw [card_pair_eq_two_iff.mpr e.ne]; exact free_limit p)
  constructor
  · exact p
  · exact q
  · intro r k
    rw [← pair,line _ k]
    by_cases m : r ∈ ({x,y} : Finset Point)
    · rw [if_pos m]; exact iff_of_true m rfl
    rw [if_neg m]
    exact iff_of_false m (by decide)
  intro r k
  rw [line _ k]
  split <;> omega

theorem Priced.account (p : Priced A L) (i : z ∈ blank L) :
    used A L z = deg A L z + (smallHits A L z + fullHits A L z) ∧
    (deg A L z = 1 → 3 ≤ smallHits A L z) ∧ fullHits A L z ≤ 4 := by
  have same : used A L z = deg A L z + (smallHits A L z + fullHits A L z) := by
    unfold used smallHits fullHits
    rw [add_comm (∑ i ∈ smallMarks L, hits A L z i),sum_sdiff (subset_univ (smallMarks L))]
    exact congrArg (deg A L z + ·) (EightBlanks.private_sum A L z).symm
  have closed (one : deg A L z = 1) : 3 ≤ smallHits A L z := by
    have line (a) (_ : a ∈ smallMarks L) : 1 ≤ hits A L z a := by
      by_contra! none
      have := (p.free z i).mp (missing_free p.toSixBudget i (a := a) (by omega))
      omega
    have t := sum_le_sum line
    rw [sum_const,smul_eq_mul,three_small p.toSixBudget,mul_one] at t
    exact t
  refine ⟨same,closed,?_⟩
  rcases p.range z i with one|two
  · have cap : used A L z ≤ 8 := by
      rw [← used_eq]
      exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (p.thin.deg (mem_univ _))
    have := closed one
    omega
  have cap := (mem_filter.mp ((p.free z i).mpr two)).2
  by_cases zero : smallHits A L z = 0
  · have bound := miss_all p.toSixBudget (z := z) (by
      intro a m
      have k := single_le_sum (f := hits A L z) (fun _ _ => Nat.zero_le _) m
      exact Nat.eq_zero_of_le_zero (k.trans zero.le))
    omega
  omega

theorem Priced.tariff (p : Priced A L) :
    (∀ a, (group L a).card = 4 → links A (blank L) (group L a) = 8) ∧
    (∀ z ∈ blank L, fullHits A L z = 4) := by
  let F := univ \ smallMarks L
  have size : F.card = 3 := by
    unfold F
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,three_small p.toSixBudget]
  have lower (a) (j : a ∈ F) : 8 ≤ links A (blank L) (group L a) := by
    have ne : (group L a).card ≠ 3 := fun h =>
      (mem_sdiff.mp j).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have t := p.full_contacts (a := a) (by have := p.low a; have := p.private_cap a; omega)
    rw [p.six] at t
    omega
  have upper (z) (i : z ∈ blank L) := (p.account i).2.2
  have eq : (∑ a ∈ F, links A (blank L) (group L a)) = ∑ z ∈ blank L, fullHits A L z := by
    unfold links fullHits
    exact sum_comm
  have low := sum_le_sum lower
  have high := sum_le_sum upper
  rw [sum_const,smul_eq_mul,size,eq] at low
  rw [sum_const,smul_eq_mul,p.six] at high
  constructor
  · intro a four
    have m : a ∈ F := mem_sdiff.mpr ⟨mem_univ _,fun j => by have := (mem_filter.mp j).2; omega⟩
    by_contra ne
    have t := sum_lt_sum lower ⟨a,m,lt_of_le_of_ne (lower a m) ne.symm⟩
    rw [sum_const,smul_eq_mul,size,eq] at t
    omega
  intro z i
  by_contra ne
  have t := sum_lt_sum upper ⟨z,i,lt_of_le_of_ne (upper z i) ne⟩
  rw [sum_const,smul_eq_mul,p.six] at t
  omega

end Erdos151.MarkSums.SixBlanks.PairCut
