import MathProofs.Erdos151.RamseySix41Prices

/-! A center can afford at most one small-group contact. If it
has one, its unique positive neighbor must supply both other marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

theorem Priced.one (p : Priced A L) (i : z ∈ blank L) (hi : deg A L z = 2) :
    smallHits A L z ≤ 1 := by
  have := (p.tariff).2 z i
  have := (p.account i).1
  have := (mem_filter.mp ((p.free z i).mpr hi)).2
  omega

theorem Priced.leaf_hit (p : Priced A L) (i : z ∈ blank L) (lo : deg A L z = 1)
    (ga : (group L a).card = 3) : hits A L z a = 1 := by
  have cap : used A L z ≤ 8 := by
    rw [← used_eq]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (p.thin.deg (mem_univ _))
  have := (p.tariff).2 z i
  have := (p.account i).1
  have line (b) (_ : b ∈ smallMarks L) : 1 ≤ hits A L z b := by
    by_contra! none
    have := (p.free z i).mp (missing_free p.toSixBudget i (a := b) (by omega))
    omega
  have m : a ∈ smallMarks L := mem_filter.mpr ⟨mem_univ _,ga⟩
  by_contra ne
  have t := sum_lt_sum line ⟨a,m,lt_of_le_of_ne (line a m) ne.symm⟩
  rw [sum_const,smul_eq_mul,three_small p.toSixBudget,mul_one] at t
  change 3 < smallHits A L z at t
  omega

theorem Priced.unit (p : Priced A L) (i : z ∈ blank L)
    (ga : (group L a).card = 3) : hits A L z a ≤ 1 := by
  rcases p.range z i with one|two
  · exact (p.leaf_hit i one ga).le
  exact (single_le_sum (f := hits A L z) (fun _ _ => Nat.zero_le _)
    (show a ∈ smallMarks L from mem_filter.mpr ⟨mem_univ _,ga⟩)).trans (p.one i two)

theorem Priced.one_pair (p : Priced A L) (i : z ∈ blank L) (hi : deg A L z = 2)
    (ne : a ≠ b) (ga : (group L a).card = 3) (gb : (group L b).card = 3) :
    hits A L z a + hits A L z b ≤ 1 := by
  have sub : ({a,b} : Finset (Fin 6)) ⊆ smallMarks L := insert_subset
    (mem_filter.mpr ⟨mem_univ _,ga⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,gb⟩))
  have t := sum_le_sum_of_subset (f := hits A L z) sub
  rw [sum_pair ne] at t
  exact t.trans (p.one i hi)

theorem Data.live_miss (p : Data A L a b d) (h : Priced A L) (i : x ∈ blank L)
    (e : A.Adj d x) (ga : (group L a).card = 3) : hits A L x a = 0 := by
  have dx := (h.free x i).mp (positive_free p.toSixBudget i (y := d)
    (by rw [p.lab,card_pair_eq_two_iff.mpr p.diff]) e.symm)
  obtain ⟨w,aw,bw,gw⟩ := p.third p.diff
  by_contra ne
  have := h.one_pair i dx aw ga gw
  have m : a ∈ smallMarks L := mem_filter.mpr ⟨mem_univ _,ga⟩
  have t := single_le_sum (f := hits A L x) (fun _ _ => Nat.zero_le _) m
  change hits A L x a ≤ smallHits A L x at t
  have := h.one i dx
  have := (h.account i).1
  have := h.tariff.2 x i
  have := p.reserved_hit i e (by omega) w aw.symm bw.symm
  omega

end Erdos151.MarkSums.SixBlanks.PairCut
