import MathProofs.Erdos151.RamseySix41Leaves

/-! In a matching of blanks with a free edge every available
contact is used. A double at one end leaves the other end
isolated in the cap-four restriction. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks.PairCut
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}
  {x y z u v w d f l : Point}

theorem Data.reserved_hit (p : Data A L a b d) (i : x ∈ blank L)
    (e : A.Adj d x) (seven : used A L x = 7) (w : Fin 6) (wa : w ≠ a) (wb : w ≠ b) :
    1 ≤ hits A L x w := by
  have m : d ∈ offRow L w := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,p.two⟩,
    by simp [p.lab,wa,wb]⟩
  have one := card_pos.mpr (show (neighborsIn A (offRow L w) x).Nonempty from
    ⟨d,mem_neighbors.mpr ⟨m,e.symm⟩⟩)
  have cover := card_pos.mpr (p.covers w x i)
  have space := p.row_budget_on w {x}
  rw [links_flip A (offRow L w)] at space
  simp only [links,sum_singleton,card_singleton] at space
  have eq := EightBlanks.private_sum A L x
  rw [← add_sum_erase _ _ (mem_univ w)] at eq
  unfold used at seven
  unfold hits
  omega

theorem closed_hit (p : SixBudget A L) (i : z ∈ blank L)
    (out : z ∉ freeBlanks A L) (a : Fin 6) : 1 ≤ hits A L z a := by
  unfold hits
  by_contra! none
  exact out (missing_free p i (a := a) (by omega))

theorem closed_cost (p : SixBudget A L) (none : ¬ (freeBlanks A L).Nonempty)
    (a : Fin 6) (_ : a ∈ smallMarks L) : 6 ≤ cost A L a := by
  have t := sum_le_sum (s := blank L) fun z i => closed_hit p i (fun m => none ⟨z,m⟩) a
  rw [sum_const,smul_eq_mul,p.six,mul_one] at t
  exact t

theorem all_closed (p : SixBudget A L) (none : ¬ (freeBlanks A L).Nonempty) :
    mass A (blank L) = 6 := by
  have low := (edge_bounds 3 (by decide) p.blanks).2
  rw [p.six] at low
  change 6 ≤ mass A (blank L) at low
  have t := sum_le_sum (closed_cost p none)
  rw [sum_const,smul_eq_mul,three_small p] at t
  have := small_cost p
  have := places p
  omega

theorem low_price (p : SixBudget A L) (six : mass A (blank L) = 6)
    (i : x ∈ freeBlanks A L) (j : y ∈ freeBlanks A L) (e : A.Adj x y) :
    used A L x = 7 ∧ (∑ a ∈ smallMarks L, cost A L a) = 16 := by
  have room := places p
  have small := small_cost p
  have size := three_small p
  have many := one_lt_card.mpr ⟨x,i,y,j,e.ne⟩
  have few := free_limit p
  have low : 16 ≤ ∑ a ∈ smallMarks L, cost A L a := by
    by_contra! bad
    have line (a) (m : a ∈ smallMarks L) : 5 ≤ cost A L a := by
      have h := p.toRows.matching_line p.six six a
      rw [(mem_filter.mp m).2] at h
      unfold cost
      omega
    have sum := sum_le_sum line
    rw [sum_const,smul_eq_mul,size] at sum
    have cheap (a) (m : a ∈ smallMarks L) : cost A L a ≤ 5 := by
      by_contra! large
      have t := sum_lt_sum line ⟨a,m,large⟩
      rw [sum_const,smul_eq_mul,size] at t
      omega
    have hit (z w) (u : z ∈ freeBlanks A L) (v : w ∈ freeBlanks A L)
        (h : A.Adj z w) : z ∈ missesAll A L :=
      mem_filter.mpr ⟨(mem_filter.mp u).1,fun a n =>
        matching_miss p six (by omega) u v h n (cheap a n)⟩
    have := one_lt_card.mpr ⟨x,hit _ _ i j e,y,hit _ _ j i e.symm,e.ne⟩
    omega
  have mx := (mem_filter.mp i).1
  have my := (mem_filter.mp j).1
  have le (z) (_ : z ∈ blank L) :
      used A L z + (if z ∈ ({x,y} : Finset Point) then 1 else 0) ≤ 8 := by
    split
    · rename_i m
      have := (mem_filter.mp (pair_inside i j m)).2
      omega
    rw [← used_eq,add_zero]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (p.thin.deg (mem_univ _))
  refine ⟨?_,by omega⟩
  have := (mem_filter.mp i).2
  by_contra ne
  have s := sum_lt_sum le ⟨x,mx,by split <;> omega⟩
  simp only [used,sum_add_distrib,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (pair_inside mx my),card_pair_eq_two_iff.mpr e.ne,
    sum_const,smul_eq_mul,p.six] at s
  change mass A (blank L) + links A (blank L) (once L) + 2 < 6 * 8 at s
  omega

theorem Data.low_impossible (p : Data A L a b d) (six : mass A (blank L) = 6)
    (i : x ∈ freeBlanks A L) (j : y ∈ freeBlanks A L) (e : A.Adj x y) : False := by
  obtain ⟨_,price⟩ := low_price p.toSixBudget six i j e
  let S := (smallMarks L).filter fun w => cost A L w ≤ 5
  have two : 2 ≤ S.card := by
    have line (w) (m : w ∈ smallMarks L) :
        6 ≤ cost A L w + (if cost A L w ≤ 5 then 1 else 0) := by
      have h := p.toSixBudget.toRows.matching_line p.six six w
      rw [(mem_filter.mp m).2] at h
      unfold cost
      split <;> omega
    have t := sum_le_sum line
    rw [sum_const,smul_eq_mul,three_small p.toSixBudget,sum_add_distrib,price,← card_filter] at t
    change 3 * 6 ≤ 16 + S.card at t
    omega
  have few := free_limit p.toSixBudget
  have miss (z w) (u : z ∈ freeBlanks A L) (v : w ∈ freeBlanks A L)
      (h : A.Adj z w) (r) (n : r ∈ S) : hits A L z r = 0 :=
    matching_miss p.toSixBudget six (by omega) u v h (mem_filter.mp n).1 (mem_filter.mp n).2
  have live {r s : Point} (m : r ∈ freeBlanks A L) (n : s ∈ freeBlanks A L)
      (edge : A.Adj r s) (adj : A.Adj d r) : False := by
    have u := (mem_filter.mp m).1
    have v := (mem_filter.mp n).1
    have sub : S ⊆ {a,b} := by
      intro w t
      by_contra no
      simp only [mem_insert,mem_singleton,not_or] at no
      have := p.reserved_hit u adj (low_price p.toSixBudget six m n edge).1 w no.1 no.2
      have := miss _ _ m n edge w t
      omega
    have same := eq_of_subset_of_card_le sub (by rw [card_pair_eq_two_iff.mpr p.diff]; exact two)
    have := miss _ _ n m edge.symm a (by rw [same]; simp)
    have := miss _ _ n m edge.symm b (by rw [same]; simp)
    have := p.live_degree u adj v edge.symm
    have := all_leaves p.toSixBudget six v
    have := p.low a
    have := p.low b
    omega
  have no : Silent A L d := by
    unfold Silent
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨z,t⟩ := card_pos.mp pos
    obtain ⟨u,g⟩ := mem_neighbors.mp t
    have m := positive_free p.toSixBudget u (y := d)
      p.two.ge g.symm
    have pair := eq_of_subset_of_card_le (pair_inside i j)
      (by rw [card_pair_eq_two_iff.mpr e.ne]; exact few)
    rw [← pair,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact live i j e g
    exact live j i e.symm g
  obtain ⟨ga,gb,_⟩ := p.miss p.diff p.lab no
  obtain ⟨w,aw,bw,gw⟩ := p.third p.diff
  have t := p.toSixBudget.toRows.matching_line p.six six w
  have cost12 := (p.silent_cost p.diff p.lab no).2
  rw [ga,gb,p.six,six] at cost12
  let K : Finset (Fin 6) := {a,b,w}
  have sub : K ⊆ smallMarks L := by
    intro r n
    simp only [K,mem_insert,mem_singleton] at n
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases n with rfl|rfl|rfl <;> assumption
  have pay := sum_le_sum_of_subset (f := cost A L) sub
  rw [price,show K = {a,b,w} by rfl,sum_insert (by simp [p.diff,aw]),sum_pair bw] at pay
  unfold cost at pay
  omega

end Erdos151.MarkSums.SixBlanks.PairCut
