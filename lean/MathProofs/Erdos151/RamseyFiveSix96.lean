import MathProofs.Erdos151.RamseyLoss95

/-! At 130 edges, five vertices of degree six supply exactly
thirty contacts. The four missed vertices see both sevens. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FiveSix96
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point}

structure Pair (A : SimpleGraph Point) (y z : Point) : Prop where
  thin : Thin A univ 8
  mass130 : mass A univ = 260
  five : (sixes A).card = 5
  floor : ∀ v, 6 ≤ (neighborsIn A univ v).card
  left : y ∈ sevens A
  right : z ∈ sevens A
  apart : z ∈ dual A univ y
  shared : (label A univ y z).card = 4
  one : ∀ v, (neighborsIn A (sixes A) v).card +
    (if v ∈ label A univ y z then 1 else 0) = 1

theorem counts (h : Thin A univ 8) (m : mass A univ = 260) :
    3*(fiveSet95 A).card + 2*(sixes A).card + (sevens A).card = 12 := by
  have line : ∀ d ≤ 8, 5 ≤ d →
      3*(if d = 5 then 1 else 0) + 2*(if d = 6 then 1 else 0) +
        (if d = 7 then 1 else 0) + d = 8 := by decide
  have t := sum_congr (s₁ := univ) rfl fun x i => line _ (h.deg i) (min_five h x)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at t
  unfold mass at m
  unfold fiveSet95 sixes sevens
  omega

set_option maxHeartbeats 1000000 in
theorem pair (h : Thin A univ 8) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ v ∈ neighborsIn A univ x, loss A v)
    (five : (sixes A).card = 5) : ∃ y z, Pair A y z := by
  have budget := counts h m
  have two : (sevens A).card = 2 := by omega
  have floor (v : Point) : 6 ≤ (neighborsIn A univ v).card := by
    by_contra! small
    have i : v ∈ fiveSet95 A := mem_filter.mpr ⟨mem_univ _,by have := min_five h v; omega⟩
    have := card_pos.mpr (show (fiveSet95 A).Nonempty from ⟨v,i⟩)
    omega
  obtain ⟨y,i,z,j,ne⟩ := one_lt_card.mp (show 1 < (sevens A).card by omega)
  have bound := LowPairs.common h ne (mem_sevens.mp i).le (mem_sevens.mp j).le (by decide)
  have need (v : Point) (_ : v ∈ univ) :
      1 ≤ (neighborsIn A (sixes A) v).card + (if v ∈ label A univ y z then 1 else 0) := by
    by_cases hit : 1 ≤ (neighborsIn A (sixes A) v).card
    · omega
    have each (u) (_ : u ∈ neighborsIn A univ v) :
        loss A u = 2*(if u ∈ sixes A then 1 else 0) + (if u ∈ sevens A then 1 else 0) := by
      have := floor u
      simp only [loss,mem_sixes,mem_sevens]
      split_ifs <;> omega
    have t := low v
    rw [sum_congr rfl each,sum_add_distrib,← mul_sum,restrict_count,restrict_count] at t
    have eq : neighborsIn A (sevens A) v = sevens A :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have u : v ∈ label A univ y z := mem_label.mpr ⟨mem_univ _,
      (mem_neighbors.mp (eq.symm.subset i)).2.symm,(mem_neighbors.mp (eq.symm.subset j)).2.symm⟩
    rw [if_pos u]
    omega
  have supply := sum_congr (s₁ := sixes A) rfl fun _ k => mem_sixes.mp k
  rw [incidence_flip,sum_const,smul_eq_mul,five] at supply
  have total := sum_le_sum need
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
    supply,← card_filter,filter_mem_eq_inter,univ_inter] at total
  have shared : (label A univ y z).card = 4 := by omega
  obtain ⟨v,u⟩ := card_pos.mp (show 0 < (label A univ y z).card by omega)
  obtain ⟨a,b,c⟩ := mem_label.mp u
  refine ⟨y,z,h,m,five,floor,i,j,mem_dual.mpr ⟨mem_univ _,ne.symm,
    fun e => h.tf (mem_univ _) (mem_univ _) a e b c⟩,shared,?_⟩
  intro w
  by_contra no
  have strict := sum_lt_sum need ⟨w,mem_univ _,lt_of_le_of_ne (need w (mem_univ _)) no.symm⟩
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
    supply,← card_filter,filter_mem_eq_inter,univ_inter,shared] at strict
  omega

variable {y z : Point}

theorem Pair.center (p : Pair A y z) : ∃ a ∈ sixes A, a ∈ label A univ y z := by
  by_contra! none
  have eq := sum_congr (s₁ := sixes A) rfl fun v i =>
    (show (neighborsIn A (sixes A) v).card = 1 by
      have t := p.one v
      rwa [if_neg (none v i),add_zero] at t)
  rw [sum_const,smul_eq_mul,p.five,← mass] at eq
  obtain ⟨_,even⟩ := mass_even A (sixes A)
  omega

theorem Pair.unique (p : Pair A y z) {a v : Point} (ha : a ∈ sixes A)
    (hv : v ∈ sixes A) (ne : v ≠ a) (w : Point) (e : A.Adj w a) : ¬ A.Adj w v := by
  have one := p.one w
  intro f
  exact ne (card_le_one_iff.mp (show (neighborsIn A (sixes A) w).card ≤ 1 by omega)
    (mem_neighbors.mpr ⟨hv,f⟩) (mem_neighbors.mpr ⟨ha,e⟩))

end Erdos151.MarkSums.FiveSix96
