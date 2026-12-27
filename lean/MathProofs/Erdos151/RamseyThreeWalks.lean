import MathProofs.Erdos151.RamseyThreeCharges

/-! With independent triples, count length-two walks through
the doubles. Four doubles cannot support enough contacts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.ThreeCharges
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {T D : Finset Point}

theorem has_edge (p : ThreeCharges A L T D) : ∃ a ∈ T, ∃ c ∈ T, A.Adj a c := by
  by_contra! no
  have zero : mass A T = 0 := links_independent (show Independent A T from fun {x y} i j => no x i y j)
  have numerical (n : ℕ) (small : n ≤ 3) : 3*n ≤ n*n + 2 := by
    interval_cases n <;> omega
  have each (x) (_ : x ∈ D) := numerical (neighborsIn A T x).card
    ((card_le_card (show neighborsIn A T x ⊆ T from filter_subset _ _)).trans p.three.le)
  have count := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,p.four,
    show (∑ x ∈ D, (neighborsIn A T x).card) = links A T D from links_flip A D T] at count
  have walks := TripleWalks.second_moment (q := extraCost A L) p.rows.thin D p.degree
  rw [p.three] at walks
  have prices := sum_le_sum (s := T) fun x _ => LowPairs.four_cost p.rows.thin.tf p.four x
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,smul_eq_mul,smul_eq_mul,p.three] at prices
  change 4*links A T D + 3*mass A D ≤ 3*18 at prices
  have bound := LowPairs.mass_bound p.rows.thin.tf D
  rw [p.four] at bound
  have := p.limit
  have := p.need
  omega

variable {a b c : Point}

theorem triple_set (p : ThreeCharges A L T D) (i : a ∈ T) (j : b ∈ T) (k : c ∈ T)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ({a,b,c} : Finset Point) = T := by
  apply eq_of_subset_of_card_le (insert_subset i (insert_subset j (singleton_subset_iff.mpr k)))
  have oa : a ∉ ({b,c} : Finset Point) := by simp [ab,ac]
  rw [p.three,card_insert_of_notMem oa,card_pair_eq_two_iff.mpr bc] <;> omega

theorem account (p : ThreeCharges A L T D) (i : a ∈ T) (j : b ∈ T) (k : c ∈ T)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    32 + 4*(extraCost A L a + extraCost A L b + extraCost A L c) ≤
      4*((neighborsIn A D a).card + (neighborsIn A D b).card +
        (neighborsIn A D c).card + mass A T) + mass A D ∧
    0 < extraCost A L a + extraCost A L b + extraCost A L c := by
  have oa : a ∉ ({b,c} : Finset Point) := by simp [ab,ac]
  have ob : b ∉ ({c} : Finset Point) := by simpa using bc
  have expand (f : Point → ℕ) : (∑ x ∈ T, f x) = f a + f b + f c := by
    rw [← p.triple_set i j k ab ac bc,sum_insert oa,sum_insert ob,sum_singleton,add_assoc]
  have need := p.need
  have paid := p.paid
  unfold links at need
  rw [expand,expand] at need
  rw [expand] at paid
  exact ⟨need,paid⟩

theorem overlap (p : ThreeCharges A L T D) (i : a ∈ T) (j : b ∈ T) (ab : a ≠ b) :
    (label A univ a b).card ≤ extraCost A L a + extraCost A L b := by
  have := LowPairs.common p.rows.thin ab (p.degree a i) (p.degree b j) (by omega)
  omega

end Erdos151.MarkSums.ThreeCharges
