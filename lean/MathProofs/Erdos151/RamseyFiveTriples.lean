import MathProofs.Erdos151.RamseyDoubleWalk
import MathProofs.Erdos151.RamseyTripleContacts

/-! Among five vertices of degree at most six, six internal edges
would require too many common neighbors. Apply this to triples in
a support of seven or eight vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {T : Finset Point}

theorem five_low_mass (h : Thin A univ 8) (size : T.card = 5)
    (low : ∀ x ∈ T, (neighborsIn A univ x).card ≤ 6) : mass A T ≤ 10 := by
  have walk := TripleWalks.edge_moment (q := fun _ => 1) (T := T) h T low
  simp only [sum_const,smul_eq_mul,mul_one,links_self,size] at walk
  have each (x) (_ : x ∈ T) :
      5*(neighborsIn A T x).card ≤ (neighborsIn A T x).card * (neighborsIn A T x).card + 6 := by
    have bound (n : ℕ) (small : n ≤ 5) : 5*n ≤ n*n+6 := by interval_cases n <;> decide
    exact bound _ ((card_le_card (filter_subset _ T)).trans size.le)
  have total := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,size] at total
  obtain ⟨_,even⟩ := mass_even A T
  unfold mass at walk even ⊢
  omega

theorem five_triple_weight (h : Rows A L) (small : ∀ x, (L x).card ≤ 3)
    (count : (∑ x, extra (L x).card) = (supportOf fun x => extra (L x).card).card + 5) :
    let w := fun x => extra (L x).card
    let U := supportOf w
    let Q := ∑ x ∈ U, aboveFive A x
    (U.card = 7 → weighted A w ≤ 68) ∧
    (U.card = 8 → Q ≤ 10 → weighted A w ≤ 76) := by
  let w := fun x => extra (L x).card
  let U := supportOf w
  obtain ⟨T,sub,shape,size,low,_,_,three⟩ := TripleWalks.support_profile h small count
  have five : T.card = 5 := Nat.add_left_cancel size
  have six (x) (i : x ∈ T) : (neighborsIn A univ x).card ≤ 6 := by
    have := h.degree x
    rw [three x i] at this
    omega
  have bound : weighted A w ≤ 2 * mass A U + 20 := by
    rw [← Heavy.restrict_total]
    have := five_low_mass h.thin five six
    have := TripleWalks.expand A sub shape
    have := TripleWalks.split_weight A sub shape
    omega
  constructor
  · intro seven
    have cap := LowPairs.mass_bound h.thin.tf U
    rw [seven] at cap
    omega
  intro eight few
  have walk := (low_walk h.thin low).2
  rw [eight] at walk
  omega

end Erdos151.MarkSums
