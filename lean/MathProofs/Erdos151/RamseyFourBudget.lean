import MathProofs.Erdos151.RamseyTripleSlots
import MathProofs.Erdos151.RamseyFourMoments
import MathProofs.Erdos151.RamseyExteriorWalk

/-! After excluding quads, four units of weight in excess of the
support mean exactly four triples. Small supports are limited by
the opposite marks. Larger ones are limited by the walk counts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen Heavy

private theorem small_budget {t p u Q b g w M k d l : ℕ}
    (lo : 4 ≤ t) (hi : t ≤ 5) (full : 2*t+p = 32) (size : u = t+2)
    (first : 7*u ≤ 18+5*Q) (second : 4*u+12 ≤ 18+2*Q+3*b)
    (pay : 60+3*Q+2*b ≤ g+9*u) (rows : (t-4)*p+2*g ≤ w+10+2*t)
    (walk : 8*M+9*Q ≤ 20*u+2*(u*Q))
    (expand : w = M+2*l+k) (split : w = 4*l+d)
    (cap : 2*d ≤ (u-4)^2) (slots : l ≤ 4*(u-4))
    (matching : t = 5 → 12 ≤ l → k ≤ 4) : False := by
  subst u
  rcases (show t = 4 ∨ t = 5 by omega) with rfl|rfl
  · norm_num at *
    omega
  have match_bound := matching rfl
  norm_num at *
  have q : 7 ≤ Q := by omega
  have lower : 50 ≤ w := by omega
  have := match_bound (by omega)
  omega

private theorem large_budget {t p u Q b g w M e : ℕ}
    (lo : 6 ≤ t) (hi : t ≤ 8) (full : 2*t+p = 32) (size : u = t+2)
    (first : 7*u ≤ 18+5*Q) (second : 4*u+12 ≤ 18+2*Q+3*b)
    (pay : 60+3*Q+2*b ≤ g+9*u) (rows : (t-4)*p+2*g ≤ w+10+2*t)
    (base : 16*t+2*g ≤ w+82) (even : M = 2*e)
    (outer : Q+8 ≤ 2*u → 2*M+45*u ≤ 18+8*(5*u+Q))
    (walk : 6*M ≤ 18+8*u+u*Q)
    (a : 2*w ≤ 2*M+5*u+16+3*b) (c : 3*w ≤ 4*M+4*u+32+4*b) : False := by
  have cases : Q+8 ≤ 2*u ∨ Q+7 = 2*u ∨ 2*u ≤ Q+6 := by omega
  subst u
  rcases cases with small|border|large
  · have := outer small
    interval_cases t <;> norm_num at * <;> omega
  · -- At seven blanks the unrounded upper bound on M is 31.5.
    by_cases seven : t = 7
    · subst t
      norm_num at *
      have cap : M ≤ 30 := by omega
      omega
    interval_cases t <;> norm_num at * <;> omega
  interval_cases t <;> norm_num at * <;> omega

variable {A : SimpleGraph Point} {L : Point → Label}

theorem four_triples_impossible (h : Rows A L) (m : mass A univ = 252)
    (s : (∑ x, (L x).card) = 40) (lo : 4 ≤ (blank L).card) (hi : (blank L).card ≤ 8)
    (full : 2*(blank L).card + (once L).card = 32) (small : ∀ x, (L x).card ≤ 3)
    (rows : ((blank L).card-4)*(once L).card + 2*gains A L ≤
      weighted A (fun y => extra (L y).card) + 10 + 2*(blank L).card)
    (base : 16*(blank L).card + 2*gains A L ≤ weighted A (fun y => extra (L y).card) + 82) :
    False := by
  let w := fun x => extra (L x).card
  let U := supportOf w
  have size : U.card = (blank L).card + 2 := by
    have eq : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
    omega
  have count : (∑ x, extra (L x).card) = U.card + 4 := by
    rw [extra_weight,s]
    omega
  obtain ⟨T,sub,shape,total,low,deg,one,three⟩ := TripleWalks.support_profile h small count
  have four : T.card = 4 := Nat.add_left_cancel total
  obtain ⟨pay,first,second⟩ := positive_estimates h m
  rw [show (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 72 by omega] at second
  have cost : 4*U.card+12 ≤ 18+2*(∑ x ∈ U, aboveFive A x)+3*(∑ x, extraCost A L x) := by
    omega
  rw [← restrict_total] at rows base
  obtain ⟨sum,walk⟩ := low_walk h.thin low
  by_cases few : (blank L).card ≤ 5
  · have rem : (U \ T).card = U.card - 4 := by rw [card_sdiff_of_subset sub,four]
    have cap := LowPairs.mass_bound h.thin.tf (U \ T)
    rw [rem] at cap
    have slots := sum_le_sum (TripleWalks.slot_cap h sub shape three (by omega))
    rw [sum_const,smul_eq_mul,four,rem] at slots
    refine small_budget lo few full size first cost pay rows walk (TripleWalks.expand A sub shape)
      (TripleWalks.split_weight A sub shape) cap slots ?_
    intro five
    exact TripleWalks.saturated_slots h sub shape three four (by omega) (by omega)
  obtain ⟨e,even⟩ := mass_even A U
  obtain ⟨a,c⟩ := TripleWalks.four_weight h.thin sub four shape deg one
  refine large_budget (by omega) hi full size first cost pay rows base even ?_
    (exterior_walk h.thin m low) a c
  intro spent
  rw [← sum]
  have six := (no_five_of_cost h m U (by omega)).2
  exact outside_doubles h.thin m six U

end Erdos151.MarkSums
