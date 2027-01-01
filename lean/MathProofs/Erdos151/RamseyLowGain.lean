import MathProofs.Erdos151.RamseyLowJoined
import MathProofs.Erdos151.RamseyLowWeight
import MathProofs.Erdos151.RamseyBlankDeficit

/-! Two bounds on restoration gain. The first charges every vertex
of degree below eight. The second uses the number of fives. Together
they exclude (4,23,39) at 127 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Low127
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem vertex (i d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 8) (cap : d+i ≤ 9) :
    3*(if d < 8 then 1 else 0) ≤ gain i d + 3*(if 0 < extra i then 1 else 0) ∧
    20 + 2*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) ≤
      gain i d + 3*d + 6*(if 0 < extra i then 1 else 0) + 5*(if d = 5 then 1 else 0) := by
  have : i ≤ 4 := by omega
  interval_cases d <;> interval_cases i <;> first | decide | omega

theorem gain_bounds (h : Rows A L) :
    let u := (supportOf fun x => extra (L x).card).card
    let f := (univ.filter fun x => (neighborsIn A univ x).card = 5).card
    3*(low A).card ≤ gains A L + 3*u ∧
    680 + 2*((∑ x, (L x).card) + 2*(blank L).card + (once L).card) ≤
      gains A L + 3*mass A univ + 6*u + 5*f := by
  have each (x) (m : x ∈ univ) :=
    vertex _ _ (min_five h.thin x) (h.thin.deg m) (h.degree x)
  have a := sum_le_sum fun x m => (each x m).1
  have b := sum_le_sum fun x m => (each x m).2
  have priv : (univ.filter fun x => (L x).card = 1) = once L := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_once]
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,priv,sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin] at a b
  exact ⟨a,b⟩

theorem lower (h : Rows A L) (m : mass A univ = 254)
    (t : (blank L).card = 4) (p : (once L).card = 23) (s : (∑ x, (L x).card) = 39) :
    11 ≤ gains A L := by
  obtain ⟨a,b⟩ := gain_bounds h
  rw [LowPairs.extra_support,t,p] at a
  rw [LowPairs.extra_support,t,p,s,m] at b
  by_cases small : (low A).card ≤ 10
  · have := few_fives h.thin m small
    omega
  omega

set_option synthInstance.maxSize 2048 in
theorem exclude {X : Point → Finset Point}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 254) (t : (blank L).card = 4)
    (s : (∑ x, (L x).card) = 39) : (once L).card ≠ 23 := by
  intro p
  let g := residual_of_layer ok
  have h := of_layer g ok
  have total := gain39 long ok g s
  rw [row_contacts] at total
  have full := full_group_contacts h (covers_blanks ok) (by omega)
  rw [t,p] at full
  have := lower h (g.mass_eq.trans m) t p s
  have := upper h t p s
  omega

end Erdos151.MarkSums.Low127
