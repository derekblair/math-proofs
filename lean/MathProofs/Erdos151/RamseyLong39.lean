import MathProofs.Erdos151.RamseySlopeNine

/-! At residual degree at least five the slope-nine vertex bound
can be made independent of the edge count. Every passing layer
with long rows needs at least 39 mark incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem min_five (h : Thin A univ 8) (x : Point) : 5 ≤ (neighborsIn A univ x).card := by
  have := (h.away (mem_univ x)).excludes ((active_inputs (V := Point)).eight29 _)
  have size := dual_size (G := A) (mem_univ x)
  rw [card_univ,Fintype.card_fin] at size
  omega

def surcharge (i d : ℕ) : ℕ :=
  if i = 4 then 3 else if i = 3 ∧ d = 6 then 1 else 0

def extraCost (A : SimpleGraph Point) (L : Point → Label) (x : Point) :=
  surcharge (L x).card (neighborsIn A univ x).card

theorem charged_table : ∀ i ≤ 6, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    70 + 9*zeroWt i + 2*surcharge i d + copies i * i + 7*d ≤
      9*copies i + d*charge i + 14*i := by decide +kernel

theorem charged_fee (h : Rows A L) :
    2380 + 9*(blank L).card + 2*(∑ x, extraCost A L x) +
        (∑ x, copies (L x).card * (L x).card) + 7*mass A univ ≤
      9*(∑ x, copies (L x).card) + fees A L + 14*(∑ x, (L x).card) := by
  have each (x : Point) (_ : x ∈ univ) :
      70 + 9*zeroWt (L x).card + 2*extraCost A L x + copies (L x).card * (L x).card +
          7*(neighborsIn A univ x).card ≤
        9*copies (L x).card + (neighborsIn A univ x).card * charge (L x).card +
          14*(L x).card :=
    charged_table _ (by simpa using card_le_univ (L x)) _ (h.thin.deg (mem_univ _))
      (min_five h.thin x) (h.degree x)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at total
  unfold fees mass
  omega

theorem uniform_table : ∀ i ≤ 6, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    70 + 9*zeroWt i + copies i * i + 7*d ≤ 9*copies i + d*charge i + 14*i := by
  intro i hi d hd lo top
  have := charged_table i hi d hd lo top
  omega

theorem uniform_fee (h : Rows A L) :
    2380 + 9*(blank L).card + (∑ x, copies (L x).card * (L x).card) + 7*mass A univ ≤
      9*(∑ x, copies (L x).card) + fees A L + 14*(∑ x, (L x).card) := by
  have := charged_fee h
  omega

theorem shortfall : ∀ t ≤ 8, 3 ≤ t → ∀ s ≤ 38,
    56*s + min (t^2) (4*t) + (s+t-34)^2 < 4*(520+9*t) := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem long39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) : 39 ≤ ∑ x, (L x).card := by
  by_contra! few
  let g := residual_of_layer ok
  have h := of_layer g ok
  obtain ⟨low,cap⟩ := h.singleton_count
  have upper := h.blanks.excludes (ramsey_four _)
  have gap := shortfall (blank L).card (by omega) (by omega) (∑ x, (L x).card) (by omega)
  have blanks := weighted_bound h.thin.tf (fun x => zeroWt (L x).card)
  have many := weighted_bound h.thin.tf (fun x => extra (L x).card)
  rw [empty_weight] at blanks
  rw [extra_weight] at many
  have first := edge_bound h
  have second := contact_bound h (covers_blanks ok)
  have lines := sum_nine ok g long (by omega)
  have fee := uniform_fee h
  omega

end Erdos151.MarkSums
