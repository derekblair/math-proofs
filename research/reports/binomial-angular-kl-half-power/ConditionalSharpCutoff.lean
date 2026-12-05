import SharpWholeComparison
import ExtremumKernel

namespace BinomialAngularKL
open Real

/-- A certificate for the actual angular integral closes the sharper
finite binomial inequality. The external global numerical certificate
is not assumed as an axiom in Lean; this theorem exposes it explicitly. -/
theorem agrawal_two_sided_sharp_if {n : ℕ} (hn : 0<n) {p x : ℝ}
    (hp : 0<p) (hp1 : p<1) (hx0 : 27/28≤x) (hx : x<1)
    (cert : sharpCoefficient ((1-x)*(n:ℝ)) p ≤ 10858/10000) :
    tiltedSum n p x ≤ 2/√(1-x)-1 := by
  have ha : 0<1-x := sub_pos.mpr hx
  have hs : 0<√(1-x) := sqrt_pos.2 ha
  have h := binomial_sharp_comparison hn hp hp1 hx
  calc
    _ ≤ 2+√π+(10858/10000)/√(1-x) :=
      h.trans (by linarith [div_le_div_of_nonneg_right cert hs.le])
    _ ≤ _ := BinomialTwoSided.improved_two_cutoff ha (by linarith) le_rfl

#print axioms agrawal_two_sided_sharp_if
end BinomialAngularKL
