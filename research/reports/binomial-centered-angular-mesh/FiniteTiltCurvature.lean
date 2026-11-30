
namespace AgrawalIV1
open Real Filter Set
open scoped Topology BigOperators

noncomputable def fitSlope (N k q : ℝ) : ℝ := -k/q+(N-k)/(N-q)
noncomputable def fitAccel (N k q : ℝ) : ℝ := k/q^2+(N-k)/(N-q)^2
noncomputable def tiltFitTerm (N k m a q : ℝ) : ℝ := m*exp (-a*countKL N k q)

theorem tiltFitTerm_hasDerivAt {N k m a q : ℝ} (hq : 0<q) (hN : q<N) :
    HasDerivAt (tiltFitTerm N k m a) (-a*fitSlope N k q*tiltFitTerm N k m a q) q := by
  have H := (((countKL_hasDerivAt_fit (k:=k) hq hN).const_mul (-a)).exp.const_mul m)
  convert H using 1
  · rfl
  · unfold fitSlope tiltFitTerm
    ring

theorem tiltFitTerm_slope_hasDerivAt {N k m a q : ℝ} (hq : 0<q) (hN : q<N) :
    HasDerivAt (fun t => -a*fitSlope N k t*tiltFitTerm N k m a t)
      ((a^2*(fitSlope N k q)^2-a*fitAccel N k q)*tiltFitTerm N k m a q) q := by
  have H : HasDerivAt (fitSlope N k) (fitAccel N k q) q := countKL_fit_deriv2 hq hN
  have J := (H.const_mul (-a)).mul (tiltFitTerm_hasDerivAt (k:=k) (m:=m) (a:=a) hq hN)
  convert J using 1
  ring

theorem curvature_implies_convex {A B l u C : ℝ} {f f₁ f₂ : ℝ → ℝ}
    (hA : A<l) (hB : u<B)
    (h₁ : ∀ q ∈ Ioo A B, HasDerivAt f (f₁ q) q)
    (h₂ : ∀ q ∈ Ioo A B, HasDerivAt f₁ (f₂ q) q)
    (hC : ∀ q ∈ Icc l u, -C≤f₂ q) :
    ConvexOn ℝ (Icc l u) (fun q => f q+C*q^2/2) := by
  let g := fun q => f q+C*q^2/2
  have hE : ∀ q ∈ Icc l u, q ∈ Ioo A B := by
    intro q h
    exact ⟨hA.trans_le h.1,h.2.trans_lt hB⟩
  have hg₁ (q : ℝ) (hq : q ∈ Ioo A B) :
      HasDerivAt g (f₁ q+C*q) q := by
    have J := (h₁ q hq).add (((hasDerivAt_id q).pow 2).const_mul (C/2))
    convert J using 1
    · funext t
      dsimp [g]
      ring
    · simp
      ring
  have hg₂ (q : ℝ) (hq : q ∈ Ioo A B) :
      HasDerivAt (deriv g) (f₂ q+C) q := by
    have J := (h₂ q hq).add ((hasDerivAt_id q).const_mul C)
    have K : HasDerivAt (fun t => f₁ t+C*t) (f₂ q+C) q := by
      convert J using 1
      · funext t; rfl
      · simp
    apply K.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with t ht
    exact (hg₁ t ht).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Icc l u)
  · intro q hq
    exact (hg₁ q (hE q hq)).differentiableAt.differentiableWithinAt
  · intro q hq
    exact (hg₂ q (hE q hq)).differentiableAt.differentiableWithinAt
  · intro q hq
    change 0 ≤ deriv (deriv g) q
    rw [(hg₂ q (hE q hq)).deriv]
    linarith [hC q hq]

#print axioms tiltFitTerm_slope_hasDerivAt
#print axioms curvature_implies_convex
end AgrawalIV1
