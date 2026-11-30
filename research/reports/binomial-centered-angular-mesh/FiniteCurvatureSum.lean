
namespace AgrawalIV1
open Real Set
open scoped BigOperators

private theorem fitAccel_bound {N k q l : ℝ} (hN : 0<N) (hk : 0≤k) (hkn : k≤N)
    (hl : 0<l) (hlq : l≤q) (hq : q≤N/2) :
    fitAccel N k q ≤ k/l^2+4/N := by
  have hD : 0<N-q := by linarith
  have hN2 : 0<N/2 := by positivity
  have h₀ : k/q^2 ≤ k/l^2 :=
    div_le_div_of_nonneg_left hk (pow_pos hl _) (pow_le_pow_left₀ hl.le hlq _)
  have h₁ : (N-k)/(N-q)^2 ≤ N/(N/2)^2 := by
    refine (div_le_div_of_nonneg_right (show N-k ≤ N by linarith) (sq_nonneg (N-q))).trans ?_
    exact div_le_div_of_nonneg_left hN.le (pow_pos hN2 _) (pow_le_pow_left₀ hN2.le (by linarith) _)
  have hE : N/(N/2)^2=4/N := by field_simp [hN.ne'] <;> norm_num
  rw [hE] at h₁
  exact add_le_add h₀ h₁

theorem finite_curvature_chord {N l u q a U₀ U₁ T : ℝ} (S : Finset ℕ) (m : ℕ → ℝ)
    (hN : 0<N) (hll : 0<l) (hlu : l<u) (hu : u≤N/2) (hlq : l≤q) (hqu : q≤u)
    (ha : 0≤a) (hU₀ : 0≤U₀) (hU₁ : 0≤U₁)
    (hkn : ∀ k ∈ S, (k:ℝ)≤N) (hm : ∀ k ∈ S, 0 ≤ m k)
    (hM₀ : ∀ x ∈ Icc l u, (∑ k ∈ S, tiltFitTerm N k (m k) a x)≤U₀)
    (hM₁ : ∀ x ∈ Icc l u, (∑ k ∈ S, (k:ℝ)*tiltFitTerm N k (m k) a x)≤U₁)
    (hL : (∑ k ∈ S, tiltFitTerm N k (m k) a l)≤T)
    (hR : (∑ k ∈ S, tiltFitTerm N k (m k) a u)≤T) :
    (∑ k ∈ S, tiltFitTerm N k (m k) a q) ≤
      T+a*(U₁/l^2+4*U₀/N)*(u-l)^2/8 := by
  let F := fun x => ∑ k ∈ S, tiltFitTerm N k (m k) a x
  let F₁ := fun x => ∑ k ∈ S, (-a)*fitSlope N k x*tiltFitTerm N k (m k) a x
  let F₂ := fun x => ∑ k ∈ S, (a^2*(fitSlope N k x)^2-a*fitAccel N k x)*tiltFitTerm N k (m k) a x
  let C := a*(U₁/l^2+4*U₀/N)
  have hC : 0≤C := by dsimp [C]; positivity
  have huN : u<N := by linarith

  have d₁ (x : ℝ) (hx : x ∈ Ioo (0:ℝ) N) : HasDerivAt F (F₁ x) x := by
    have J := HasDerivAt.sum (u:=S) (fun k _ => tiltFitTerm_hasDerivAt (k:=(k:ℝ)) (m:=m k) (a:=a) hx.1 hx.2)
    have he : (∑ k ∈ S, tiltFitTerm N (k:ℝ) (m k) a) = F := by
      funext t
      simp [F,Finset.sum_apply]
    rwa [he] at J
  have d₂ (x : ℝ) (hx : x ∈ Ioo (0:ℝ) N) : HasDerivAt F₁ (F₂ x) x := by
    have J := HasDerivAt.sum (u:=S) (fun k _ => tiltFitTerm_slope_hasDerivAt (k:=(k:ℝ)) (m:=m k) (a:=a) hx.1 hx.2)
    have he : (∑ k ∈ S, (fun t => -a*fitSlope N (k:ℝ) t*tiltFitTerm N (k:ℝ) (m k) a t)) = F₁ := by
      funext t
      simp [F₁,Finset.sum_apply]
    rwa [he] at J
  have hc (x : ℝ) (hx : x ∈ Icc l u) : -C≤F₂ x := by
    let G (k : ℕ) := tiltFitTerm N k (m k) a x
    have hG k (hk : k∈S) : 0≤G k := mul_nonneg (hm k hk) (exp_nonneg _)
    have huX : x≤N/2 := hx.2.trans hu
    have hpt : (∑ k ∈ S, (-a)*((k:ℝ)/l^2+4/N)*G k)≤F₂ x := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (hG k hk)
      have hD := fitAccel_bound hN (Nat.cast_nonneg k) (hkn k hk) hll hx.1 huX
      have haD := mul_le_mul_of_nonneg_left hD ha
      have hs : 0≤a^2*(fitSlope N k x)^2 := by positivity
      linarith only [haD,hs]
    refine le_trans ?_ hpt
    have hscale₁ := div_le_div_of_nonneg_right (hM₁ x hx) (sq_nonneg l)
    have hscale₀ := mul_le_mul_of_nonneg_left (hM₀ x hx) (show 0≤4/N by positivity)
    have hsum : (∑ k ∈ S, ((k:ℝ)/l^2+4/N)*G k) ≤ U₁/l^2+4*U₀/N := by
      calc
        _ = (∑ k ∈ S, (k:ℝ)*G k)/l^2+(4/N)*(∑ k ∈ S, G k) := by
          rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ ≤ U₁/l^2+(4/N)*U₀ := add_le_add hscale₁ hscale₀
        _ = _ := by ring
    have HH := mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr ha)
    rw [Finset.mul_sum] at HH
    unfold C
    convert HH using 1
    · ring
    · apply Finset.sum_congr rfl
      intro k hk
      ring
  exact curvature_chord_bound hlu hlq hqu hC
    (curvature_implies_convex hll huN d₁ d₂ hc) hL hR

#print axioms finite_curvature_chord
end AgrawalIV1
