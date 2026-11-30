
namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

def finiteIntensityCap (L N : ℕ) : ℕ :=
  min (N * 512) (min (800*1024)
    (400*1024 + ceilDivNat (640000*1024) L))

private theorem finite_intensity_le_cap {L N n : ℕ} {p : ℝ}
    (hLpos : 0<L) (hL : L ≤ n) (hH : n ≤ N) (hp : 0 < p) (hp₂ : p ≤ 1/2)
    (hvar : (n:ℝ)*p*(1-p) ≤ 400) :
    (n:ℝ)*p ≤ (finiteIntensityCap L N:ℝ)/1024 := by
  have hL₀ : 0 < (L:ℝ) := by exact_mod_cast hLpos
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le hL₀ (by exact_mod_cast hL)
  have hH' : (n:ℝ)≤N := by exact_mod_cast hH
  have hL' : (L:ℝ)≤n := by exact_mod_cast hL
  have hhalf : (n:ℝ)*p ≤ (n:ℝ)/2 := by
    have := mul_le_mul_of_nonneg_left hp₂ hn.le
    linarith
  have hv : (n:ℝ)*p*(1-(n:ℝ)*p/(n:ℝ)) ≤ 400 := by
    rw [show (n:ℝ)*p/(n:ℝ)=p by field_simp [hn.ne']]
    exact hvar
  obtain ⟨h800,hex⟩ := sparse_intensity_caps hn (mul_nonneg hn.le hp.le) hhalf hv
  have hceil := le_ceilDivNat_mul (640000*1024) L (hLpos)
  have hceil' : (640000*1024:ℝ) ≤
      (ceilDivNat (640000*1024) L:ℝ)*(L:ℝ) := by exact_mod_cast hceil
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤640000) hL₀ hL'
  have hd' : 640000/(L:ℝ) ≤
      (ceilDivNat (640000*1024) L:ℝ)/1024 := by
    apply (div_le_div_iff₀ hL₀ (by norm_num)).2
    exact hceil'
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).2
  unfold finiteIntensityCap
  push_cast
  apply le_min (by nlinarith)
  apply le_min (by linarith)
  linarith


def finiteRouteCheck (L N : ℕ) (A : Array ℕ) (l e : ℕ) : List ℕ → Bool
  | [] => decide (l=e)
  | u::xs => decide (l<u ∧ u≤finiteIntensityCap L N) &&
      finiteIntervalCheck L N l u A && finiteRouteCheck L N A u e xs

theorem finiteRoute_append {L N : ℕ} {A : Array ℕ} {l m e : ℕ} {xs ys : List ℕ}
    (hx : finiteRouteCheck L N A l m xs=true) (hy : finiteRouteCheck L N A m e ys=true) :
    finiteRouteCheck L N A l e (xs++ys)=true := by
  induction xs generalizing l with
  | nil =>
    have he : l=m := of_decide_eq_true hx
    subst l
    exact hy
  | cons u xs ih =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.1 hx
    change ((decide (l<u ∧ u≤finiteIntensityCap L N) && finiteIntervalCheck L N l u A) &&
      finiteRouteCheck L N A u e (xs++ys)) = true
    exact Bool.and_eq_true_iff.2 ⟨h₀,ih h₁⟩

theorem finiteRoute_find {L N l : ℕ} {A : Array ℕ} {xs : List ℕ} {q : ℝ}
    (h : finiteRouteCheck L N A l (finiteIntensityCap L N) xs=true)
    (hl : (l:ℝ)/1024 < q) (hq : q ≤ (finiteIntensityCap L N:ℝ)/1024) :
    ∃ i u, i<u ∧ u≤finiteIntensityCap L N ∧ (i:ℝ)/1024≤q ∧ q≤(u:ℝ)/1024 ∧
      finiteIntervalCheck L N i u A=true := by
  induction xs generalizing l with
  | nil =>
    have he : l=finiteIntensityCap L N := of_decide_eq_true h
    subst l
    linarith
  | cons u xs ih =>
    obtain ⟨h01,hr⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.1 h01
    have hv : l<u ∧ u≤finiteIntensityCap L N := of_decide_eq_true hg
    by_cases hu : q≤(u:ℝ)/1024
    · exact ⟨l,u,hv.1,hv.2,hl.le,hu,hc⟩
    · exact ih hr (lt_of_not_ge hu)

theorem finiteSlab_sound {L N n : ℕ} {A : Array ℕ} {xs : List ℕ} {p a : ℝ}
    (hr : finiteRouteCheck L N A 0 (finiteIntensityCap L N) xs=true)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (tableLookup A k:ℝ)/(2:ℝ)^40)
    (hLpos : 0<L) (hL : L≤n) (hN : n≤N) (hp : 0<p) (hp₂ : p≤1/2)
    (hvar : (n:ℝ)*p*(1-p)≤400) (ha : 1/6≤a) (ha₁ : a≤7/8) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  have hn : 0<n := hLpos.trans_le hL
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hq := finite_intensity_le_cap hLpos hL hN hp hp₂ hvar
  have hcap : finiteIntensityCap L N ≤ N*512 := min_le_left _ _
  have h800 : finiteIntensityCap L N ≤ 800*1024 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h800R : (finiteIntensityCap L N:ℝ) ≤ 800*1024 := by exact_mod_cast h800
  obtain ⟨l,u,hg,huc,hl,hu,hcheck⟩ := finiteRoute_find hr (by simpa using mul_pos hnR hp) hq
  have hNpos : 0<N := hn.trans_le hN
  have hNl : u<1024*N := by omega
  have hNu : (u:ℝ)/1024<(N:ℝ) := (div_lt_iff₀ (by norm_num)).2
    (by exact_mod_cast (show u<N*1024 by omega))
  have hbase := binomial_middle_le_block hn hL hN hp (by linarith)
    (by linarith) hl hu hNu (by linarith : 0≤a) le_rfl ha (by linarith)
  exact hbase.trans (finiteIntervalCheck_sound hcheck hg.le (by omega) hNl hA ha ha₁)

#print axioms finiteSlab_sound
end AgrawalIV1
