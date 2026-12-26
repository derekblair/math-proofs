import SharpKLOutwardTerminal

namespace SharpKL
open Real Set MeasureTheory SharpKL.Cover

def atomRootM25618 (A : ℕ) : ℕ := 2*rootRat18 A (256*tiltScale17)
def deltaRootM25618 : ℕ := 2*rootRat18 1 256

theorem atomRootM25618_sound {a B : ℝ} {A : ℕ} (ha : 0≤a) (hB : 256≤B)
    (h : a*B≤(A:ℝ)/(tiltScale17:ℝ)) :
    2*sqrt a≤(atomRootM25618 A:ℝ)/(capScale18:ℝ) := by
  have hR : a≤(A:ℝ)/((256*tiltScale17:ℕ):ℝ) := by
    push_cast
    have ha' := (mul_le_mul_of_nonneg_left hB ha).trans h
    apply (le_div_iff₀ (by norm_num [tiltScale17])).2
    norm_num [tiltScale17] at ha' ⊢
    linarith only [ha']
  have hS := mul_le_mul_of_nonneg_left (rootRat18_sound (by decide) ha hR) (by norm_num : (0:ℝ)≤2)
  unfold atomRootM25618
  push_cast
  convert hS using 1 <;> ring

theorem deltaRootM25618_sound {B : ℝ} (hB : 256≤B) :
    2*sqrt (1/B)≤(deltaRootM25618:ℝ)/(capScale18:ℝ) := by
  have hP : 0<B := by linarith only [hB]
  have hR : 1/B≤(1:ℝ)/256 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB
  have hS := mul_le_mul_of_nonneg_left
    (rootRat18_sound (U:=1) (V:=256) (z:=1/B) (by decide) (by positivity) (by exact_mod_cast hR))
    (by norm_num : (0:ℝ)≤2)
  unfold deltaRootM25618
  push_cast
  convert hS using 1 <;> ring


def lateDelta18M256 (N K : ℕ) : ℕ := ceilDiv (2*capScale18*N) (256*K)

private theorem lateDelta18M256_sound {B : ℝ} {N K : ℕ} (hB : 256≤B) (hN : 0<N) (hK : 0<K) :
    2*(1/B)/sqrt (((K:ℝ)/(N:ℝ))^2) ≤ (lateDelta18M256 N K:ℝ)/(capScale18:ℝ) := by
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hKR : (0:ℝ)<K := by exact_mod_cast hK
  have hBP : 0<B := by linarith only [hB]
  have hS : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hh : 2*sqrt (1/B)≥0 := by positivity
  rw [sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ = (2*(N:ℝ))/(B*(K:ℝ)) := by field_simp [hBP.ne',hNR.ne',hKR.ne']
    _ ≤ (2*(N:ℝ))/(256*(K:ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hB hKR.le
    _ ≤ _ := by
      have hN0 := le_ceilDiv_mul (2*capScale18*N) (256*K) (by positivity)
      have hn : (2:ℝ)*(capScale18:ℝ)*(N:ℝ) ≤ ((lateDelta18M256 N K):ℝ)*(256*(K:ℝ)) := by
        unfold lateDelta18M256
        exact_mod_cast hN0
      apply (div_le_div_iff₀ (by positivity) hS).2
      linarith only [hn]

def outwardGlobalNumerM256 (P Q N : ℕ) : ℕ :=
    deltaRootM25618*varNumer (jacWeightRat18 P Q (N^2) (N^2)) kernelPeak18

def outwardSplitNumerM256 (P₀ P₁ Q A₀ N K : ℕ) : ℕ :=
    deltaRootM25618*varNumer (jacWeightRat18 P₁ Q (K^2) (N^2)) (tailNode18 P₀ Q A₀ (K^2) (N^2)) +
      lateDelta18M256 N K*varNumer (jacWeightRat18 P₁ Q (N^2) (N^2)) kernelPeak18

def outwardMeshNumerM256 (P₀ P₁ Q A₀ N K : ℕ) : ℕ :=
    min (outwardGlobalNumerM256 P₁ Q N) (outwardSplitNumerM256 P₀ P₁ Q A₀ N K)

def outwardTerminalNumerM256 (P₀ P₁ Q A₀ A₁ N K : ℕ) : ℕ :=
    mainRoot18 A₁*(2*capScale18*outwardIntegralInt P₀ P₁ Q A₀ A₁ N +
        N*outwardMeshNumerM256 P₀ P₁ Q A₀ N K) +
      atomRootM25618 A₁*tailNode18 P₀ Q A₀ 0 (N^2)*N*capScale18^2

private theorem scale_product13 {u v : ℝ} {U V : ℕ}
    (hu : u≤(U:ℝ)/(capScale18:ℝ)) (hv : v≤(V:ℝ)/(capScale18:ℝ)^2) (hv0 : 0≤v) :
    u*v≤((U*V:ℕ):ℝ)/(capScale18:ℝ)^3 := by
  have hm := mul_le_mul hu hv hv0 (by positivity)
  apply hm.trans_eq
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
theorem outwardTerminalNumerM256_sound {P₀ P₁ Q A₀ A₁ N K n : ℕ} {p a : ℝ}
    (hP₀ : P₀<Q) (hP₁ : P₁<Q) (hN : 0<N) (hK₀ : 0<K) (hK : K≤N)
    (hSize : Q*N^2≤2^129) (hQSize : Q≤2^129)
    (hn : 0<n) (hp : 0<p) (hp' : p≤1/2) (ha : 0≤a) (hB : 256≤(n:ℝ)*p)
    (hP : p∈Icc ((P₀:ℝ)/(Q:ℝ)) ((P₁:ℝ)/(Q:ℝ)))
    (hτ : (a*(n:ℝ))*p∈Icc ((A₀:ℝ)/(tiltScale17:ℝ)) ((A₁:ℝ)/(tiltScale17:ℝ))) :
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤
      (outwardTerminalNumerM256 P₀ P₁ Q A₀ A₁ N K:ℝ)/((N:ℝ)*(capScale18:ℝ)^4) := by
  let B := (n:ℝ)*p
  let σ := a*(n:ℝ)
  let Y := ((K:ℝ)/(N:ℝ))^2
  let S : ℝ := capScale18
  let w := jacWeight p
  let J := ∫ t in (0:ℝ)..1, outwardG p σ (t^2)*w (t^2)
  let I := outwardIntegralInt P₀ P₁ Q A₀ A₁ N
  let H := outwardMeshNumerM256 P₀ P₁ Q A₀ N K
  let A := atomRootM25618 A₁
  let R := mainRoot18 A₁
  let T := tailNode18 P₀ Q A₀ 0 (N^2)
  have hS : 0<S := by dsimp [S]; norm_num [capScale18]
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  have hKR : (0:ℝ)<K := by exact_mod_cast hK₀
  have hQR : (0:ℝ)<Q := by exact_mod_cast (Nat.zero_lt_of_lt hP₁)
  have hN2 : 0<N^2 := Nat.pow_pos hN
  have hN2R : (0:ℝ) < ((N^2:ℕ):ℝ) := by exact_mod_cast hN2
  have hP0R : 0≤(P₀:ℝ)/(Q:ℝ) := by positivity
  have hP1R : (P₁:ℝ)/(Q:ℝ)<1 := (div_lt_one hQR).2 (by exact_mod_cast hP₁)
  have hp1 : p<1 := by linarith only [hp']
  have hY : Y∈Icc (0:ℝ) 1 := by
    dsimp [Y]
    refine ⟨sq_nonneg _,?_⟩
    have hx : (K:ℝ)/(N:ℝ)≤1 := (div_le_one hNR).2 (by exact_mod_cast hK)
    simpa using pow_le_pow_left₀ (by positivity : 0≤(K:ℝ)/(N:ℝ)) hx 2
  have hYp : 0<Y := by dsimp [Y]; positivity
  have hYN : Y=((K^2:ℕ):ℝ)/((N^2:ℕ):ℝ) := by dsimp [Y]; simp [div_pow]
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hTauEq : σ*p=a*B := by dsimp [σ,B]; ring
  have hτb : a*B≤(A₁:ℝ)/(tiltScale17:ℝ) := hTauEq.ge.trans hτ.2
  have hRoot := mainRoot18_sound (show 0≤a*B by dsimp [B]; positivity) hτb
  have hRootEq : sqrt (2*(a*B)/π)=sqrt (2*a*B/π) := by congr 2; ring
  rw [hRootEq] at hRoot
  have hAtomRoot := atomRootM25618_sound ha hB hτb
  have hM := deltaRootM25618_sound hB
  have hJ : J≤(I:ℝ)/((N:ℝ)*S^2) :=
    outwardIntegralInt_sound hP₀ hP₁ hN hp hSize hQSize hP hτ
  have hTor (k : ℕ) (hk : k≤N^2) :
      tailKernel (outwardZ p σ ((k:ℝ)/((N^2:ℕ):ℝ)))≤
        (tailNode18 P₀ Q A₀ k (N^2):ℝ)/S := by
    have hy : (k:ℝ)/((N^2:ℕ):ℝ)∈Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one hN2R).2 (by exact_mod_cast hk)⟩
    apply tailNode18_sound hP₀ hk hN2 hSize hQSize
    have hb := outward_score_box hP0R hP1R hP hy.1 hy.2
      (show (k:ℝ)/((N^2:ℕ):ℝ)∈Icc ((k:ℝ)/((N^2:ℕ):ℝ)) ((k:ℝ)/((N^2:ℕ):ℝ)) from ⟨le_rfl,le_rfl⟩)
      (by positivity : 0≤(A₀:ℝ)/(tiltScale17:ℝ)) hτ
    rw [outwardZ_shape hp hp1 hy]
    have he : outwardShapeClosed p ((k:ℝ)/((N^2:ℕ):ℝ))=outwardShape p ((k:ℝ)/((N^2:ℕ):ℝ)) := by
      simp [outwardShapeClosed,hp.ne']
    rw [←he]
    exact hb.1
  have hT0 : tailKernel (outwardZ p σ 0)≤(T:ℝ)/S := by simpa [T] using hTor 0 (by omega)
  have hTY : tailKernel (outwardZ p σ Y)≤(tailNode18 P₀ Q A₀ (K^2) (N^2):ℝ)/S := by
    rw [hYN]
    exact hTor _ (Nat.pow_le_pow_left hK _)
  have hWgen (k : ℕ) (hk : k≤N^2) :
      w ((k:ℝ)/((N^2:ℕ):ℝ))≤(jacWeightRat18 P₁ Q k (N^2):ℝ)/S := by
    have hy : (k:ℝ)/((N^2:ℕ):ℝ)≤1 := (div_le_one hN2R).2 (by exact_mod_cast hk)
    exact (jacWeight_box hp.le hP.2 hP1R (by positivity) le_rfl hy).trans
      (jacWeightRat18_sound hP₁ hk hN2)
  have hW1 : w 1≤(jacWeightRat18 P₁ Q (N^2) (N^2):ℝ)/S := by
    have hh := hWgen (N^2) le_rfl
    rwa [div_self hN2R.ne'] at hh
  have hWY : w Y≤(jacWeightRat18 P₁ Q (K^2) (N^2):ℝ)/S := by
    rw [hYN]
    exact hWgen _ (Nat.pow_le_pow_left hK _)
  have hWlow1 : 1≤w 1 := jacWeight_ge_one hp.le hp1 h1
  have hWlowY : 1≤w Y := jacWeight_ge_one hp.le hp1 hY
  have hV := varNumer_sound hWlow1 hW1 (exp_pos (-1)).le kernelExpPeak18
  have hV0 : 0≤(2*w 1-1)*exp (-1) :=
    mul_nonneg (by linarith only [hWlow1]) (exp_pos _).le
  have hVY := varNumer_sound hWlowY hWY (tailKernel_nonneg (outwardZ p σ Y)) hTY
  have hVY0 : 0≤(2*w Y-1)*tailKernel (outwardZ p σ Y) :=
    mul_nonneg (by linarith only [hWlowY]) (tailKernel_nonneg _)
  have hGlo : (2*sqrt (1/B))*((2*w 1-1)*exp (-1))≤(outwardGlobalNumerM256 P₁ Q N:ℝ)/S^3 :=
    scale_product13 hM hV hV0
  have hL1 := scale_product13 hM hVY hVY0
  have hL2 := scale_product13 (lateDelta18M256_sound hB hN hK₀) hV hV0
  have hLoc : (2*sqrt (1/B))*((2*w Y-1)*tailKernel (outwardZ p σ Y))+
      (2*(1/B)/sqrt Y)*((2*w 1-1)*exp (-1))≤(outwardSplitNumerM256 P₀ P₁ Q A₀ N K:ℝ)/S^3 := by
    apply (add_le_add hL1 hL2).trans_eq
    unfold outwardSplitNumerM256
    push_cast
    ring
  have hMesh :
      min ((2*sqrt (1/B))*((2*w 1-1)*exp (-1)))
        ((2*sqrt (1/B))*((2*w Y-1)*tailKernel (outwardZ p σ Y))+
          (2*(1/B)/sqrt Y)*((2*w 1-1)*exp (-1)))≤(H:ℝ)/S^3 := by
    apply (min_le_min hGlo hLoc).trans_eq
    unfold H outwardMeshNumerM256
    rw [Nat.cast_min,min_div_div_right (by positivity)]
  have hBase := outward_lattice_to_continuum hn hp hp' ha hY hYp
  dsimp only at hBase
  have hSum := add_le_add (mul_le_mul_of_nonneg_left hJ (by norm_num : (0:ℝ)≤2)) hMesh
  have hAtom := mul_le_mul hAtomRoot hT0 (tailKernel_nonneg _) (div_nonneg (Nat.cast_nonneg A) hS.le)
  have he : 2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤
      (A:ℝ)/S*((T:ℝ)/S)+((R:ℝ)/S)*(2*((I:ℝ)/((N:ℝ)*S^2))+(H:ℝ)/S^3) := by
    refine hBase.trans ?_
    apply add_le_add hAtom
    apply (mul_le_mul_of_nonneg_left hSum (sqrt_nonneg (2*a*B/π))).trans
    apply mul_le_mul_of_nonneg_right hRoot
    exact add_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg I)
      (mul_nonneg hNR.le (sq_nonneg S)))) (div_nonneg (Nat.cast_nonneg H) (pow_nonneg hS.le _))
  apply he.trans_eq
  unfold outwardTerminalNumerM256
  push_cast
  change (A:ℝ)/S*((T:ℝ)/S)+((R:ℝ)/S)*(2*((I:ℝ)/((N:ℝ)*S^2))+(H:ℝ)/S^3) =
    ((R:ℝ)*(2*S*(I:ℝ)+(N:ℝ)*(H:ℝ))+(A:ℝ)*(T:ℝ)*(N:ℝ)*S^2)/((N:ℝ)*S^4)
  field_simp [hNR.ne',hS.ne'] <;> ring


#print axioms outwardTerminalNumerM256_sound
end SharpKL
