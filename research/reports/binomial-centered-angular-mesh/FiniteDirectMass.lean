
namespace AgrawalIV1
open Real
open scoped BigOperators

def finiteIntervalTermFn (N l u r i v : ℕ) (A : ℕ → ℕ) : ℕ :=
  (v-i)*max (A i) (A (v-1))*
    expFast40 (quickExpIndex (devExpIndex (rateScaled r) (finiteIntervalDev N l u i v)))

def finiteIntervalRowFn (N l u r : ℕ) (A : ℕ → ℕ) : ℕ :=
  let M := min N 1599+1
  clippedBlockFold M (finiteIntervalWidth l u) (fun i v => finiteIntervalTermFn N l u r i v A) M 0+65536

theorem finiteIntervalTerm_soundFn (L N l u r i v : ℕ) (A : ℕ → ℕ)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ ((A k):ℝ)/(2:ℝ)^40)
    (hlu : l ≤ u) (hu : 0 < u) (huN : u < 1024*N) (hi : i < v) (hv : v ≤ min N 1599 + 1) :
    ∑ k ∈ Finset.Ico i v,
      selfModeCap L k*exp (-rateLo r*countKL (N:ℝ) k (poissonIntervalFit l u k))
      ≤ (finiteIntervalTermFn N l u r i v A:ℝ)/(2:ℝ)^80 := by
  let b := (max (A i) (A (v-1)):ℝ)/(2:ℝ)^40
  let c := (expFast40 (quickExpIndex (devExpIndex (rateScaled r) (finiteIntervalDev N l u i v))):ℝ)/(2:ℝ)^40
  have hi' : i < min N 1599 + 1 := hi.trans_le hv
  have hv' : v - 1 < min N 1599 + 1 := by omega
  have hvN : v≤N+1 := hv.trans (Nat.succ_le_succ (min_le_left _ _))
  calc
    _ ≤ ∑ k ∈ Finset.Ico i v, b*c := by
      apply Finset.sum_le_sum
      intro k hk
      have hi := (Finset.mem_Ico.1 hk).1
      have hK := (Finset.mem_Ico.1 hk).2
      have hd := finiteIntervalDev_sound hlu hu huN hi hK hvN
      have hm : selfModeCap L k ≤ b := by
        apply (selfModeCap_block hi hK).trans
        apply max_le
        · exact (hA i hi').trans (div_le_div_of_nonneg_right
            (by exact_mod_cast (le_max_left (A i) (A (v-1)))) (by positivity))
        · exact (hA (v-1) hv').trans (div_le_div_of_nonneg_right
            (by exact_mod_cast (le_max_right (A i) (A (v-1)))) (by positivity))
      rw [rateLo_eq_scaled]
      exact mul_le_mul hm (quickExpUpper_sound _ _ hd) (exp_nonneg _) (by dsimp [b]; positivity)
    _ = _ := by
      rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
      unfold finiteIntervalTermFn b c
      push_cast
      ring

theorem finiteIntervalBox_le_rowFn (L N l u r : ℕ) (A : ℕ → ℕ)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ ((A k):ℝ)/(2:ℝ)^40)
    (hlu : l ≤ u) (hu : 0 < u) (huN : u < 1024*N) :
    finiteIntervalBox L N l u (rateLo r)+(1/2:ℝ)^64 ≤ (finiteIntervalRowFn N l u r A:ℝ)/(2:ℝ)^80 := by
  let M := min N 1599+1
  have H := clippedBlockFold_sound (width:=finiteIntervalWidth l u) (M:=M) (D:=(2:ℝ)^80)
    (by positivity) (fun i v hi hv => finiteIntervalTerm_soundFn L N l u r i v A hA hlu hu huN hi hv)
    M 0 (Nat.sub_le _ _)
  unfold finiteIntervalBox
  rw [Nat.Ico_zero_eq_range] at H
  have hb := add_le_add H (le_refl ((1/2:ℝ)^64))
  refine hb.trans_eq ?_
  unfold finiteIntervalRowFn
  dsimp [M]
  push_cast
  ring

#print axioms finiteIntervalBox_le_rowFn
end AgrawalIV1



namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

def finiteIntervalCheckFn (L N l u : ℕ) (A : ℕ → ℕ) : Bool :=
  decide ((finiteIntervalRowFn N l u 10 A:ℤ) ≤ tangentNumerator (39/64) (rateScaled 10)) &&
  decide ((finiteIntervalRowFn N l u 32 A:ℤ) ≤ min (tangentNumerator (39/64) (rateScaled 32))
    (tangentNumerator (29/32) (rateScaled 32))) &&
  decide ((finiteIntervalRowFn N l u 56 A:ℤ) ≤ tangentNumerator (29/32) (rateScaled 56))

theorem finiteIntervalCheck_soundFn {L N l u : ℕ} {A : ℕ → ℕ} {a : ℝ}
    (hcheck : finiteIntervalCheckFn L N l u A=true) (hlu : l≤u) (hu : 0<u) (huN : u<1024*N)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (A k:ℝ)/(2:ℝ)^40)
    (ha : 1/6≤a) (ha1 : a≤7/8) :
    finiteIntervalBox L N l u a+(1/2:ℝ)^64 ≤ rateBound a := by
  let f (z : ℝ) := finiteIntervalBox L N l u z+(1/2:ℝ)^64
  have hs (q : ℚ) (x y : ℝ) (hq : 0<q) (hxy : x<y) (hxa : x≤a) (hay : a≤y)
      (h0 : f x≤tangentLine (q:ℝ) x) (h1 : f y≤tangentLine (q:ℝ) y) :
      f a ≤ rateBound a := by
    unfold f finiteIntervalBox at *
    exact secant_tangent_guard _ _ _ _ _ _ _ _ (fun _ _ => selfModeCap_nonneg _ _)
      (by exact_mod_cast hq) hxy hxa hay (by linarith) h0 h1
  have step (r : ℕ) (b : ℚ)
      (hh : (finiteIntervalRowFn N l u r A:ℤ) ≤ tangentNumerator b (rateScaled r)) :
      f (rateLo r) ≤ tangentLine (b:ℝ) (rateLo r) := by
    have hh' : (finiteIntervalRowFn N l u r A:ℝ) ≤ (tangentNumerator b (rateScaled r):ℝ) := by
      exact_mod_cast hh
    exact (finiteIntervalBox_le_rowFn L N l u r A hA hlu hu huN).trans
      ((div_le_div_of_nonneg_right hh' (by positivity)).trans (tangentNumerator_sound b r))
  obtain ⟨h01,h2⟩ := Bool.and_eq_true_iff.1 hcheck
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.1 h01
  have ha0 := step 10 (39/64) (of_decide_eq_true h0)
  have ha1' : (finiteIntervalRowFn N l u 32 A:ℤ) ≤ min (tangentNumerator (39/64) (rateScaled 32))
      (tangentNumerator (29/32) (rateScaled 32)) := of_decide_eq_true h1
  have ha2 := step 56 (29/32) (of_decide_eq_true h2)
  by_cases h : a≤rateLo 32
  · exact hs (39/64) _ _ (by norm_num) (by norm_num [rateLo])
      (by norm_num [rateLo]; linarith) h ha0 (step 32 (39/64) (ha1'.trans (min_le_left _ _)))
  · exact hs (29/32) _ _ (by norm_num) (by norm_num [rateLo])
      (le_of_not_ge h) (by norm_num [rateLo]; linarith) (step 32 (29/32) (ha1'.trans (min_le_right _ _))) ha2

#print axioms finiteIntervalCheck_soundFn
end AgrawalIV1



namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

def finiteRouteCheckFn (L N : ℕ) (A : ℕ → ℕ) (l e : ℕ) : List ℕ → Bool
  | [] => decide (l=e)
  | u::xs => decide (l<u ∧ u≤finiteIntensityCap L N) &&
      finiteIntervalCheckFn L N l u A && finiteRouteCheckFn L N A u e xs

theorem finiteRoute_appendFn {L N : ℕ} {A : ℕ → ℕ} {l m e : ℕ} {xs ys : List ℕ}
    (hx : finiteRouteCheckFn L N A l m xs=true) (hy : finiteRouteCheckFn L N A m e ys=true) :
    finiteRouteCheckFn L N A l e (xs++ys)=true := by
  induction xs generalizing l with
  | nil =>
    have he : l=m := of_decide_eq_true hx
    subst l
    exact hy
  | cons u xs ih =>
    obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.1 hx
    change ((decide (l<u ∧ u≤finiteIntensityCap L N) && finiteIntervalCheckFn L N l u A) &&
      finiteRouteCheckFn L N A u e (xs++ys)) = true
    exact Bool.and_eq_true_iff.2 ⟨h₀,ih h₁⟩

theorem finiteRoute_findFn {L N l : ℕ} {A : ℕ → ℕ} {xs : List ℕ} {q : ℝ}
    (h : finiteRouteCheckFn L N A l (finiteIntensityCap L N) xs=true)
    (hl : (l:ℝ)/1024 < q) (hq : q ≤ (finiteIntensityCap L N:ℝ)/1024) :
    ∃ i u, i<u ∧ u≤finiteIntensityCap L N ∧ (i:ℝ)/1024≤q ∧ q≤(u:ℝ)/1024 ∧
      finiteIntervalCheckFn L N i u A=true := by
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

theorem finiteSlab_soundFn {L N n : ℕ} {A : ℕ → ℕ} {xs : List ℕ} {p a : ℝ}
    (hr : finiteRouteCheckFn L N A 0 (finiteIntensityCap L N) xs=true)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (A k:ℝ)/(2:ℝ)^40)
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
  obtain ⟨l,u,hg,huc,hl,hu,hcheck⟩ := finiteRoute_findFn hr (by simpa using mul_pos hnR hp) hq
  have hNpos : 0<N := hn.trans_le hN
  have hNl : u<1024*N := by omega
  have hNu : (u:ℝ)/1024<(N:ℝ) := (div_lt_iff₀ (by norm_num)).2
    (by exact_mod_cast (show u<N*1024 by omega))
  have hbase := binomial_middle_le_block hn hL hN hp (by linarith)
    (by linarith) hl hu hNu (by linarith : 0≤a) le_rfl ha (by linarith)
  exact hbase.trans (finiteIntervalCheck_soundFn hcheck hg.le (by omega) hNl hA ha ha₁)

#print axioms finiteSlab_soundFn
end AgrawalIV1



namespace AgrawalIV1

def finiteChoiceMass (L N : ℕ) : ℕ → ℕ :=
  if 128≤L then finiteStirlingMass L else
  let A := finiteMemoMass L N
  fun k => tableLookup A k

theorem finiteChoiceMass_sound (L N k : ℕ) (h : k < min N 1599 + 1) :
    selfModeCap L k ≤ (finiteChoiceMass L N k:ℝ)/(2:ℝ)^40 := by
  unfold finiteChoiceMass
  split
  · exact finiteStirlingMass_sound L k
  · exact finiteMemoMass_sound L N k h

end AgrawalIV1



namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

/-- Only sample-size coverage remains after the moment bound is proved
for each interval. The adjoining slab endpoints cannot omit a size. -/
def finiteSlabOKFn (L N : ℕ) : Prop :=
  ∃ xs : List ℕ, finiteRouteCheckFn L N (finiteChoiceMass L N) 0 (finiteIntensityCap L N) xs=true

theorem agrawal_IV1_sparse_finite_of_slabsFn {B : ℕ} {Ns : List ℕ}
    (hcover : finiteSlabEndpointsCheck 1 B Ns=true)
    (hslabs : ∀ L N, (L,N) ∈ finiteSlabPairs 1 Ns → finiteSlabOKFn L N)
    {n : ℕ} {p a : ℝ} (hn : 0<n) (hnB : n<B) (hp : 0<p) (hp₂ : p≤1/2)
    (hvar : (n:ℝ)*p*(1-p)≤400) (ha : 1/6≤a) (ha₁ : a≤7/8) :
    ∑ k ∈ Finset.range (n+1), countMass n p k *
      exp ((1-a)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p)) ≤ rateBound a := by
  obtain ⟨L,N,hm,hL,hLn,hnN⟩ := finiteSlabPairs_covers hcover hn hnB
  obtain ⟨xs,hr⟩ := hslabs L N hm
  exact finiteSlab_soundFn hr (finiteChoiceMass_sound L N) (by omega) hLn hnN hp hp₂ hvar ha ha₁

#print axioms agrawal_IV1_sparse_finite_of_slabsFn
end AgrawalIV1
