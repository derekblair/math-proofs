import Mathlib

namespace BinomialAngularKL

open Real

noncomputable def binMass (p : ℝ) (k l : ℕ) : ℝ :=
  ((k+l).choose k : ℝ)*p^k*(1-p)^l

noncomputable def bernKL (q p : ℝ) : ℝ :=
  q*log (q/p)+(1-q)*log ((1-q)/(1-p))

noncomputable def countMass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ := binMass p k (n-k)

theorem countMass_nonneg (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ countMass n p k := by
  unfold countMass binMass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp₁) _)


end BinomialAngularKL

namespace AgrawalIV1
open Real BigOperators BinomialAngularKL
def signedScale : ℕ := 2^56
noncomputable def normalBinomialTerm (n : ℕ) (p b : ℝ) (k : ℕ) : ℝ :=
  countMass n p k * exp ((1-b)*((n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p))

def signedTickCover (first last : ℕ) : List (ℕ×ℕ) → Prop
  | [] => first=last
  | (l,r)::xs => first=l ∧ l< r ∧ r≤ last ∧ signedTickCover r last xs

instance signedTickCoverDecidable (first last : ℕ) (xs : List (ℕ×ℕ)) :
    Decidable (signedTickCover first last xs) := by
  induction xs generalizing first with
  | nil => unfold signedTickCover; infer_instance
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    unfold signedTickCover
    have := ih r
    infer_instance

set_option maxRecDepth 8192 in
theorem signedTickCover_exists {first last : ℕ} {xs : List (ℕ×ℕ)} {q : ℝ}
    (hfirst : first< last) (h : signedTickCover first last xs)
    (hq₀ : (first:ℝ)/1024≤ q) (hq₁ : q≤(last:ℝ)/1024) :
    ∃ a∈xs, (a.1:ℝ)/1024≤ q ∧ q≤(a.2:ℝ)/1024 := by
  induction xs generalizing first with
  | nil =>
    have he : first=last := h
    omega
  | cons x xs ih =>
    obtain ⟨l,r⟩ := x
    change first=l ∧ l<r ∧ r≤last ∧ signedTickCover r last xs at h
    obtain ⟨he,hlr,hr,hxs⟩ := h
    subst first
    by_cases hq : q≤(r:ℝ)/1024
    · exact ⟨(l,r),by simp,hq₀,hq⟩
    · have hR : (r:ℝ)/1024 < q := lt_of_not_ge hq
      have hr' : r< last := by
        by_contra! HH
        have E : r=last := by omega
        rw [E] at hR
        exact not_lt_of_ge hq₁ hR
      obtain ⟨a,ha,hla,hra⟩ := ih hr' hxs hR.le
      exact ⟨a,List.mem_cons_of_mem _ ha,hla,hra⟩

#print axioms signedTickCover_exists
end AgrawalIV1

namespace AgrawalIV1
def signedCachedRates : List (ℕ×ℕ×ℕ) :=
  [(1,169,718782132905921217),(1,144,651158862889954214),(1,100,528911106752659445),(1,64,411980578117038141),(1,49,356502868845333663),(1,36,295555433929173800),(1,25,234337770203222534),(1,16,176061509826096070),(1,12,146294805359415157),(1,9,117205723432173746),(1,6,84678231394550156),(1,4,58121150610913626),(3,8,36617064307186627),(1,2,24249674332444459),(5,8,15567998711898010),(3,4,9080114805310222),(7,8,3752999689475413)]


end AgrawalIV1

namespace AgrawalIV1
open Real

/-- Dyadic Poisson cap converted back to a binomial-rate budget. -/
noncomputable def signedTiltBudget (b : ℕ) : ℝ :=
  max (1/16) (6*(b:ℝ)/(5*(signedScale:ℝ)))

theorem signedTiltBudget_floor (b : ℕ) : (1:ℝ)/16  ≤  signedTiltBudget b :=
  le_max_left _ _

theorem signedTiltBudget_recover (b : ℕ) :
    (b:ℝ)/signedScale  ≤  (5/6)*signedTiltBudget b := by
  have h := le_max_right ((1:ℝ)/16) (6*(b:ℝ)/(5*(signedScale:ℝ)))
  unfold signedTiltBudget
  calc
    (b:ℝ)/signedScale = (5/6)*(6*(b:ℝ)/(5*(signedScale:ℝ))) := by
      have hF : (signedScale:ℝ) ≠ 0 := by norm_num [signedScale]
      field_simp [hF] <;> ring
    _  ≤  _ := mul_le_mul_of_nonneg_left h (by norm_num)

noncomputable def signedTiltTangent (t a : ℝ) : ℝ :=
  3/(2*t)-1-a/(2*t^3)

theorem signedTiltTangent_le {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    signedTiltTangent t a  ≤  1/sqrt a-1 := by
  let u := sqrt a
  have hU : u^2=a := Real.sq_sqrt ha.le
  have hu : 0 < u := Real.sqrt_pos.2 ha
  change signedTiltTangent t a  ≤  1/u-1
  rw [← hU]
  have Eq : 1/u-1-signedTiltTangent t (u^2) =
      (u-t)^2*(u+2*t)/(2*t^3*u) := by
    unfold signedTiltTangent
    field_simp [ne_of_gt hu,ne_of_gt ht]
    <;> ring
  have hp : 0 ≤ (u-t)^2*(u+2*t)/(2*t^3*u) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)
  linarith only [Eq,hp]

def signedTiltGuard (m r s b : ℕ) : Prop :=
  let V := 2*s*m^3
  let H := r*4096^3
  let L := 3*4096*s*m^2
  (0 < m) ∧ (0 < s) ∧
    17*V+16*H  ≤  16*L ∧
    (5*signedScale+6*b)*V+5*signedScale*H  ≤  5*signedScale*L

theorem signedTiltGuard_sound {m r s b : ℕ} (h : signedTiltGuard m r s b) :
    signedTiltBudget b  ≤  signedTiltTangent ((m:ℝ)/4096) ((r:ℝ)/s) := by
  obtain ⟨hm,hs,h1,h2⟩ := h
  let V : ℝ := 2*(s:ℝ)*(m:ℝ)^3
  let H : ℝ := (r:ℝ)*4096^3
  let L : ℝ := 3*4096*(s:ℝ)*(m:ℝ)^2
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hF : 0  <  (signedScale:ℝ) := by norm_num [signedScale]
  have hV : 0 < V := by dsimp [V]; positivity
  have h1R : 17*V+16*H ≤ 16*L := by
    dsimp [V,H,L]
    exact_mod_cast h1
  have h2R : (5*(signedScale:ℝ)+6*(b:ℝ))*V+5*(signedScale:ℝ)*H ≤ 5*(signedScale:ℝ)*L := by
    dsimp [V,H,L]
    exact_mod_cast h2
  have E : signedTiltTangent ((m:ℝ)/4096) ((r:ℝ)/s) = (L-V-H)/V := by
    unfold signedTiltTangent
    dsimp [V,H,L]
    field_simp [ne_of_gt hmR,ne_of_gt hsR]
    <;> ring
  rw [E]
  unfold signedTiltBudget
  apply max_le
  · apply (le_div_iff₀ hV).2
    linarith only [h1R]
  · apply (div_le_div_iff₀ (show 0 < (5:ℝ)*signedScale by positivity) hV).2
    nlinarith only [h2R]

#print axioms signedTiltBudget_recover
#print axioms signedTiltTangent_le
#print axioms signedTiltGuard_sound
end AgrawalIV1

namespace AgrawalIV1
def signedTiltPivots : List (ℕ×(ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ)) := [
(328,(1,169,718782132905921217),(1,144,651158862889954214)),
(377,(1,144,651158862889954214),(1,100,528911106752659445)),
(463,(1,100,528911106752659445),(1,64,411980578117038141)),
(549,(1,64,411980578117038141),(1,49,356502868845333663)),
(635,(1,49,356502868845333663),(1,36,295555433929173800)),
(754,(1,36,295555433929173800),(1,25,234337770203222534)),
(927,(1,25,234337770203222534),(1,16,176061509826096070)),
(1106,(1,16,176061509826096070),(1,12,146294805359415157)),
(1277,(1,12,146294805359415157),(1,9,117205723432173746)),
(1526,(1,9,117205723432173746),(1,6,84678231394550156)),
(1869,(1,6,84678231394550156),(1,4,58121150610913626)),
(2289,(1,4,58121150610913626),(3,8,36617064307186627)),
(2709,(3,8,36617064307186627),(1,2,24249674332444459)),
(3072,(1,2,24249674332444459),(5,8,15567998711898010)),
(3396,(5,8,15567998711898010),(3,4,9080114805310222)),
(3692,(3,4,9080114805310222),(7,8,3752999689475413))
]

instance signedTiltGuardDecidable (m r s b : ℕ) : Decidable (signedTiltGuard m r s b) := by
  unfold signedTiltGuard
  infer_instance

def signedTiltPivotCheck (P : ℕ×(ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ)) : Bool :=
  let (m,(r,s,b),(r',s',b')) := P
  decide (signedTiltGuard m r s b) && decide (signedTiltGuard m r' s' b')


theorem signedTiltPivots_checked : signedTiltPivots.all signedTiltPivotCheck = true := by decide +kernel

#print axioms signedTiltPivots_checked
end AgrawalIV1

namespace AgrawalIV1
open Real BigOperators BinomialAngularKL

/-- The binomial excess, as a function of the residual rate, lies below
the adjacent chord. The sign filter is fixed, independent of the rate. -/
theorem signedBinomial_chord (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset ℕ) (u v t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ k ∈ S, (normalBinomialTerm n p ((1-t)*u+t*v) k-countMass n p k)) ≤
      (1-t)*(∑ k ∈ S,(normalBinomialTerm n p u k-countMass n p k))+
      t*(∑ k ∈ S,(normalBinomialTerm n p v k-countMass n p k)) := by
  let f (a : ℝ) (k : ℕ) := normalBinomialTerm n p a k-countMass n p k
  have term (k : ℕ) : f ((1-t)*u+t*v) k ≤ (1-t)*f u k+t*f v k := by
    let d := (n:ℝ)*bernKL ((k:ℝ)/(n:ℝ)) p
    have h := convexOn_exp.2 (Set.mem_univ ((1-u)*d)) (Set.mem_univ ((1-v)*d))
      (sub_nonneg.mpr ht') ht (show (1-t)+t=1 by ring)
    simp only [smul_eq_mul] at h
    rw [show (1-t)*((1-u)*d)+t*((1-v)*d) = (1-((1-t)*u+t*v))*d by ring] at h
    have h' := mul_le_mul_of_nonneg_left h (countMass_nonneg n k hp hp')
    dsimp [f,normalBinomialTerm,d] at h' ⊢
    nlinarith only [h']
  change (∑ k ∈ S, f ((1-t)*u+t*v) k) ≤ (1-t)*(∑ k ∈ S, f u k)+t*(∑ k ∈ S, f v k)
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ term k

theorem signedBinomial_from_tangent_endpoints (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset ℕ) {u v a z : ℝ} (huv : u < v) (hua : u ≤ a) (hav : a ≤ v)
    (hz : 0 < z) (ha : 0 < a)
    (h₀ : (∑ k ∈ S,(normalBinomialTerm n p u k-countMass n p k)) ≤ signedTiltTangent z u)
    (h₁ : (∑ k ∈ S,(normalBinomialTerm n p v k-countMass n p k)) ≤ signedTiltTangent z v) :
    (∑ k ∈ S,(normalBinomialTerm n p a k-countMass n p k)) ≤ 1/sqrt a-1 := by
  let t := (a-u)/(v-u)
  have hvu : 0 < v-u := sub_pos.mpr huv
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hua) hvu.le
  have ht' : t ≤ 1 := (div_le_one hvu).2 (by linarith)
  have he : (1-t)*u+t*v=a := by dsimp [t]; field_simp [hvu.ne']; ring
  have H := signedBinomial_chord n hp hp' S u v t ht ht'
  rw [he] at H
  refine H.trans ((add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left h₁ ht)).trans ?_)
  have hl : (1-t)*signedTiltTangent z u+t*signedTiltTangent z v =
      signedTiltTangent z ((1-t)*u+t*v) := by unfold signedTiltTangent; ring
  rw [hl,he]
  exact signedTiltTangent_le hz ha

theorem signedBinomial_near_rate_one (n : ℕ) {p a : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset ℕ) (ha : (7:ℝ)/8 ≤ a) (ha' : a ≤ 1)
    (hAnchor : (∑ k ∈ S,(normalBinomialTerm n p (7/8) k-countMass n p k)) ≤ 1/16) :
    (∑ k ∈ S,(normalBinomialTerm n p a k-countMass n p k)) ≤ 1/sqrt a-1 := by
  have h₀ : (∑ k ∈ S,(normalBinomialTerm n p (7/8) k-countMass n p k)) ≤
      signedTiltTangent 1 (7/8) := by
    rwa [show signedTiltTangent 1 (7/8) = 1/16 by norm_num [signedTiltTangent]]
  have h₁ : (∑ k ∈ S,(normalBinomialTerm n p 1 k-countMass n p k)) ≤
      signedTiltTangent 1 1 := by norm_num [normalBinomialTerm,signedTiltTangent]
  exact signedBinomial_from_tangent_endpoints n hp hp' S (by norm_num) ha ha'
    (by norm_num) (by linarith) h₀ h₁

#print axioms signedBinomial_chord
#print axioms signedBinomial_from_tangent_endpoints
#print axioms signedBinomial_near_rate_one
end AgrawalIV1

namespace AgrawalIV1
open Real BigOperators BinomialAngularKL

abbrev SignedTiltNode := ℕ×ℕ×ℕ
abbrev SignedTiltPair := ℕ×SignedTiltNode×SignedTiltNode

def signedTiltDenom : ℕ := 119246400

def signedTiltNodeTick (u : SignedTiltNode) : ℕ :=
  u.1*(signedTiltDenom/u.2.1)

def signedTiltPairTicks (P : SignedTiltPair) : ℕ×ℕ :=
  (signedTiltNodeTick P.2.1,signedTiltNodeTick P.2.2)

def signedTiltPairData (P : SignedTiltPair) : Prop :=
  P.2.1 ∈ signedCachedRates ∧ P.2.2 ∈ signedCachedRates ∧
  0 < P.1 ∧ 0 < P.2.1.2.1 ∧ 0 < P.2.2.2.1 ∧
  (signedTiltPairTicks P).1 < (signedTiltPairTicks P).2 ∧
  (signedTiltPairTicks P).1*P.2.1.2.1 = P.2.1.1*signedTiltDenom ∧
  (signedTiltPairTicks P).2*P.2.2.2.1 = P.2.2.1*signedTiltDenom

instance signedTiltPairDataDecidable (P : SignedTiltPair) : Decidable (signedTiltPairData P) := by
  unfold signedTiltPairData
  infer_instance

theorem signedTiltPairData_checked :
    ∀ P ∈ signedTiltPivots, signedTiltPairData P := by
  simp only [signedTiltPivots,List.mem_cons,List.not_mem_nil,or_false]
  rintro P h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide +kernel

theorem signedTiltPairTicks_cover :
    signedTickCover 705600 104340600 (signedTiltPivots.map signedTiltPairTicks) := by
  decide +kernel

theorem signedTiltNodeTick_eq {u : SignedTiltNode}
    (hS : 0 < u.2.1) (hE : signedTiltNodeTick u*u.2.1 = u.1*signedTiltDenom) :
    (signedTiltNodeTick u:ℝ)/signedTiltDenom=(u.1:ℝ)/u.2.1 := by
  apply (div_eq_div_iff (by norm_num [signedTiltDenom]) (by exact_mod_cast (ne_of_gt hS))).2
  exact_mod_cast hE

theorem signedTilt_mesh_interval {a : ℝ} (ha : (1:ℝ)/169 ≤ a) (ha' : a ≤ 7/8) :
    ∃ P∈signedTiltPivots,
      let u := (P.2.1.1:ℝ)/P.2.1.2.1
      let v := (P.2.2.1:ℝ)/P.2.2.2.1
      u < v ∧ u ≤ a ∧ a ≤ v := by
  let q := a*(signedTiltDenom:ℝ)/1024
  have hL : (705600:ℝ)/1024 ≤ q := by
    dsimp [q,signedTiltDenom]
    linarith only [ha]
  have hU : q ≤ (104340600:ℝ)/1024 := by
    dsimp [q,signedTiltDenom]
    linarith only [ha']
  obtain ⟨I,hI,hIl,hIr⟩ := signedTickCover_exists (by decide) signedTiltPairTicks_cover hL hU
  rcases List.mem_map.mp hI with ⟨P,hP,rfl⟩
  obtain ⟨_,_,_,hs₀,hs₁,hOrd,hEq₀,hEq₁⟩ := signedTiltPairData_checked P hP
  have E₀ := signedTiltNodeTick_eq (u:=P.2.1) hs₀ hEq₀
  have E₁ := signedTiltNodeTick_eq (u:=P.2.2) hs₁ hEq₁
  have hD : 0 < (signedTiltDenom:ℝ) := by norm_num [signedTiltDenom]
  change (signedTiltNodeTick P.2.1:ℝ)/1024 ≤ q at hIl
  change q ≤ (signedTiltNodeTick P.2.2:ℝ)/1024 at hIr
  have l : (signedTiltNodeTick P.2.1:ℝ)/signedTiltDenom ≤ a := by
    apply (div_le_iff₀ hD).2
    dsimp [q] at hIl
    linarith only [hIl]
  have u : a ≤ (signedTiltNodeTick P.2.2:ℝ)/signedTiltDenom := by
    apply (le_div_iff₀ hD).2
    dsimp [q] at hIr
    linarith only [hIr]
  have ord : (signedTiltNodeTick P.2.1:ℝ)/signedTiltDenom <
      (signedTiltNodeTick P.2.2:ℝ)/signedTiltDenom := by
    exact (div_lt_div_iff_of_pos_right hD).2 (by exact_mod_cast hOrd)
  refine ⟨P,hP,?_⟩
  dsimp only
  rw [←E₀,←E₁]
  exact ⟨ord,l,u⟩

theorem signedBinomial_from_node_budgets (n : ℕ) {p a : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset ℕ) (ha : (1:ℝ)/169 ≤ a) (ha' : a ≤ 1)
    (hNodes : ∀ t∈signedCachedRates,
      (∑ k ∈ S,(normalBinomialTerm n p ((t.1:ℝ)/t.2.1) k-countMass n p k))
        ≤ signedTiltBudget t.2.2) :
    (∑ k ∈ S,(normalBinomialTerm n p a k-countMass n p k)) ≤ 1/sqrt a-1 := by
  by_cases h : a ≤ 7/8
  · obtain ⟨P,hP,hOrd,hL,hU⟩ := signedTilt_mesh_interval ha h
    rcases P with ⟨m,⟨r₀,s₀,b₀⟩,⟨r₁,s₁,b₁⟩⟩
    obtain ⟨hm₀,hm₁,hm,_,_,_⟩ := signedTiltPairData_checked (m,(r₀,s₀,b₀),(r₁,s₁,b₁)) hP
    have HC := List.all_eq_true.mp signedTiltPivots_checked _ hP
    change (decide (signedTiltGuard m r₀ s₀ b₀) &&
      decide (signedTiltGuard m r₁ s₁ b₁)) = true at HC
    obtain ⟨HG₀,HG₁⟩ := Bool.and_eq_true_iff.mp HC
    have B₀ := (hNodes _ hm₀).trans (signedTiltGuard_sound (of_decide_eq_true HG₀))
    have B₁ := (hNodes _ hm₁).trans (signedTiltGuard_sound (of_decide_eq_true HG₁))
    exact signedBinomial_from_tangent_endpoints n hp hp' S hOrd hL hU
      (div_pos (by exact_mod_cast hm) (by norm_num)) (by linarith) B₀ B₁
  · have H := hNodes (7,8,3752999689475413) (by decide)
    have E : signedTiltBudget 3752999689475413 = 1/16 := by
      unfold signedTiltBudget
      apply max_eq_left
      norm_num [signedScale]
    rw [E] at H
    exact signedBinomial_near_rate_one n hp hp' S (le_of_not_ge h) ha' H

#print axioms signedTiltPairTicks_cover
#print axioms signedTiltPairData_checked
#print axioms signedTilt_mesh_interval
#print axioms signedBinomial_from_node_budgets
end AgrawalIV1
