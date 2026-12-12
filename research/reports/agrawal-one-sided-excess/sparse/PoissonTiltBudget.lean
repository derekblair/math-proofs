import Mathlib
namespace AgrawalIV1
def signedScale : ℕ := 2^56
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
