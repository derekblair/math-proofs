import SharpKLOutwardTauNumer
import SharpKLInwardCoverBase

namespace SharpKL
open Real Set

structure OutwardMidBox where
  pLo : ℕ
  pHi : ℕ
  qLo : ℕ
  qHi : ℕ
  tLo : ℕ
  tHi : ℕ

def OutwardMidBox.Certified (b : OutwardMidBox) : Prop :=
  ∀ {n : ℕ} {p a : ℝ}, 0<n → 0<p → p≤1/2 → a∈Icc (0:ℝ) 1 →
    p∈Icc ((b.pLo:ℝ)/64) ((b.pHi:ℝ)/64) →
    (n:ℝ)*p∈Icc (b.qLo:ℝ) (b.qHi:ℝ) →
    a*((n:ℝ)*p)∈Icc ((b.tLo:ℝ)/64) ((b.tHi:ℝ)/64) →
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1

def OutwardMidBox.LeafDec (b : OutwardMidBox) : Prop :=
  b.pLo<64 ∧ b.pHi<64 ∧ 0<b.qLo ∧ 0<b.qHi ∧
  64*b.qLo≤2^129 ∧ 64*b.qHi≤2^129 ∧
  10000*outwardTauNumer18 b.pLo b.pHi 64 b.qLo b.qHi 1 b.tLo
    (min b.tHi (64*b.qHi)) 64≤7357*capScale18^3

instance (b : OutwardMidBox) : Decidable b.LeafDec := by
  unfold OutwardMidBox.LeafDec
  infer_instance

theorem outward_mid_leaf_sound {b : OutwardMidBox} (h : b.LeafDec) : b.Certified := by
  intro n p a hn hp hp' ha hP hQ hT
  rcases h with ⟨hp₀r,hp₁r,hq₀,hq₁,hr₀,hr₁,hcap⟩
  have hT₁ : a*((n:ℝ)*p)≤b.qHi := by
    have h := mul_le_mul_of_nonneg_right ha.2 (show 0≤(n:ℝ)*p by positivity)
    linarith only [h,hQ.2]
  have hT' : a*((n:ℝ)*p)∈Icc ((b.tLo:ℝ)/64) (((min b.tHi (64*b.qHi):ℕ):ℝ)/64) := by
    refine ⟨hT.1,?_⟩
    rw [Nat.cast_min,←min_div_div_right (by norm_num : (0:ℝ)≤64)]
    apply le_min hT.2
    push_cast
    linarith only [hT₁]
  have hQ' : (n:ℝ)*p∈Icc ((b.qLo:ℝ)/((1:ℕ):ℝ)) ((b.qHi:ℝ)/((1:ℕ):ℝ)) := by simpa only [Nat.cast_one,div_one] using hQ
  apply (outwardTauNumer18_sound (D:=1) (B:=64) (R:=64) hn hp₀r hp₁r hq₀ hq₁ (by decide) (by decide)
    hr₀ hr₁ (by decide) hp hp' hP hQ' ha hT').trans
  have hC : (0:ℝ)<capScale18 := by norm_num [capScale18]
  apply le_trans _ inward_decimal_lt_sharp.le
  apply (div_le_div_iff₀ (pow_pos hC _) (by norm_num : (0:ℝ)<10000)).2
  exact_mod_cast (by simpa only [Nat.mul_comm 10000] using hcap)

theorem outward_mid_skip_sound {b : OutwardMidBox} (h : 64*b.qHi<b.tLo) : b.Certified := by
  intro n p a hn hp hp' ha hP hQ hT
  have hR : (64:ℝ)*(b.qHi:ℝ)<(b.tLo:ℝ) := by exact_mod_cast h
  have hM := mul_le_mul_of_nonneg_right ha.2 (show 0≤(n:ℝ)*p by positivity)
  exfalso
  linarith only [hR,hM,hQ.2,hT.1]

inductive OutwardMidTree where
  | leaf | skip
  | splitP (m : ℕ) (l r : OutwardMidTree)
  | splitQ (m : ℕ) (l r : OutwardMidTree)
  | splitT (m : ℕ) (l r : OutwardMidTree)

def OutwardMidTree.check : OutwardMidTree → OutwardMidBox → Bool
  | .leaf,b => decide b.LeafDec
  | .skip,b => decide (64*b.qHi<b.tLo)
  | .splitP m l r,b => l.check {b with pHi:=m} && r.check {b with pLo:=m}
  | .splitQ m l r,b => l.check {b with qHi:=m} && r.check {b with qLo:=m}
  | .splitT m l r,b => l.check {b with tHi:=m} && r.check {b with tLo:=m}

theorem outward_mid_tree_sound (t : OutwardMidTree) {b : OutwardMidBox} (h : t.check b=true) :
    b.Certified := by
  induction t generalizing b with
  | leaf => exact outward_mid_leaf_sound (of_decide_eq_true h)
  | skip => exact outward_mid_skip_sound (of_decide_eq_true h)
  | splitP m l r il ir =>
    simp only [OutwardMidTree.check,Bool.and_eq_true] at h
    have hl : ({b with pHi:=m} : OutwardMidBox).Certified := il h.1
    have hr : ({b with pLo:=m} : OutwardMidBox).Certified := ir h.2
    intro n p a hn hp hp' ha hP hQ hA
    rcases le_total p ((m:ℝ)/64) with hu|hu
    · exact hl hn hp hp' ha ⟨hP.1,hu⟩ hQ hA
    · exact hr hn hp hp' ha ⟨hu,hP.2⟩ hQ hA
  | splitQ m l r il ir =>
    simp only [OutwardMidTree.check,Bool.and_eq_true] at h
    have hl : ({b with qHi:=m} : OutwardMidBox).Certified := il h.1
    have hr : ({b with qLo:=m} : OutwardMidBox).Certified := ir h.2
    intro n p a hn hp hp' ha hP hQ hA
    rcases le_total ((n:ℝ)*p) ((m:ℝ)) with hu|hu
    · exact hl hn hp hp' ha hP ⟨hQ.1,hu⟩ hA
    · exact hr hn hp hp' ha hP ⟨hu,hQ.2⟩ hA
  | splitT m l r il ir =>
    simp only [OutwardMidTree.check,Bool.and_eq_true] at h
    have hl : ({b with tHi:=m} : OutwardMidBox).Certified := il h.1
    have hr : ({b with tLo:=m} : OutwardMidBox).Certified := ir h.2
    intro n p a hn hp hp' ha hP hQ hA
    rcases le_total (a*((n:ℝ)*p)) ((m:ℝ)/64) with hu|hu
    · exact hl hn hp hp' ha hP hQ ⟨hA.1,hu⟩
    · exact hr hn hp hp' ha hP hQ ⟨hu,hA.2⟩

#print axioms outward_mid_tree_sound

theorem outward_mid_splitP {b : OutwardMidBox} {m : ℕ}
    (hl : ({b with pHi:=m} : OutwardMidBox).Certified)
    (hr : ({b with pLo:=m} : OutwardMidBox).Certified) : b.Certified := by
  intro n p a hn hp hp' ha hP hQ hA
  rcases le_total p ((m:ℝ)/64) with h|h
  · exact hl hn hp hp' ha ⟨hP.1,h⟩ hQ hA
  · exact hr hn hp hp' ha ⟨h,hP.2⟩ hQ hA


theorem outward_mid_splitQ {b : OutwardMidBox} {m : ℕ}
    (hl : ({b with qHi:=m} : OutwardMidBox).Certified)
    (hr : ({b with qLo:=m} : OutwardMidBox).Certified) : b.Certified := by
  intro n p a hn hp hp' ha hP hQ hA
  rcases le_total ((n:ℝ)*p) ((m:ℝ)) with h|h
  · exact hl hn hp hp' ha hP ⟨hQ.1,h⟩ hA
  · exact hr hn hp hp' ha hP ⟨h,hQ.2⟩ hA


theorem outward_mid_splitT {b : OutwardMidBox} {m : ℕ}
    (hl : ({b with tHi:=m} : OutwardMidBox).Certified)
    (hr : ({b with tLo:=m} : OutwardMidBox).Certified) : b.Certified := by
  intro n p a hn hp hp' ha hP hQ hA
  rcases le_total (a*((n:ℝ)*p)) ((m:ℝ)/64) with h|h
  · exact hl hn hp hp' ha hP hQ ⟨hA.1,h⟩
  · exact hr hn hp hp' ha hP hQ ⟨h,hA.2⟩

end SharpKL
