import SharpKLOutwardDirectNumer
import SharpKLInwardCoverBase

namespace SharpKL
open Real Set

structure OutwardCountBox where
  pLo : ℕ
  pHi : ℕ
  qLo : ℕ
  qHi : ℕ
  aLo : ℕ
  aHi : ℕ

def OutwardCountBox.Certified (b : OutwardCountBox) : Prop :=
  ∀ {n : ℕ} {p a : ℝ}, 33≤n → 0<p → p≤1/2 →
    p∈Icc ((b.pLo:ℝ)/16384) ((b.pHi:ℝ)/16384) →
    (n:ℝ)*p∈Icc ((b.qLo:ℝ)/8192) ((b.qHi:ℝ)/8192) →
    a∈Icc ((b.aLo:ℝ)/16384) ((b.aHi:ℝ)/16384) →
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a) ≤ 2/exp 1

def OutwardCountBox.LeafDec (b : OutwardCountBox) : Prop :=
  0<b.pHi ∧ b.pLo<16384 ∧ b.pHi<16384 ∧ 0<b.qLo ∧ 0<b.qHi ∧ b.qHi/8192≤32 ∧
  16384*b.qLo≤2^129 ∧ 16384*b.qHi≤2^129 ∧
  10000*outwardDirectNumer18 b.pLo b.pHi 16384 b.qLo b.qHi 8192 b.aLo b.aHi 16384≤7357*capScale18^3

instance outwardCountLeafDecidable (b : OutwardCountBox) : Decidable b.LeafDec := by
  unfold OutwardCountBox.LeafDec
  infer_instance

theorem outward_count_leaf_sound {b : OutwardCountBox} (h : b.LeafDec) : b.Certified := by
  intro n p a hn hp hp' hP hQ hA
  rcases h with ⟨hp₁,hp₀r,hp₁r,hq₀,hq₁,hk,hr₀,hr₁,hcap⟩
  apply (outwardDirectNumer18_sound hn hp₁ hp₀r hp₁r hq₀ hq₁ (by decide) (by decide)
    hk hr₀ hr₁ (by decide) hp hp' hP hQ hA).trans
  have hC : (0:ℝ)<capScale18 := by norm_num [capScale18]
  apply le_trans _ inward_decimal_lt_sharp.le
  apply (div_le_div_iff₀ (pow_pos hC _) (by norm_num : (0:ℝ)<10000)).2
  exact_mod_cast (by simpa only [Nat.mul_comm 10000] using hcap)

theorem outward_count_skip_sound {b : OutwardCountBox} (h : 2*b.qHi<33*b.pLo) : b.Certified := by
  intro n p a hn hp hp' hP hQ hA
  have hN : (33:ℝ)≤n := by exact_mod_cast hn
  have hR : (2:ℝ)*(b.qHi:ℝ)<33*(b.pLo:ℝ) := by exact_mod_cast h
  have hM := mul_le_mul_of_nonneg_right hN hp.le
  exfalso
  linarith only [hR,hM,hP.1,hQ.2]

inductive OutwardCountTree where
  | leaf | skip
  | splitP (m : ℕ) (l r : OutwardCountTree)
  | splitQ (m : ℕ) (l r : OutwardCountTree)
  | splitA (m : ℕ) (l r : OutwardCountTree)

def OutwardCountTree.check : OutwardCountTree → OutwardCountBox → Bool
  | .leaf,b => decide b.LeafDec
  | .skip,b => decide (2*b.qHi<33*b.pLo)
  | .splitP m l r,b => l.check {b with pHi:=m} && r.check {b with pLo:=m}
  | .splitQ m l r,b => l.check {b with qHi:=m} && r.check {b with qLo:=m}
  | .splitA m l r,b => l.check {b with aHi:=m} && r.check {b with aLo:=m}

theorem outward_count_tree_sound (t : OutwardCountTree) {b : OutwardCountBox} (h : t.check b=true) :
    b.Certified := by
  induction t generalizing b with
  | leaf => exact outward_count_leaf_sound (of_decide_eq_true h)
  | skip => exact outward_count_skip_sound (of_decide_eq_true h)
  | splitP m l r il ir =>
    simp only [OutwardCountTree.check,Bool.and_eq_true] at h
    have hl : ({b with pHi:=m} : OutwardCountBox).Certified := il h.1
    have hr : ({b with pLo:=m} : OutwardCountBox).Certified := ir h.2
    intro n p a hn hp hp' hP hQ hA
    rcases le_total p ((m:ℝ)/16384) with hu|hu
    · exact hl hn hp hp' ⟨hP.1,hu⟩ hQ hA
    · exact hr hn hp hp' ⟨hu,hP.2⟩ hQ hA
  | splitQ m l r il ir =>
    simp only [OutwardCountTree.check,Bool.and_eq_true] at h
    have hl : ({b with qHi:=m} : OutwardCountBox).Certified := il h.1
    have hr : ({b with qLo:=m} : OutwardCountBox).Certified := ir h.2
    intro n p a hn hp hp' hP hQ hA
    rcases le_total ((n:ℝ)*p) ((m:ℝ)/8192) with hu|hu
    · exact hl hn hp hp' hP ⟨hQ.1,hu⟩ hA
    · exact hr hn hp hp' hP ⟨hu,hQ.2⟩ hA
  | splitA m l r il ir =>
    simp only [OutwardCountTree.check,Bool.and_eq_true] at h
    have hl : ({b with aHi:=m} : OutwardCountBox).Certified := il h.1
    have hr : ({b with aLo:=m} : OutwardCountBox).Certified := ir h.2
    intro n p a hn hp hp' hP hQ hA
    rcases le_total a ((m:ℝ)/16384) with hu|hu
    · exact hl hn hp hp' hP hQ ⟨hA.1,hu⟩
    · exact hr hn hp hp' hP hQ ⟨hu,hA.2⟩

#print axioms outward_count_tree_sound

theorem outward_count_splitP {b : OutwardCountBox} {m : ℕ}
    (hl : ({b with pHi:=m} : OutwardCountBox).Certified)
    (hr : ({b with pLo:=m} : OutwardCountBox).Certified) : b.Certified := by
  intro n p a hn hp hp' hP hQ hA
  rcases le_total p ((m:ℝ)/16384) with h|h
  · exact hl hn hp hp' ⟨hP.1,h⟩ hQ hA
  · exact hr hn hp hp' ⟨h,hP.2⟩ hQ hA


theorem outward_count_splitQ {b : OutwardCountBox} {m : ℕ}
    (hl : ({b with qHi:=m} : OutwardCountBox).Certified)
    (hr : ({b with qLo:=m} : OutwardCountBox).Certified) : b.Certified := by
  intro n p a hn hp hp' hP hQ hA
  rcases le_total ((n:ℝ)*p) ((m:ℝ)/8192) with h|h
  · exact hl hn hp hp' hP ⟨hQ.1,h⟩ hA
  · exact hr hn hp hp' hP ⟨h,hQ.2⟩ hA


theorem outward_count_splitA {b : OutwardCountBox} {m : ℕ}
    (hl : ({b with aHi:=m} : OutwardCountBox).Certified)
    (hr : ({b with aLo:=m} : OutwardCountBox).Certified) : b.Certified := by
  intro n p a hn hp hp' hP hQ hA
  rcases le_total a ((m:ℝ)/16384) with h|h
  · exact hl hn hp hp' hP hQ ⟨hA.1,h⟩
  · exact hr hn hp hp' hP hQ ⟨h,hA.2⟩

end SharpKL
