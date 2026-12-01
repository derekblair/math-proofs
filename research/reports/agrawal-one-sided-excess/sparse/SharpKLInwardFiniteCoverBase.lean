import SharpKLInwardFiniteNumer
import SharpKLInwardCoverBase

namespace SharpKL
open Real Set
set_option maxRecDepth 15000

structure InwardFiniteBox where
  nLo : ℕ
  nHi : ℕ
  qLo : ℕ
  qHi : ℕ
  aLo : ℕ
  aHi : ℕ

def InwardFiniteBox.Certified (b : InwardFiniteBox) : Prop :=
  ∀ {n : ℕ} {p a : ℝ}, n∈Icc b.nLo b.nHi → 0<p → p≤1/2 →
    (n:ℝ)*p∈Icc ((b.qLo:ℝ)/((2^54:ℕ):ℝ)) ((b.qHi:ℝ)/((2^54:ℕ):ℝ)) →
    a∈Icc ((b.aLo:ℝ)/(tiltScale17:ℝ)) ((b.aHi:ℝ)/(tiltScale17:ℝ)) →
    2*a*sqrt a*deriv (signedMoment n p) (1-a)≤2/exp 1

def InwardFiniteBox.clippedHi (b : InwardFiniteBox) : ℕ :=
  min b.qHi (b.nHi*2^53)
def InwardFiniteBox.g (b : InwardFiniteBox) : ℕ :=
  Nat.gcd (Nat.gcd b.qLo b.clippedHi) (2^54)
def InwardFiniteBox.eval (b : InwardFiniteBox) : ℕ :=
  inwardFiniteNumer18 b.nLo b.nHi (b.qLo/b.g) (b.clippedHi/b.g) (2^54/b.g) b.aLo b.aHi

def InwardFiniteBox.LeafDec (b : InwardFiniteBox) : Prop :=
  0<b.nLo ∧ b.nHi≤2^129 ∧ b.nHi*(2^54/b.g)≤2^129 ∧
  0<b.qLo/b.g ∧ 0<b.clippedHi/b.g ∧ 0<2^54/b.g ∧
  10000*b.eval≤7357*capScale18^3

instance inwardFiniteLeafDecidable (b : InwardFiniteBox) : Decidable b.LeafDec := by
  unfold InwardFiniteBox.LeafDec
  infer_instance

private theorem finite_reduce_coord {P D g : ℕ} (hg : 0<g) (hD : 0<D/g)
    (hp : g∣P) (hd : g∣D) :
    (P:ℝ)/(D:ℝ)=((P/g:ℕ):ℝ)/((D/g:ℕ):ℝ) := by
  have hgp : (0:ℝ)<g := by exact_mod_cast hg
  have hDD : (0:ℝ)<(D/g:ℕ) := by exact_mod_cast hD
  have heP : ((P/g:ℕ):ℝ)*(g:ℝ)=(P:ℝ) := by exact_mod_cast Nat.div_mul_cancel hp
  have heD : ((D/g:ℕ):ℝ)*(g:ℝ)=(D:ℝ) := by exact_mod_cast Nat.div_mul_cancel hd
  calc
    _ = (((P/g:ℕ):ℝ)*(g:ℝ))/(((D/g:ℕ):ℝ)*(g:ℝ)) := by rw [heP,heD]
    _ = _ := by field_simp [hgp.ne',hDD.ne']

theorem inward_finite_leaf_sound {b : InwardFiniteBox} (h : b.LeafDec) : b.Certified := by
  intro n p a hn hp hp' hQ hA
  rcases h with ⟨hn₀,hM,hS,hP₀,hP₁,hD,hOK⟩
  have hN : (n:ℝ)≤b.nHi := by exact_mod_cast hn.2
  have hc : (n:ℝ)*p≤(b.nHi:ℝ)/2 := by
    have h := mul_le_mul hp' hN (Nat.cast_nonneg (α:=ℝ) n) (by norm_num : (0:ℝ)≤1/2)
    nlinarith only [h]
  have hQ' : (n:ℝ)*p∈Icc ((b.qLo:ℝ)/((2^54:ℕ):ℝ)) ((b.clippedHi:ℝ)/((2^54:ℕ):ℝ)) := by
    refine ⟨hQ.1,?_⟩
    unfold InwardFiniteBox.clippedHi
    rw [Nat.cast_min,←min_div_div_right (by positivity : (0:ℝ)≤((2^54:ℕ):ℝ))]
    apply le_min hQ.2
    push_cast
    linarith only [hc]
  have hgD : b.g∣2^54 := Nat.gcd_dvd_right _ _
  have hg : 0<b.g := Nat.pos_of_dvd_of_pos hgD (by decide)
  have hg0 : b.g∣b.qLo :=
    (Nat.gcd_dvd_left (Nat.gcd b.qLo b.clippedHi) _).trans (Nat.gcd_dvd_left _ _)
  have hg1 : b.g∣b.clippedHi :=
    (Nat.gcd_dvd_left (Nat.gcd b.qLo b.clippedHi) _).trans (Nat.gcd_dvd_right _ _)
  rw [finite_reduce_coord hg hD hg0 hgD,finite_reduce_coord hg hD hg1 hgD] at hQ'
  apply (inwardFiniteNumer18_sound hn₀ hn.1 hn.2 hM hS hP₀ hP₁ hD hp hp' hQ' hA).trans
  apply le_trans _ inward_decimal_lt_sharp.le
  have hC : (0:ℝ)<capScale18 := by norm_num [capScale18]
  apply (div_le_div_iff₀ (pow_pos hC _) (by norm_num : (0:ℝ)<10000)).2
  unfold InwardFiniteBox.eval at hOK
  exact_mod_cast (by simpa only [Nat.mul_comm 10000] using hOK)

theorem inward_finite_skip_sound {b : InwardFiniteBox} (h : b.nHi*2^53<b.qLo) : b.Certified := by
  intro n p a hn hp hp' hQ hA
  exfalso
  have hnR : (n:ℝ)≤b.nHi := by exact_mod_cast hn.2
  have hm := mul_le_mul hp' hnR (Nat.cast_nonneg (α:=ℝ) n) (by norm_num : (0:ℝ)≤1/2)
  have hR : (b.nHi:ℝ)*2^53<(b.qLo:ℝ) := by exact_mod_cast h
  linarith only [hQ.1,hm,hR]

#print axioms inward_finite_leaf_sound

theorem inward_finite_splitN {b : InwardFiniteBox} {m : ℕ}
    (hl : ({b with nHi:=m} : InwardFiniteBox).Certified)
    (hr : ({b with nLo:=m+1} : InwardFiniteBox).Certified) : b.Certified := by
  intro n p a hn hp hp' hQ hA
  by_cases h : n≤m
  · exact hl ⟨hn.1,h⟩ hp hp' hQ hA
  · exact hr ⟨show m+1≤n by omega,hn.2⟩ hp hp' hQ hA

theorem inward_finite_splitQ {b : InwardFiniteBox} {m : ℕ}
    (hl : ({b with qHi:=m} : InwardFiniteBox).Certified)
    (hr : ({b with qLo:=m} : InwardFiniteBox).Certified) : b.Certified := by
  intro n p a hn hp hp' hQ hA
  rcases le_total ((n:ℝ)*p) ((m:ℝ)/((2^54:ℕ):ℝ)) with h|h
  · exact hl hn hp hp' ⟨hQ.1,h⟩ hA
  · exact hr hn hp hp' ⟨h,hQ.2⟩ hA

theorem inward_finite_splitA {b : InwardFiniteBox} {m : ℕ}
    (hl : ({b with aHi:=m} : InwardFiniteBox).Certified)
    (hr : ({b with aLo:=m} : InwardFiniteBox).Certified) : b.Certified := by
  intro n p a hn hp hp' hQ hA
  rcases le_total a ((m:ℝ)/(tiltScale17:ℝ)) with h|h
  · exact hl hn hp hp' hQ ⟨hA.1,h⟩
  · exact hr hn hp hp' hQ ⟨h,hA.2⟩

inductive InwardFiniteTree where
  | leaf | skip
  | splitN (m : ℕ) (l r : InwardFiniteTree)
  | splitQ (m : ℕ) (l r : InwardFiniteTree)
  | splitA (m : ℕ) (l r : InwardFiniteTree)

def InwardFiniteTree.check : InwardFiniteTree → InwardFiniteBox → Bool
  | .leaf,b => decide b.LeafDec
  | .skip,b => decide (b.nHi*2^53<b.qLo)
  | .splitN m l r,b => l.check {b with nHi:=m} && r.check {b with nLo:=m+1}
  | .splitQ m l r,b => l.check {b with qHi:=m} && r.check {b with qLo:=m}
  | .splitA m l r,b => l.check {b with aHi:=m} && r.check {b with aLo:=m}

theorem inward_finite_tree_sound (t : InwardFiniteTree) {b : InwardFiniteBox}
    (h : t.check b=true) : b.Certified := by
  induction t generalizing b with
  | leaf => exact inward_finite_leaf_sound (of_decide_eq_true h)
  | skip => exact inward_finite_skip_sound (of_decide_eq_true h)
  | splitN m l r il ir =>
    simp only [InwardFiniteTree.check,Bool.and_eq_true] at h
    exact inward_finite_splitN (m:=m) (il h.1) (ir h.2)
  | splitQ m l r il ir =>
    simp only [InwardFiniteTree.check,Bool.and_eq_true] at h
    exact inward_finite_splitQ (m:=m) (il h.1) (ir h.2)
  | splitA m l r il ir =>
    simp only [InwardFiniteTree.check,Bool.and_eq_true] at h
    exact inward_finite_splitA (m:=m) (il h.1) (ir h.2)

#print axioms inward_finite_tree_sound
end SharpKL
