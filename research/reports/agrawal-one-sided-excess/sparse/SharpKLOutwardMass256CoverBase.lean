import SharpKLOutwardMass256Terminal
import SharpKLInwardCoverBase

namespace SharpKL
open Real Set
set_option maxRecDepth 10000

structure OutwardMass256Box where
  pLo : ℕ
  pHi : ℕ
  tLo : ℕ
  tHi : ℕ

def OutwardMass256Box.Certified (b : OutwardMass256Box) : Prop :=
  ∀ {n : ℕ} {p a : ℝ}, 0<n → 0<p → p≤1/2 → 0≤a → 256≤(n:ℝ)*p →
    p∈Icc ((b.pLo:ℝ)/256) ((b.pHi:ℝ)/256) →
    (a*(n:ℝ))*p∈Icc ((b.tLo:ℝ)/(tiltScale17:ℝ)) ((b.tHi:ℝ)/(tiltScale17:ℝ)) →
    2*a*sqrt a*deriv (signedMoment n (1-p)) (1-a)≤2/exp 1

def OutwardMass256Box.Leaf (b : OutwardMass256Box) (N K : ℕ) : Prop :=
  b.pLo<256 ∧ b.pHi<256 ∧ 0<N ∧ 0<K ∧ K≤N ∧ 256*N^2≤2^129 ∧
    10000*outwardTerminalNumerM256 b.pLo b.pHi 256 b.tLo b.tHi N K≤7357*(N*capScale18^4)

instance (b : OutwardMass256Box) (N K : ℕ) : Decidable (b.Leaf N K) := by
  unfold OutwardMass256Box.Leaf
  infer_instance

theorem outward_m256_leaf {b : OutwardMass256Box} {N K : ℕ} (h : b.Leaf N K) : b.Certified := by
  intro n p a hn hp hp' ha hM hP hT
  rcases h with ⟨hP₀,hP₁,hN,hK,hNK,hR,hOK⟩
  apply (outwardTerminalNumerM256_sound hP₀ hP₁ hN hK hNK hR (by decide)
    hn hp hp' ha hM hP hT).trans
  apply le_trans _ inward_decimal_lt_sharp.le
  have hC : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hNR : (0:ℝ)<N := by exact_mod_cast hN
  apply (div_le_div_iff₀ (mul_pos hNR (pow_pos hC _)) (by norm_num : (0:ℝ)<10000)).2
  exact_mod_cast (by simpa only [Nat.mul_comm 10000] using hOK)

theorem outward_m256_splitP {b : OutwardMass256Box} {m : ℕ}
    (l : ({b with pHi:=m} : OutwardMass256Box).Certified)
    (r : ({b with pLo:=m} : OutwardMass256Box).Certified) : b.Certified := by
  intro n p a hn hp hp' ha hM hP hT
  rcases le_total p ((m:ℝ)/256) with h|h
  · exact l hn hp hp' ha hM ⟨hP.1,h⟩ hT
  · exact r hn hp hp' ha hM ⟨h,hP.2⟩ hT

theorem outward_m256_splitT {b : OutwardMass256Box} {m : ℕ}
    (l : ({b with tHi:=m} : OutwardMass256Box).Certified)
    (r : ({b with tLo:=m} : OutwardMass256Box).Certified) : b.Certified := by
  intro n p a hn hp hp' ha hM hP hT
  rcases le_total ((a*(n:ℝ))*p) ((m:ℝ)/(tiltScale17:ℝ)) with h|h
  · exact l hn hp hp' ha hM hP ⟨hT.1,h⟩
  · exact r hn hp hp' ha hM hP ⟨h,hT.2⟩

inductive OutwardMass256Tree where
  | leaf (N K : ℕ)
  | splitP (m : ℕ) (l r : OutwardMass256Tree)
  | splitT (m : ℕ) (l r : OutwardMass256Tree)

def OutwardMass256Tree.check : OutwardMass256Tree → OutwardMass256Box → Bool
  | .leaf N K,b => decide (b.Leaf N K)
  | .splitP m l r,b => l.check {b with pHi:=m} && r.check {b with pLo:=m}
  | .splitT m l r,b => l.check {b with tHi:=m} && r.check {b with tLo:=m}

theorem outward_m256_sound (t : OutwardMass256Tree) {b : OutwardMass256Box} (h : t.check b=true) :
    b.Certified := by
  induction t generalizing b with
  | leaf => exact outward_m256_leaf (of_decide_eq_true h)
  | splitP m l r hl hr =>
    simp only [OutwardMass256Tree.check,Bool.and_eq_true] at h
    exact outward_m256_splitP (m:=m) (hl h.1) (hr h.2)
  | splitT m l r hl hr =>
    simp only [OutwardMass256Tree.check,Bool.and_eq_true] at h
    exact outward_m256_splitT (m:=m) (hl h.1) (hr h.2)

#print axioms outward_m256_sound
end SharpKL
