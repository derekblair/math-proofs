import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpKL
open Real Set

noncomputable def scoreFun (C k l : ℝ) (p : ℝ) : ℝ :=
  C - k*log p - l*log (1-p)

private theorem logOneSub_hasDerivAt {p : ℝ} (hp : p < 1) :
    HasDerivAt (fun t : ℝ => log (1-t)) (-(1-p)⁻¹) p := by
  have h := (Real.hasDerivAt_log (sub_ne_zero.mpr hp.ne')).comp p
    ((hasDerivAt_const p (1:ℝ)).sub (hasDerivAt_id p))
  convert h using 1
  · rfl
  · ring

theorem score_hasDerivAt (C k l : ℝ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    HasDerivAt (scoreFun C k l) (-k/p + l/(1-p)) p := by
  have h1 := (hasDerivAt_const p k).mul (Real.hasDerivAt_log hp.ne')
  have h2 := (hasDerivAt_const p l).mul (logOneSub_hasDerivAt hp1)
  convert ((hasDerivAt_const p C).sub h1).sub h2 using 1
  · rfl
  · simp only [div_eq_mul_inv]
    ring

theorem score_antitone_pair (C k l : ℝ) {u v : ℝ}
    (hkl : 0 ≤ k+l) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1)
    (hside : (k+l)*v ≤ k) :
    scoreFun C k l v ≤ scoreFun C k l u := by
  have hc : ContinuousOn (scoreFun C k l) (Icc u v) := by
    intro x hx
    exact (score_hasDerivAt C k l (hu.trans_le hx.1) (hx.2.trans_lt hv)).continuousAt.continuousWithinAt
  have hh : ∀ x ∈ interior (Icc u v), HasDerivAt (scoreFun C k l) (-k/x+l/(1-x)) x := by
    intro x hx
    have hi : x ∈ Icc u v := interior_subset hx
    exact score_hasDerivAt C k l (hu.trans_le hi.1) (hi.2.trans_lt hv)
  have ant := antitoneOn_of_deriv_nonpos (convex_Icc u v) hc
    (fun x hx => (hh x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hh x hx).deriv]
      have hi : x ∈ Icc u v := interior_subset hx
      have hp : 0 < x := hu.trans_le hi.1
      have hp1 : x < 1 := hi.2.trans_lt hv
      have hnx : (k+l)*x ≤ k := (mul_le_mul_of_nonneg_left hi.2 hkl).trans hside
      have he : l/(1-x) ≤ k/x := by
        apply (div_le_div_iff₀ (sub_pos.mpr hp1) hp).2
        linarith only [hnx]
      calc
        -k/x+l/(1-x) = l/(1-x)-k/x := by rw [neg_div]; ring
        _ ≤ 0 := sub_nonpos.mpr he)
  exact ant ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv

noncomputable def binScore (n k : Nat) (p : ℝ) : ℝ :=
    scoreFun ((k:ℝ)*log ((k:ℝ)/(n:ℝ)) +
      ((n-k:Nat):ℝ)*log (((n-k:Nat):ℝ)/(n:ℝ))) (k:ℝ) ((n-k:Nat):ℝ) p

theorem binScore_antitone {n k : Nat} (hk : k ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) (hs : (n:ℝ)*q ≤ k) :
    binScore n k q ≤ binScore n k p := by
  have he : (k:ℝ)+((n-k:Nat):ℝ) = n := by exact_mod_cast Nat.add_sub_of_le hk
  apply score_antitone_pair
  · rw [he]; positivity
  · exact hp
  · exact hpq
  · exact hq
  · rwa [he]

theorem binScore_at_fitted {n k : Nat} (hn : 0 < n) (hk : k ≤ n) :
    binScore n k ((k:ℝ)/(n:ℝ)) = 0 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hrat : ((n-k:Nat):ℝ)/(n:ℝ) = 1-(k:ℝ)/(n:ℝ) := by
    rw [Nat.cast_sub hk]
    field_simp [hn']
  unfold binScore scoreFun
  rw [hrat]
  ring

theorem binScore_nonneg_signed {n k : Nat} (hn : 0 < n) (hk : k ≤ n)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hs : (n:ℝ)*p ≤ k) : 0 ≤ binScore n k p := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  by_cases he : k = n
  · subst k
    have hlog : log p ≤ 0 := Real.log_nonpos hp.le hp1.le
    simpa [binScore,scoreFun,hn'.ne'] using neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hn'.le hlog)
  · have hlt : k < n := lt_of_le_of_ne hk he
    have hkr : (k:ℝ) < n := by exact_mod_cast hlt
    have hq : (k:ℝ)/(n:ℝ) < 1 := (div_lt_one hn').2 hkr
    have hpq : p ≤ (k:ℝ)/(n:ℝ) := (le_div_iff₀ hn').2 (by simpa [mul_comm] using hs)
    have hN : (n:ℝ)*((k:ℝ)/(n:ℝ)) ≤ k := by
      have hEq : (n:ℝ)*((k:ℝ)/(n:ℝ)) = k := by field_simp [hn'.ne']
      exact hEq.le
    rw [← binScore_at_fitted hn hk]
    exact binScore_antitone hk hp hpq hq hN

#print axioms score_antitone_pair
#print axioms binScore_antitone
#print axioms binScore_at_fitted
#print axioms binScore_nonneg_signed
end SharpKL
