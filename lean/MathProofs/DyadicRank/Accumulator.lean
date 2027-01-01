import MathProofs.DyadicRank.SieveBudget

/-! A single signed magnitude bound works throughout the recursion.
The subset bound includes every partial sum in any enumeration order. -/
noncomputable section
namespace DyadicRank.Sieve
open Finset Hier
variable {V : Type}

def safe (C : ℕ) : (p : ℕ) → (Fin p → Weight V) → (List (Weight V) → ℤ) → Prop
  | 0, _, f => |f []| ≤ (C:ℤ)
  | p+1, w, f =>
    let a := fun i : Fin p => visit (· - ·) p (merge w i) f
    |visit (· - ·) (p+1) w f| ≤ (C:ℤ) ∧
      (∀ s : Finset (Fin p), |∑ i ∈ s, a i| ≤ (C:ℤ)) ∧
      safe C p (fun i => w i.succ) (fun zs => f (w 0 :: zs)) ∧
      ∀ i, safe C p (merge w i) f

theorem subtotals (p M B C : ℕ) (w : Fin p → Weight V) (hm : 1 ≤ M)
    (hw : ∀ i, small M (w i)) (f : List (Weight V) → ℤ) (hc : p.factorial * B ≤ C)
    (hf : ∀ zs, zs.length ≤ p → (∀ z ∈ zs, small (envelope M p) z) → |f zs| ≤ (B:ℤ)) :
    |visit (· - ·) p w f| ≤ (p.factorial:ℤ)*B ∧ safe C p w f := by
  induction p generalizing M f with
  | zero =>
    have he := hf [] le_rfl (by simp)
    simp only [Nat.factorial_zero, one_mul] at hc
    exact ⟨by simpa [visit] using he, he.trans (Int.ofNat_le.mpr hc)⟩
  | succ p ih =>
    have hi : 1 ≤ M^2 := one_le_pow₀ hm
    have hc' : p.factorial * B ≤ C := by
      rw [Nat.factorial_succ, mul_assoc] at hc
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hc
    obtain ⟨ha,hs⟩ := ih (M^2) (fun i => w i.succ) hi (fun i => smaller _ _ (hw _))
      (fun zs => f (w 0 :: zs)) hc' (by
        intro zs hz hh
        rw [level] at hh
        have h₀ : small (envelope M (p+1)) (w 0) := fun x =>
          (hw 0 x).trans (Int.ofNat_le.mpr (initial _ _ hm))
        exact hf (w 0 :: zs) (by simpa using hz) (by simpa using And.intro h₀ hh))
    have hi' (i : Fin p) := ih (M^2) (merge w i) hi (merge_small M hm w hw i) f hc' (by
      intro zs hz hh
      rw [level] at hh
      exact hf zs (by omega) hh)
    have hu (s : Finset (Fin p)) :
        |∑ i ∈ s, visit (· - ·) p (merge w i) f| ≤ (p:ℤ)*((p.factorial:ℤ)*B) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (hi' i).1).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by simpa using card_le_univ s))
        (by positivity)
    have he : |visit (· - ·) (p+1) w f| ≤ ((p+1).factorial:ℤ)*B := by
      rw [visit]
      refine (abs_sub _ _).trans ((add_le_add ha (hu univ)).trans_eq ?_)
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hd : ((p+1).factorial:ℤ)*B ≤ C := by exact_mod_cast hc
    rw [safe]
    refine ⟨he, he.trans hd, fun s => (hu s).trans (le_trans ?_ hd), hs, fun i => (hi' i).2⟩
    rw [Nat.factorial_succ]
    push_cast
    nlinarith [show 0 ≤ (p.factorial:ℤ)*B by positivity]

def ceiling (n M p : ℕ) := (n*envelope M p+1)^(2+p)

theorem accumulator [Fintype V] [DecidableEq V] (o : Order V) (N : V → List V) (R M : ℕ)
    (u v : Weight V) {p : ℕ} (w : Fin p → Weight V) (hm : 1 ≤ M)
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    safe (p.factorial * ceiling (Fintype.card V) M p) p w
      (fun zs => exactOn false o N R (envelope M p) (paths zs) u v) := by
  refine (subtotals p M (ceiling (Fintype.card V) M p) _ w hm hw _ le_rfl ?_).2
  intro zs hz hs
  have h₁ : small (envelope M p) u := fun x => (hu x).trans (Int.ofNat_le.mpr (initial _ _ hm))
  have h₂ : small (envelope M p) v := fun x => (hv x).trans (Int.ofNat_le.mpr (initial _ _ hm))
  have hh : ∀ ws ∈ paths zs, ∀ z ∈ ws, ∀ x, |z x| ≤ (envelope M p:ℤ) := by
    intro ws hm z he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    rw [List.mem_singleton.mp he]
    exact hs a ha
  rw [exactOn_eq _ _ _ _ _ _ _ _ h₁ h₂ hh]
  refine (masked_bound _ _ _ _ _ _ h₁ h₂ hh).trans (Int.ofNat_le.mpr ?_)
  have he : roles (paths zs) = 2+zs.length := congrArg (2 + ·) (path_count zs)
  rw [he, ceiling]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_left hz _))

end DyadicRank.Sieve
