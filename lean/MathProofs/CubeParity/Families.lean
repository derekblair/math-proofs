import MathProofs.CubeParity.Perturb
import MathProofs.CubeParity.Bounds

/-!
# Exact dimensions and prescribed-star families

All signings used to attain the bounds are constructed here. The
parameter r in the moment estimate need not be even. A two-field
witness automatically certifies the parity needed by that estimate.
-/

namespace CubeParity

/-- Having a fully frustrated two-field leaf suffices even in even leaf
dimension. In particular we need no hypothesis about positive center edges. -/
theorem exact_two {n : ℕ} {r : ℤ} (hr : 5 ≤ r)
    (h : ∃ A : Signing (Fin n), Fully A ∧ Two A r) : Exact n r := by
  apply exact_of_two hr _ h
  obtain ⟨A,_,ht⟩ := h
  let x : Vertex (Fin n) := fun _ => false
  have hp := degree_mod_two A x
  rw [Fintype.card_fin] at hp
  have := ht x
  omega

/-- If a fully frustrated leaf attains the parity bound, doubling it is
optimal for the star. In fact every maximizing star has zero holes. -/
theorem star_of_mean {n : ℕ} {r : ℤ} (hr : 5 ≤ r) (hp : (n : ℤ) % 2 ≠ r % 2)
    {A : Signing (Fin n)} (hA : Fully A)
    (hm : 2 * r * score A = ((n : ℤ) + r ^ 2 - 1) * 2 ^ n) :
    IsGreatest (Set.range (StarSigning.count (ι := Fin n)))
      (2 * ((n : ℤ) * 2 ^ (n - 1) - negative A)) ∧
    ∀ S : StarSigning (Fin n), 2 * positive A ≤ S.count → S.holes = 0 := by
  have hp' : (Fintype.card (Fin n) : ℤ) % 2 ≠ r % 2 := by simpa using hp
  have ht := (hA.score_eq_iff hp').mp (by simpa using hm)
  have hv := positive_add_negative A
  rw [Fintype.card_fin] at hv
  rw [← hv, add_sub_cancel_right]
  refine ⟨star_two_max hr hp' hA ht, ?_⟩
  intro S hS
  have hl := S.two_field_loss (by omega : 0 < r) hp' hA ht
  have hc : 0 < r ^ 2 - 1 - 4 * r := by nlinarith
  have hh : 0 ≤ S.holes := Finset.sum_nonneg fun _ _ => by split <;> norm_num
  have h₁ : 0 ≤ 4 * r * (S.count - 2 * positive A) :=
    mul_nonneg (by omega) (sub_nonneg.mpr hS)
  by_contra hn
  have := mul_pos hc (lt_of_le_of_ne hh (Ne.symm hn))
  omega

/-- Both perturbation families. The scale d may be any positive integer.
The last alternative uses the Hamming code on 2^(k+1) - 1 coordinates. -/
theorem weighted_family {k d a n : ℕ} {ε : ℤ}
    (hk : 3 ≤ k) (hd : 0 < d) (ha : 1 ≤ a)
    (hb : a ≤ 3 * 2 ^ (k - 3) ∨ a = 2 ^ k - 1) (he : ε = 1 ∨ ε = -1)
    (hn : (n : ℤ) = ((d : ℤ) * 2 ^ k) ^ 2 + 1 + ε * (2 * d * a)) :
    Exact n ((d : ℤ) * 2 ^ k) := by
  have hs : Seed (2 ^ k) a := by
    rcases hb with hb | rfl
    · exact dyadic_seed hk ha hb
    · exact heavy_seed k
  have h₀ : 8 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  have h₁ : 5 ≤ d * 2 ^ k := by nlinarith
  have ht := hs.perturb hd ha he (n := n) (by push_cast; exact hn)
  push_cast at ht
  exact exact_two (by exact_mod_cast h₁) ht

/-- In odd leaf dimension the star maximum is twice the total number of
leaf edges less twice the frustration index. The minimum exists for every n. -/
theorem star_even {n : ℕ} (hn : Odd n) :
    ∃ F : ℤ, IsLeast {k | ∃ A : Signing (Fin n), Fully A ∧ negative A = k} F ∧
      IsGreatest (Set.range (StarSigning.count (ι := Fin n)))
        (2 * ((n : ℤ) * 2 ^ (n - 1) - F)) := by
  let P := fun k => ∃ A : Signing (Fin n), Fully A ∧ negative A = k
  have lb : ∃ b : ℤ, ∀ k, P k → b ≤ k := by
    refine ⟨0, ?_⟩
    rintro _ ⟨A,_,rfl⟩
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num
  obtain ⟨A,hA⟩ := exists_fully (Fin n)
  obtain ⟨F,⟨B,hB,rfl⟩,hm⟩ := Int.exists_least_of_bdd lb ⟨_,A,hA,rfl⟩
  refine ⟨_, ⟨⟨B,hB,rfl⟩, fun _ h => hm _ h⟩, ?_⟩
  simpa using star_of_min (by simpa using hn) hB (fun C hC => hm _ ⟨C,hC,rfl⟩)

/-- A weight r and an anticommuting unit axis have fields r ± 1. -/
theorem exact_square_plus_one {r : ℕ} (hr : 5 ≤ r) : Exact (r ^ 2 + 1) r := by
  let p := plusAxis.extend Bool.not Bool.not_not
  have h : Realizes (r ::ₘ 1 ::ₘ 0) (fun z => z = (r : ℤ) - 1 ∨ z = (r : ℤ) + 1) := by
    refine ⟨Unit × Bool, inferInstance, [(r,p), (1,Axis.extra Unit)], rfl, ?_, ?_⟩
    · simpa [Compatible, p] using Axis.anti_extra plusAxis
    · rintro ⟨x,b⟩
      cases b <;> simp [field, p, plusAxis, Axis.extend, Axis.extra, sub_eq_add_neg]
  have ht := h.lift (by
    intro m _ hm
    exact Nat.eq_one_of_dvd_one (hm 1 (by simp)))
  rw [show weightSq (r ::ₘ 1 ::ₘ 0) = r ^ 2 + 1 by simp] at ht
  exact exact_two (by omega) ht

/-- The star on r²+2 axes, with no restriction on the parity of r. -/
theorem star_square_plus_one {r : ℕ} (hr : 5 ≤ r) :
    IsGreatest (Set.range (StarSigning.count (ι := Fin (r ^ 2 + 1))))
      (((r : ℤ) ^ 2 + r + 1) * 2 ^ (r ^ 2)) := by
  obtain ⟨_, B, _, _, _, _, hS, _, hB, _⟩ := exact_square_plus_one hr
  have he : ((r : ℤ) ^ 2 + r + 1) * 2 ^ (r ^ 2) = 2 * B := by
    rw [pow_succ] at hB
    push_cast at hB
    apply mul_left_cancel₀ (show 4 * (r : ℤ) ≠ 0 by positivity)
    linear_combination -hB
  rw [he]
  exact hS

/-- Power-of-four leaves give odd-dimensional star maxima, including Q₅. -/
theorem star_power_four {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest (Set.range (StarSigning.count (ι := Fin (4 ^ k))))
      (((4 : ℤ) ^ k + 2 ^ k) * 2 ^ (4 ^ k - 1)) := by
  have ht := (one_weight _).refine (refine_pow_two k) |>.to_cube
  have hs : (2 ^ k : ℕ) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  rw [weightSq_single, hs] at ht
  have h₂ : 2 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  have h := star_square (r := ((2 ^ k : ℕ) : ℤ)) (by omega) (by exact_mod_cast hs.symm) ht
  simpa using h

end CubeParity
