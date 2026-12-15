import MathProofs.CubeParity.Seeds

/-!
# Scaling and changing a single weight

The designated unit survives scaling as a weight d. Together with the
changed weight da + ε it forces primitivity, even if that weight is zero.
-/

namespace CubeParity

variable {X : Type} {d a R b n : ℕ} {ε : ℤ} {s : Multiset ℕ}

private def scale (d : ℕ) (s : Multiset ℕ) := s.map (d * ·)

private theorem scale_sq (d : ℕ) (s : Multiset ℕ) :
    weightSq (scale d s) = d ^ 2 * weightSq s := by
  induction s using Multiset.induction_on with
  | empty => simp [scale]
  | cons a t ih =>
    rw [show scale d (a ::ₘ t) = (d * a) ::ₘ scale d t by simp [scale]]
    rw [weightSq_cons, weightSq_cons, ih]
    ring

private def scaled (d : ℕ) (L : Terms X) : Terms X := L.map fun p => (d * p.1, p.2)

private theorem scaled_field (d : ℕ) (L : Terms X) (x : X) :
    field (scaled d L) x = d * field L x := by
  induction L with
  | nil => simp [field, scaled]
  | cons p l ih =>
    change field ((d * p.1, p.2) :: scaled d l) x = _
    rw [field_cons, field_cons, ih]
    push_cast
    ring

private theorem change_weight (h : Realizes (a ::ₘ s) (fun z => z = R))
    (hb : (b : ℤ) = (d : ℤ) * a + ε) (he : ε = 1 ∨ ε = -1) :
    Realizes (b ::ₘ scale d s) (fun z => z = (d : ℤ) * R - 1 ∨ z = (d : ℤ) * R + 1) := by
  obtain ⟨X,hX,L,hw,hc,hf⟩ := h
  obtain ⟨p,l,hl,hp⟩ := take_weight hw
  obtain ⟨h₀,h₁⟩ := compatible_cons.mp (perm_compatible hp hc)
  refine ⟨X,hX,(b,p) :: scaled d l, ?_, ?_, ?_⟩
  · rw [weights_cons, ← hl]
    simp [weights, scaled, scale, Function.comp_def]
  · apply compatible_cons.mpr
    refine ⟨?_, List.pairwise_map.mpr h₁⟩
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact h₀ q hq
  · intro x
    have e := hf x
    rw [perm_field hp, field_cons] at e
    rw [field_cons, scaled_field]
    change (a : ℤ) * p.sign x + field l x = R at e
    have hd : (b : ℤ) * p.sign x + d * field l x = (d : ℤ) * R + ε * p.sign x := by
      rw [hb, ← e]
      ring
    rw [hd]
    rcases he with rfl | rfl <;> rcases p.unit x with hu | hu <;> simp [hu, sub_eq_add_neg]

private theorem primitive (s : Multiset ℕ) (hb : (b : ℤ) = (d : ℤ) * a + ε)
    (he : ε = 1 ∨ ε = -1) (m : ℕ) (_ : Odd m) (h : ∀ x ∈ b ::ₘ scale d (1 ::ₘ s), m ∣ x) :
    m = 1 := by
  have h₁ := h b (by simp)
  have h₂ : m ∣ d * a := dvd_mul_of_dvd_left (h d (by simp [scale])) _
  apply Nat.eq_one_of_dvd_one
  rw [← Nat.cast_mul] at hb
  rcases he with rfl | rfl
  · exact (show b - d * a = 1 by omega) ▸ Nat.dvd_sub h₁ h₂
  · exact (show d * a - b = 1 by omega) ▸ Nat.dvd_sub h₂ h₁

/-- Signings in the perturbed dimension, including the unit decrement. -/
theorem Seed.perturb (hs : Seed R a) (hd : 0 < d) (ha : 1 ≤ a) (he : ε = 1 ∨ ε = -1)
    (hn : (n : ℤ) = ((d : ℤ) * R) ^ 2 + 1 + ε * (2 * d * a)) :
    ∃ A : Signing (Fin n), Fully A ∧ Two A ((d : ℤ) * R) := by
  obtain ⟨s,hw,h⟩ := hs
  have hpos : 1 ≤ d * a := Nat.mul_pos hd ha
  let b := ((d : ℤ) * a + ε).toNat
  have hb : (b : ℤ) = (d : ℤ) * a + ε := by
    apply Int.toNat_of_nonneg
    rw [← Nat.cast_mul]
    omega
  have hdim : weightSq (b ::ₘ scale d (1 ::ₘ s)) = n := by
    rw [weightSq_cons, scale_sq]
    rw [weightSq_cons] at hw
    have hw' : (a : ℤ) ^ 2 + ↑(weightSq (1 ::ₘ s)) = (R : ℤ) ^ 2 := by exact_mod_cast hw
    apply Int.ofNat_inj.mp
    push_cast
    rw [hb, hn]
    rcases he with rfl | rfl <;> linear_combination (d : ℤ) ^ 2 * hw'
  rw [← hdim]
  exact (change_weight h hb he).lift (primitive s hb he)

end CubeParity
