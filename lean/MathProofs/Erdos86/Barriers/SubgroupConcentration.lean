import MathProofs.Erdos86.Barriers.AlmostInteger

/-!
# Concentration on a subgroup (Green–Sanders, §5)

Proposition 5.1 of Green and Sanders, *Boolean functions with small spectral norm* (numbering of
arXiv:math/0605524v2): an `ε`-almost integer-valued `f` with `‖f‖_A ≤ M`, `ε` small in terms of
`M` and `f_ℤ ≠ 0`, has a subgroup `H` with `|H| ≥ c(M) Σₓ |f_ℤ(x)|` on one of whose cosets the
average of `f` is at least `c(M)` in absolute value.

* `card_le_three_mul_anorm_sq`: a function supported on an `𝔽₂`-independent set `T` and at least
  one there has `|T| ≤ 3 ‖w‖_A²` (the Hölder and fourth-moment step of their proof).
* `isArithConnected_support`: hence the support of `f_ℤ` is `m`-arithmetically connected (their
  Definition 5.2) once `m > 12 M⁴`.
* `exists_large_avg`: the final Plancherel step.
* `concentration`: Proposition 5.1, from their Lemma 5.3 (`ArithConnectedConcentration`), which
  enters as a hypothesis here and is proved in `ArithConcentration`.
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset

/-! ### Hölder's inequality in the form used by Green and Sanders -/

/-- The algebra behind `(Σ X²)³ ≤ (Σ |X|)² Σ X⁴`. -/
lemma cube_le_of_cauchySchwarz {a1 a2 a3 a4 : ℝ} (ha2 : 0 ≤ a2) (ha4 : 0 ≤ a4)
    (h1 : a2 ^ 2 ≤ a1 * a3) (h2 : a3 ^ 2 ≤ a2 * a4) : a2 ^ 3 ≤ a1 ^ 2 * a4 := by
  rcases ha2.eq_or_lt with h0 | h0
  · rw [← h0]
    nlinarith [mul_nonneg (sq_nonneg a1) ha4]
  · have h3 : a2 ^ 4 ≤ a1 ^ 2 * (a2 * a4) := by
      calc a2 ^ 4 = (a2 ^ 2) ^ 2 := by ring
        _ ≤ (a1 * a3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = a1 ^ 2 * a3 ^ 2 := by ring
        _ ≤ a1 ^ 2 * (a2 * a4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have h4 : a2 ^ 3 * a2 ≤ (a1 ^ 2 * a4) * a2 := by nlinarith
    exact le_of_mul_le_mul_right h4 h0

/-- **Hölder's inequality** `‖φ‖₁ ≥ ‖φ‖₂³ / ‖φ‖₄²`, squared: `(Σ X²)³ ≤ (Σ |X|)² Σ X⁴`. -/
lemma sum_sq_cube_le {α : Type} (s : Finset α) (X : α → ℝ) :
    (∑ r ∈ s, X r ^ 2) ^ 3 ≤ (∑ r ∈ s, |X r|) ^ 2 * ∑ r ∈ s, X r ^ 4 := by
  have h1 : (∑ r ∈ s, X r ^ 2) ^ 2 ≤ (∑ r ∈ s, |X r|) * ∑ r ∈ s, |X r| ^ 3 := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun r => Real.sqrt |X r|)
      (fun r => Real.sqrt |X r| * |X r|)
    have e1 : ∀ r, Real.sqrt |X r| * (Real.sqrt |X r| * |X r|) = X r ^ 2 := by
      intro r
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have e2 : ∀ r, Real.sqrt |X r| ^ 2 = |X r| := fun r => Real.sq_sqrt (abs_nonneg _)
    have e3 : ∀ r, (Real.sqrt |X r| * |X r|) ^ 2 = |X r| ^ 3 := by
      intro r
      rw [mul_pow, e2]
      ring
    simp only [e1, e2, e3] at h
    exact h
  have h2 : (∑ r ∈ s, |X r| ^ 3) ^ 2 ≤ (∑ r ∈ s, X r ^ 2) * ∑ r ∈ s, X r ^ 4 := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun r => |X r|) (fun r => X r ^ 2)
    have e1 : ∀ r, |X r| * X r ^ 2 = |X r| ^ 3 := by
      intro r
      rw [← sq_abs (X r)]
      ring
    have e2 : ∀ r, (X r ^ 2) ^ 2 = X r ^ 4 := fun r => by ring
    simp only [e1, sq_abs, e2] at h
    exact h
  exact cube_le_of_cauchySchwarz (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => by positivity) h1 h2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Subset sums and independence over `𝔽₂` -/

omit [DecidableEq ι] in
/-- Over `𝔽₂`, the sum over a symmetric difference is the sum of the two sums. -/
lemma sum_symmDiff_V (S S' : Finset (V ι)) :
    ∑ x ∈ symmDiff S S', x = ∑ x ∈ S, x + ∑ x ∈ S', x := by
  have h1 : ∑ x ∈ S, x = ∑ x ∈ S \ S', x + ∑ x ∈ S ∩ S', x := by
    rw [← sum_union (disjoint_sdiff_inter S S'), sdiff_union_inter]
  have h2 : ∑ x ∈ S', x = ∑ x ∈ S' \ S, x + ∑ x ∈ S ∩ S', x := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter S' S), sdiff_union_inter]
  rw [symmDiff_def, sup_eq_union, sum_union disjoint_sdiff_sdiff, h1, h2,
    add_add_add_comm, add_self_V, add_zero]

/-- The subgroup of all subset sums of `T`. -/
def spanSub (T : Finset (V ι)) : Sub ι where
  carrier := T.powerset.image fun S => ∑ x ∈ S, x
  zero_mem := mem_image.2 ⟨∅, empty_mem_powerset T, sum_empty⟩
  add_mem := by
    intro x hx y hy
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hx
    obtain ⟨S', hS', rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨symmDiff S S', mem_powerset.2 fun z hz => ?_, sum_symmDiff_V S S'⟩
    rcases mem_symmDiff.1 hz with ⟨h, _⟩ | ⟨h, _⟩
    · exact mem_powerset.1 hS h
    · exact mem_powerset.1 hS' h

/-- The span of `T` consists of the subset sums of `T`. -/
lemma mem_spanSub {T : Finset (V ι)} {x : V ι} :
    x ∈ (spanSub T).carrier ↔ ∃ S ⊆ T, ∑ y ∈ S, y = x := by
  simp only [spanSub, mem_image, mem_powerset]

/-- `T` lies in its span. -/
lemma subset_spanSub (T : Finset (V ι)) : T ⊆ (spanSub T).carrier := fun a ha =>
  mem_image.2 ⟨{a}, mem_powerset.2 (singleton_subset_iff.2 ha), sum_singleton _ _⟩

/-- The span of `T` has at most `2^|T|` elements. -/
lemma card_spanSub_le (T : Finset (V ι)) : (spanSub T).carrier.card ≤ 2 ^ T.card :=
  card_image_le.trans (card_powerset T).le

omit [Fintype ι] [DecidableEq ι] in
/-- `T` is linearly independent over `𝔽₂`: no nonempty subset of `T` sums to zero. -/
def IndepF2 (T : Finset (V ι)) : Prop := ∀ S ⊆ T, S.Nonempty → ∑ x ∈ S, x ≠ 0

/-- **Arithmetic connectedness** (Green–Sanders, Definition 5.2; their standing assumption
`0 ∉ A` is imposed separately where it is used): any `m` distinct elements of `A` are linearly
dependent, or their span contains a further element of `A`. -/
def IsArithConnected (m : ℕ) (A : Finset (V ι)) : Prop :=
  ∀ T ⊆ A, T.card = m → ¬ IndepF2 T ∨ ∃ a ∈ A, a ∉ T ∧ a ∈ (spanSub T).carrier

omit [DecidableEq ι] in
/-- Four elements of an independent set with zero sum pair up. -/
lemma pairing {T : Finset (V ι)} (hT : IndepF2 T) {a b c d : V ι} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hd : d ∈ T) (h : a + b + c + d = 0) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hab : a = b
  · refine Or.inl ⟨hab, add_eq_zero_iff_V.1 ?_⟩
    rw [← hab, add_self_V, zero_add] at h
    exact h
  by_cases hac : a = c
  · refine Or.inr (Or.inl ⟨hac, add_eq_zero_iff_V.1 ?_⟩)
    rw [← hac, add_right_comm a b a, add_self_V, zero_add] at h
    exact h
  by_cases had : a = d
  · refine Or.inr (Or.inr ⟨had, add_eq_zero_iff_V.1 ?_⟩)
    rw [← had] at h
    have e : a + b + c + a = b + c := by
      rw [add_comm (a + b + c) a, ← add_assoc, ← add_assoc, add_self_V, zero_add]
    rw [e] at h
    exact h
  exfalso
  by_cases hbc : b = c
  · rw [← hbc, add_add_cancel_V] at h
    exact had (add_eq_zero_iff_V.1 h)
  by_cases hbd : b = d
  · rw [← hbd] at h
    have e : a + b + c + b = a + c := by rw [add_right_comm, add_add_cancel_V]
    rw [e] at h
    exact hac (add_eq_zero_iff_V.1 h)
  by_cases hcd : c = d
  · rw [← hcd, add_add_cancel_V] at h
    exact hab (add_eq_zero_iff_V.1 h)
  have hS : ∑ x ∈ ({a, b, c, d} : Finset (V ι)), x = a + b + c + d := by
    rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
      sum_insert (by simp [hcd]), sum_singleton]
    abel
  refine hT {a, b, c, d} ?_ ⟨a, mem_insert_self _ _⟩ (hS.trans h)
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-! ### The fourth-moment lower bound for independent supports -/

/-- The Fourier coefficients of a function supported on `T`. -/
lemma fhat_of_support {T : Finset (V ι)} {w : V ι → ℝ} (hw : ∀ x, x ∉ T → w x = 0) (r : V ι) :
    fhat w r = (∑ a ∈ T, w a * chi r a) / Fintype.card (V ι) := by
  rw [fhat]
  congr 1
  symm
  refine sum_subset (subset_univ T) fun x _ hx => ?_
  rw [hw x hx, zero_mul]

/-- **Orthogonality of characters**: `Σ_r χ_r(a) χ_r(b)` is `|V|` if `a = b` and `0` otherwise. -/
lemma sum_chi_mul_chi (a b : V ι) :
    ∑ r, chi r a * chi r b = if a = b then (Fintype.card (V ι) : ℝ) else 0 := by
  simp_rw [← chi_add_right]
  rw [sum_chi_left]
  simp only [add_eq_zero_iff_V]

/-- **Parseval** for a character sum. -/
lemma sum_sq_charSum (T : Finset (V ι)) (w : V ι → ℝ) :
    ∑ r, (∑ a ∈ T, w a * chi r a) ^ 2 = Fintype.card (V ι) * ∑ a ∈ T, w a ^ 2 := by
  calc ∑ r, (∑ a ∈ T, w a * chi r a) ^ 2
      = ∑ r, ∑ a ∈ T, ∑ b ∈ T, w a * w b * (chi r a * chi r b) := by
        refine sum_congr rfl fun r _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = ∑ a ∈ T, ∑ b ∈ T, w a * w b * ∑ r, chi r a * chi r b := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun b _ => by rw [mul_sum]
    _ = Fintype.card (V ι) * ∑ a ∈ T, w a ^ 2 := by
        simp only [sum_chi_mul_chi, mul_ite, mul_zero]
        rw [mul_sum]
        refine sum_congr rfl fun a ha => ?_
        rw [sum_ite_eq]
        simp only [ha, ite_true]
        ring

/-- **The fourth moment** of a character sum over an independent set: only the three pairings
`a₁ = a₂, a₃ = a₄`; `a₁ = a₃, a₂ = a₄`; `a₁ = a₄, a₂ = a₃` contribute. -/
lemma sum_pow_four_charSum_le {T : Finset (V ι)} (hT : IndepF2 T) {w : V ι → ℝ}
    (hw : ∀ a ∈ T, 0 ≤ w a) :
    ∑ r, (∑ a ∈ T, w a * chi r a) ^ 4 ≤
      3 * Fintype.card (V ι) * (∑ a ∈ T, w a ^ 2) ^ 2 := by
  have hsq : ∀ r, (∑ a ∈ T, w a * chi r a) ^ 2 =
      ∑ p ∈ T ×ˢ T, w p.1 * w p.2 * chi r (p.1 + p.2) := by
    intro r
    rw [sq, sum_mul_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    show w a * chi r a * (w b * chi r b) = w a * w b * chi r (a + b)
    rw [chi_add_right]
    ring
  have h4 : ∀ r, (∑ a ∈ T, w a * chi r a) ^ 4 =
      ∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
        (chi r (p.1 + p.2) * chi r (q.1 + q.2)) := by
    intro r
    have e : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
    rw [e, hsq, sq, sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have hmain : ∑ r, (∑ a ∈ T, w a * chi r a) ^ 4 =
      ∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
        (if p.1 + p.2 = q.1 + q.2 then (Fintype.card (V ι) : ℝ) else 0) := by
    simp only [h4]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, sum_chi_mul_chi]
  have hpair : ∀ p ∈ T ×ˢ T, ∀ q ∈ T ×ˢ T,
      w p.1 * w p.2 * (w q.1 * w q.2) *
          (if p.1 + p.2 = q.1 + q.2 then (Fintype.card (V ι) : ℝ) else 0) ≤
        Fintype.card (V ι) * (w p.1 * w p.2 * (w q.1 * w q.2) *
          ((if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) + (if p = q then 1 else 0) +
            (if q = p.swap then 1 else 0))) := by
    intro p hp q hq
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨hq1, hq2⟩ := mem_product.1 hq
    have hW : 0 ≤ w p.1 * w p.2 * (w q.1 * w q.2) :=
      mul_nonneg (mul_nonneg (hw _ hp1) (hw _ hp2)) (mul_nonneg (hw _ hq1) (hw _ hq2))
    have hN : (0 : ℝ) ≤ Fintype.card (V ι) := Nat.cast_nonneg _
    have i1 : (0 : ℝ) ≤ if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by split_ifs <;> norm_num
    have i2 : (0 : ℝ) ≤ if p = q then 1 else 0 := by split_ifs <;> norm_num
    have i3 : (0 : ℝ) ≤ if q = p.swap then 1 else 0 := by split_ifs <;> norm_num
    by_cases h0 : p.1 + p.2 = q.1 + q.2
    · have hz : p.1 + p.2 + q.1 + q.2 = 0 := by
        rw [add_assoc (p.1 + p.2), h0, add_self_V]
      have hone : (1 : ℝ) ≤ (if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) +
          (if p = q then 1 else 0) + (if q = p.swap then 1 else 0) := by
        rcases pairing hT hp1 hp2 hq1 hq2 hz with h | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [ite_eq_left h]
          linarith
        · rw [ite_eq_left (Prod.ext e1 e2 : p = q)]
          linarith
        · rw [ite_eq_left (Prod.ext e2.symm e1.symm : q = p.swap)]
          linarith
      rw [ite_eq_left h0]
      nlinarith [mul_le_mul_of_nonneg_left hone (mul_nonneg hN hW)]
    · rw [ite_eq_right h0, mul_zero]
      exact mul_nonneg hN (mul_nonneg hW (by linarith))
  have hA : ∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
      (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℝ) else 0) = (∑ a ∈ T, w a ^ 2) ^ 2 := by
    have e : ∀ p q : V ι × V ι, w p.1 * w p.2 * (w q.1 * w q.2) *
        (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℝ) else 0) =
        (if p.1 = p.2 then w p.1 * w p.2 else 0) * (if q.1 = q.2 then w q.1 * w q.2 else 0) := by
      intro p q
      by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]
    simp only [e, ← mul_sum, ← sum_mul]
    have hd : ∑ p ∈ T ×ˢ T, (if p.1 = p.2 then w p.1 * w p.2 else 0) = ∑ a ∈ T, w a ^ 2 := by
      rw [sum_product]
      refine sum_congr rfl fun a ha => ?_
      show ∑ y ∈ T, (if a = y then w a * w y else 0) = w a ^ 2
      rw [sum_ite_eq]
      simp [ha, sq]
    rw [hd, sq]
  have hB : ∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
      (if p = q then (1 : ℝ) else 0) = (∑ a ∈ T, w a ^ 2) ^ 2 := by
    have e : ∀ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
        (if p = q then (1 : ℝ) else 0) = (w p.1 * w p.2) ^ 2 := by
      intro p hp
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq]
      simp only [hp, ite_true]
      ring
    rw [sum_congr rfl e, sum_product, sq, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    show (w a * w b) ^ 2 = w a ^ 2 * w b ^ 2
    ring
  have hC : ∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
      (if q = p.swap then (1 : ℝ) else 0) = (∑ a ∈ T, w a ^ 2) ^ 2 := by
    have e : ∀ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
        (if q = p.swap then (1 : ℝ) else 0) = (w p.1 * w p.2) ^ 2 := by
      intro p hp
      have hsw : p.swap ∈ T ×ˢ T :=
        mem_product.2 ⟨(mem_product.1 hp).2, (mem_product.1 hp).1⟩
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq']
      simp only [hsw, ite_true, Prod.fst_swap, Prod.snd_swap]
      ring
    rw [sum_congr rfl e, sum_product, sq, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    show (w a * w b) ^ 2 = w a ^ 2 * w b ^ 2
    ring
  calc ∑ r, (∑ a ∈ T, w a * chi r a) ^ 4
      = ∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
          (if p.1 + p.2 = q.1 + q.2 then (Fintype.card (V ι) : ℝ) else 0) := hmain
    _ ≤ ∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, Fintype.card (V ι) * (w p.1 * w p.2 * (w q.1 * w q.2) *
          ((if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) + (if p = q then 1 else 0) +
            (if q = p.swap then 1 else 0))) :=
        sum_le_sum fun p hp => sum_le_sum fun q hq => hpair p hp q hq
    _ = Fintype.card (V ι) *
          ((∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
              (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℝ) else 0)) +
            (∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
              (if p = q then (1 : ℝ) else 0)) +
            (∑ p ∈ T ×ˢ T, ∑ q ∈ T ×ˢ T, w p.1 * w p.2 * (w q.1 * w q.2) *
              (if q = p.swap then (1 : ℝ) else 0))) := by
        simp only [mul_add, sum_add_distrib, ← mul_sum]
    _ = 3 * Fintype.card (V ι) * (∑ a ∈ T, w a ^ 2) ^ 2 := by
        rw [hA, hB, hC]
        ring

/-- **The Hölder step of Proposition 5.1**: a function supported on an independent set `T` and at
least one there has `|T| ≤ 3 ‖w‖_A²`. -/
theorem card_le_three_mul_anorm_sq {T : Finset (V ι)} (hT : IndepF2 T) {w : V ι → ℝ}
    (hw1 : ∀ a ∈ T, 1 ≤ w a) (hw0 : ∀ x, x ∉ T → w x = 0) :
    (T.card : ℝ) ≤ 3 * anorm w ^ 2 := by
  obtain ⟨X, hX⟩ : ∃ X : V ι → ℝ, X = fun r => ∑ a ∈ T, w a * chi r a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ a ∈ T, w a ^ 2 := ⟨_, rfl⟩
  have hN := cardV_pos (ι := ι)
  have hsT : (T.card : ℝ) ≤ s := by
    rw [card_eq_sum_ones, Nat.cast_sum, hs]
    refine sum_le_sum fun a ha => ?_
    have := hw1 a ha
    rw [Nat.cast_one]
    nlinarith
  have ha1 : ∑ r, |X r| = Fintype.card (V ι) * anorm w := by
    rw [anorm, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [fhat_of_support hw0, abs_div, abs_of_pos hN, hX]
    field_simp
  have h2 : ∑ r, X r ^ 2 = Fintype.card (V ι) * s := by
    rw [hX, hs]
    exact sum_sq_charSum T w
  have h4 : ∑ r, X r ^ 4 ≤ 3 * Fintype.card (V ι) * s ^ 2 := by
    rw [hX, hs]
    exact sum_pow_four_charSum_le hT fun a ha => le_trans zero_le_one (hw1 a ha)
  have hH := sum_sq_cube_le univ X
  rw [h2, ha1] at hH
  rcases (le_trans (Nat.cast_nonneg _) hsT).eq_or_lt with hs0 | hs0
  · rw [← hs0] at hsT
    nlinarith [sq_nonneg (anorm w)]
  · have h5 : (Fintype.card (V ι) * s) ^ 3 ≤
        (Fintype.card (V ι) * anorm w) ^ 2 * (3 * Fintype.card (V ι) * s ^ 2) :=
      hH.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
    have h6 : s * ((Fintype.card (V ι) : ℝ) ^ 3 * s ^ 2) ≤
        3 * anorm w ^ 2 * ((Fintype.card (V ι) : ℝ) ^ 3 * s ^ 2) := by
      nlinarith
    have h7 := le_of_mul_le_mul_right h6 (mul_pos (pow_pos hN 3) (pow_pos hs0 2))
    linarith

/-! ### The support of `f_ℤ` is arithmetically connected -/

/-- **The support of `f_ℤ` is `m`-arithmetically connected** (Green–Sanders, proof of
Proposition 5.1), once `m > 12 M⁴` and `2^m (2M + 1) ε ≤ M²`. -/
theorem isArithConnected_support {f : V ι → ℝ} {M ε : ℝ} {m : ℕ} (hM : 0 ≤ M)
    (hfM : anorm f ≤ M) (hε : ε ≤ 1 / 2) (hf : AlmostInt ε f)
    (hεm : 2 ^ m * ((2 * M + 1) * ε) ≤ M ^ 2) (hm : 12 * M ^ 4 < m) :
    IsArithConnected m (univ.filter fun x => round (f x) ≠ 0) := by
  intro T hTA hTm
  by_contra hcon
  obtain ⟨hind, hno⟩ := not_or.mp hcon
  have hind' : IndepF2 T := not_not.mp hind
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hf 0)
  obtain ⟨ind, hind_def⟩ : ∃ ind : V ι → ℝ,
      ind = fun x => if x ∈ (spanSub T).carrier then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : V ι → ℝ, g = fun x => ((round (f x) : ℤ) : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V ι → ℝ, w = fun x => if x ∈ T then g x else 0 := ⟨_, rfl⟩
  -- `g 1_V = w`, because `A ∩ span T = T`
  have hgw : (fun x => g x * ind x) = w := by
    funext x
    simp only [hind_def, hw]
    by_cases hxT : x ∈ T
    · simp [hxT, subset_spanSub T hxT]
    · by_cases hxV : x ∈ (spanSub T).carrier
      · have hxA : x ∉ univ.filter fun x => round (f x) ≠ 0 := fun hxA =>
          hno ⟨x, hxA, hxT, hxV⟩
        have h0 : round (f x) = 0 := by simpa using hxA
        simp [hxT, hxV, hg, h0]
      · simp [hxT, hxV]
  -- the upper bound `‖w‖_A ≤ 2 M²`
  have hbound_h : ∀ x, |f x * f x - g x| ≤ (2 * M + 1) * ε := by
    intro x
    have hfx : |f x| ≤ M := (abs_le_anorm f x).trans hfM
    have hr : |((round (f x) : ℤ) : ℝ)| ≤ M + 1 := by
      have := abs_sub_abs_le_abs_sub ((round (f x) : ℤ) : ℝ) (f x)
      rw [abs_sub_comm] at this
      linarith [hf x]
    have e : f x * f x - g x = (f x - round (f x)) * (f x + round (f x)) := by
      simp only [hg]
      ring
    rw [e, abs_mul]
    have h1 : |f x + round (f x)| ≤ 2 * M + 1 := (abs_add_le _ _).trans (by linarith)
    calc |f x - round (f x)| * |f x + round (f x)| ≤ ε * (2 * M + 1) :=
          mul_le_mul (hf x) h1 (abs_nonneg _) hε0
      _ = (2 * M + 1) * ε := mul_comm _ _
  have hupper : anorm w ≤ 2 * M ^ 2 := by
    have hsplit : w = fun x => f x * f x * ind x - (f x * f x - g x) * ind x := by
      rw [← hgw]
      funext x
      ring
    have hA1 : anorm (fun x => f x * f x * ind x) ≤ M ^ 2 := by
      have h1 := anorm_mul_le (fun x => f x * f x) ind
      have h2 := anorm_mul_le f f
      have hi : anorm ind = 1 := by
        rw [hind_def]
        exact anorm_indicator (spanSub T)
      rw [hi, mul_one] at h1
      calc anorm (fun x => f x * f x * ind x) ≤ anorm (fun x => f x * f x) := h1
        _ ≤ anorm f * anorm f := h2
        _ ≤ M * M := mul_le_mul hfM hfM (anorm_nonneg _) hM
        _ = M ^ 2 := by ring
    have hA2 : anorm (fun x => (f x * f x - g x) * ind x) ≤ 2 ^ m * ((2 * M + 1) * ε) := by
      refine (anorm_le_sum_abs _).trans ?_
      have e : ∀ x, |(f x * f x - g x) * ind x| =
          if x ∈ (spanSub T).carrier then |f x * f x - g x| else 0 := by
        intro x
        rw [hind_def]
        by_cases hx : x ∈ (spanSub T).carrier <;> simp [hx]
      simp only [e]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      calc ∑ x ∈ (spanSub T).carrier, |f x * f x - g x|
          ≤ ∑ _x ∈ (spanSub T).carrier, (2 * M + 1) * ε := sum_le_sum fun x _ => hbound_h x
        _ = (spanSub T).carrier.card * ((2 * M + 1) * ε) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ m * ((2 * M + 1) * ε) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) hε0)
            have h := card_spanSub_le T
            rw [hTm] at h
            exact_mod_cast h
    rw [hsplit]
    exact (anorm_sub_le _ _).trans (by linarith)
  -- the lower bound `|T| ≤ 3 ‖w‖_A²`
  have hlower : (T.card : ℝ) ≤ 3 * anorm w ^ 2 := by
    refine card_le_three_mul_anorm_sq hind' (fun a ha => ?_) (fun x hx => by simp [hw, hx])
    have haA : round (f a) ≠ 0 := by simpa using hTA ha
    have h1 : (1 : ℤ) ≤ round (f a) ^ 2 := by
      have := Int.one_le_abs haA
      nlinarith [sq_abs (round (f a))]
    simp only [hw, ha, ite_true, hg]
    exact_mod_cast h1
  rw [hTm] at hlower
  have h3 : anorm w ^ 2 ≤ (2 * M ^ 2) ^ 2 := pow_le_pow_left₀ (anorm_nonneg _) hupper 2
  nlinarith

/-! ### The final Plancherel step -/

/-- If `f²` has average at least `b` on a coset `y + H'`, then `f` has average at least
`b / (2M)` in absolute value on a coset of a subgroup `H ≤ H'` of index at most two. -/
theorem exists_large_avg {f : V ι → ℝ} {M b : ℝ} (hM : 0 < M) (hfM : anorm f ≤ M) (hb : 0 ≤ b)
    (H' : Sub ι) (y : V ι) (hsum : b * H'.carrier.card ≤ ∑ x ∈ H'.carrier, f (x + y) ^ 2) :
    ∃ H : Sub ι, H.carrier ⊆ H'.carrier ∧ H'.carrier.card ≤ 2 * H.carrier.card ∧
      ∃ x0, b / (2 * M) ≤ |proj (ann H) f x0| := by
  obtain ⟨S, hS⟩ : ∃ S : V ι → ℝ, S = fun r => ∑ x ∈ H'.carrier, f (x + y) * chi r (x + y) :=
    ⟨_, rfl⟩
  have hexp : ∑ x ∈ H'.carrier, f (x + y) ^ 2 = ∑ r, fhat f r * S r := by
    calc ∑ x ∈ H'.carrier, f (x + y) ^ 2
        = ∑ x ∈ H'.carrier, f (x + y) * ∑ r, fhat f r * chi r (x + y) := by
          refine sum_congr rfl fun x _ => ?_
          rw [inversion, sq]
      _ = ∑ r, fhat f r * S r := by
          simp only [mul_sum, hS]
          rw [sum_comm]
          exact sum_congr rfl fun r _ => sum_congr rfl fun x _ => by ring
  obtain ⟨r, -, hr⟩ := exists_max_image univ (fun r => |S r|) univ_nonempty
  have hmain : b * H'.carrier.card ≤ M * |S r| := by
    calc b * H'.carrier.card ≤ ∑ r, fhat f r * S r := hsum.trans hexp.le
      _ ≤ ∑ r', |fhat f r'| * |S r| := by
          refine sum_le_sum fun r' _ => ?_
          calc fhat f r' * S r' ≤ |fhat f r' * S r'| := le_abs_self _
            _ = |fhat f r'| * |S r'| := abs_mul _ _
            _ ≤ |fhat f r'| * |S r| :=
                mul_le_mul_of_nonneg_left (hr r' (mem_univ _)) (abs_nonneg _)
      _ = anorm f * |S r| := by rw [anorm, sum_mul]
      _ ≤ M * |S r| := mul_le_mul_of_nonneg_right hfM (abs_nonneg _)
  -- remove the sign `χ_r(y)`
  have hSr : |S r| = |∑ x ∈ H'.carrier, f (x + y) * chi r x| := by
    have : S r = chi r y * ∑ x ∈ H'.carrier, f (x + y) * chi r x := by
      simp only [hS, mul_sum]
      exact sum_congr rfl fun x _ => by rw [chi_add_right]; ring
    rw [this, abs_mul, abs_chi, one_mul]
  obtain ⟨H, hHdef⟩ : ∃ H : Sub ι, H = H'.inf (Sub.perp r) := ⟨_, rfl⟩
  have hHsub : H.carrier ⊆ H'.carrier := by
    rw [hHdef]
    exact inter_subset_left
  have hcard : H'.carrier.card ≤ 2 * H.carrier.card := by
    rw [hHdef]
    exact card_inf_perp H' r
  have hHpos : (0 : ℝ) < H.carrier.card := by exact_mod_cast H.card_pos
  have hHH' : (H.carrier.card : ℝ) ≤ H'.carrier.card := by exact_mod_cast card_le_card hHsub
  have hbH := mul_le_mul_of_nonneg_left hHH' hb
  have havg : ∀ x0, proj (ann H) f x0 = (∑ h ∈ H.carrier, f (h + x0)) / H.carrier.card := by
    intro x0
    rw [proj_eq_avg, ann_ann]
    congr 1
    exact sum_congr rfl fun h _ => by rw [add_comm]
  have hmemH : ∀ x, x ∈ H.carrier ↔ x ∈ H'.carrier ∧ dot r x = 0 := by
    intro x
    rw [hHdef]
    simp [Sub.inf, Sub.perp]
  refine ⟨H, hHsub, hcard, ?_⟩
  by_cases hz : ∃ z ∈ H'.carrier, dot r z ≠ 0
  · obtain ⟨z, hzH', hz1⟩ := hz
    -- split `H'` into `H` and `z + H`
    have hsplit : ∑ x ∈ H'.carrier, f (x + y) * chi r x =
        ∑ h ∈ H.carrier, f (h + y) - ∑ h ∈ H.carrier, f (h + (z + y)) := by
      have hunion : H'.carrier = H.carrier ∪ H'.carrier.filter (fun x => dot r x ≠ 0) := by
        ext x
        simp only [mem_union, mem_filter, hmemH]
        tauto
      have hdisj : Disjoint H.carrier (H'.carrier.filter fun x => dot r x ≠ 0) := by
        refine disjoint_left.2 fun x hx hx' => ?_
        exact (mem_filter.1 hx').2 ((hmemH x).1 hx).2
      have e1 : ∑ x ∈ H.carrier, f (x + y) * chi r x = ∑ h ∈ H.carrier, f (h + y) :=
        sum_congr rfl fun x hx => by rw [chi_eq_one_of_dot ((hmemH x).1 hx).2, mul_one]
      have e2 : ∑ x ∈ H'.carrier.filter (fun x => dot r x ≠ 0), f (x + y) * chi r x =
          -∑ h ∈ H.carrier, f (h + (z + y)) := by
        rw [← sum_neg_distrib]
        refine sum_nbij' (fun x => x + z) (fun h => h + z) (fun x hx => ?_) (fun h hh => ?_)
          (fun x _ => add_add_cancel_V x z) (fun h _ => add_add_cancel_V h z) (fun x hx => ?_)
        · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          refine (hmemH _).2 ⟨H'.add_mem _ hx1 _ hzH', ?_⟩
          have h1 : dot r x = 1 := (zmod2_cases _).resolve_left hx2
          have h2 : dot r z = 1 := (zmod2_cases _).resolve_left hz1
          rw [dot_add_right, h1, h2, zmod2_add_self]
        · obtain ⟨hh1, hh2⟩ := (hmemH h).1 hh
          refine mem_filter.2 ⟨H'.add_mem _ hh1 _ hzH', ?_⟩
          rw [dot_add_right, hh2, zero_add]
          exact hz1
        · show f (x + y) * chi r x = -f (x + z + (z + y))
          have e : x + z + (z + y) = x + y := by
            rw [add_assoc, ← add_assoc z z y, add_self_V, zero_add]
          rw [e, chi_eq_neg_one_of_dot (mem_filter.1 hx).2]
          ring
      rw [hunion, sum_union hdisj, e1, e2]
      ring
    rw [hSr, hsplit] at hmain
    have htri := abs_sub (∑ h ∈ H.carrier, f (h + y)) (∑ h ∈ H.carrier, f (h + (z + y)))
    have hMtri := mul_le_mul_of_nonneg_left htri hM.le
    by_cases hbig : b * H'.carrier.card ≤ 2 * M * |∑ h ∈ H.carrier, f (h + y)|
    · refine ⟨y, ?_⟩
      rw [havg, abs_div, abs_of_pos hHpos, div_le_div_iff₀ (by positivity) hHpos]
      linarith
    · have hbig' := not_le.mp hbig
      refine ⟨z + y, ?_⟩
      rw [havg, abs_div, abs_of_pos hHpos, div_le_div_iff₀ (by positivity) hHpos]
      linarith
  · -- `H = H'`
    have hall : ∀ x ∈ H'.carrier, dot r x = 0 := fun x hx => by
      by_contra h
      exact hz ⟨x, hx, h⟩
    have hHeq : H.carrier = H'.carrier := by
      ext x
      rw [hmemH]
      exact ⟨fun h => h.1, fun h => ⟨h, hall x h⟩⟩
    have hsame : ∑ x ∈ H'.carrier, f (x + y) * chi r x = ∑ h ∈ H.carrier, f (h + y) := by
      rw [hHeq]
      exact sum_congr rfl fun x hx => by rw [chi_eq_one_of_dot (hall x hx), mul_one]
    rw [hSr, hsame] at hmain
    refine ⟨y, ?_⟩
    rw [havg, abs_div, abs_of_pos hHpos, div_le_div_iff₀ (by positivity) hHpos]
    nlinarith [mul_nonneg hM.le (abs_nonneg (∑ h ∈ H.carrier, f (h + y)))]

/-! ### Proposition 5.1 -/

/-- **Green–Sanders, Lemma 5.3**, in qualitative form: an `m`-arithmetically connected set `A` with
`0 ∉ A` has a `c(m)`-fraction of its elements in a subgroup `H` in which it has density at least
`c(m)`. Their proof uses the Balog–Szemerédi–Gowers theorem and their refinement (Proposition 4.1)
of Ruzsa's analogue of Freiman's theorem; `ArithConcentration` proves it with Ruzsa's theorem
itself (`arithConnectedConcentration`). -/
def ArithConnectedConcentration : Prop :=
  ∀ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (A : Finset (V κ)),
    A.Nonempty → (0 : V κ) ∉ A → IsArithConnected m A →
      ∃ H : Sub κ, c * A.card ≤ (A ∩ H.carrier).card ∧ c * H.carrier.card ≤ (A ∩ H.carrier).card

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero value of `f_ℤ` forces `f² ≥ 9/16` when `ε ≤ 1/4`. -/
lemma sq_ge_of_round_ne {f : V ι → ℝ} {ε : ℝ} (hε : ε ≤ 1 / 4) (hf : AlmostInt ε f) {x : V ι}
    (hx : round (f x) ≠ 0) : 9 / 16 ≤ f x ^ 2 := by
  have h1 : (1 : ℝ) ≤ |((round (f x) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hx
  have h2 : (3 / 4 : ℝ) ≤ |f x| := by
    have := abs_sub_abs_le_abs_sub ((round (f x) : ℤ) : ℝ) (f x)
    rw [abs_sub_comm] at this
    linarith [hf x]
  nlinarith [sq_abs (f x), abs_nonneg (f x)]

/-- `Σₓ |f_ℤ(x)| ≤ (M + 1) · |supp f_ℤ|`. -/
lemma sum_abs_round_le {f : V ι → ℝ} {M ε : ℝ} (hfM : anorm f ≤ M) (hε : ε ≤ 1 / 2)
    (hf : AlmostInt ε f) :
    ∑ x, |((round (f x) : ℤ) : ℝ)| ≤ (M + 1) * (univ.filter fun x => round (f x) ≠ 0).card := by
  have hterm : ∀ x, |((round (f x) : ℤ) : ℝ)| ≤
      (M + 1) * (if round (f x) ≠ 0 then (1 : ℝ) else 0) := by
    intro x
    by_cases hx : round (f x) ≠ 0
    · rw [ite_eq_left hx, mul_one]
      have := abs_sub_abs_le_abs_sub ((round (f x) : ℤ) : ℝ) (f x)
      rw [abs_sub_comm] at this
      linarith [hf x, (abs_le_anorm f x).trans hfM]
    · have h0 : round (f x) = 0 := not_not.mp hx
      simp [h0]
  calc ∑ x, |((round (f x) : ℤ) : ℝ)|
      ≤ ∑ x, (M + 1) * (if round (f x) ≠ 0 then (1 : ℝ) else 0) := sum_le_sum fun x _ => hterm x
    _ = (M + 1) * (univ.filter fun x => round (f x) ≠ 0).card := by
        rw [← mul_sum, sum_boole]

/-- **Concentration on a subgroup** (Green–Sanders, Proposition 5.1), from Lemma 5.3. -/
theorem concentration (hAC : ArithConnectedConcentration) {M : ℝ} (hM : 0 < M) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (f : V κ → ℝ) (ε : ℝ),
        anorm f ≤ M → ε ≤ ε₀ → AlmostInt ε f → (∃ x, round (f x) ≠ 0) →
          ∃ H : Sub κ, c * ∑ x, |((round (f x) : ℤ) : ℝ)| ≤ H.carrier.card ∧
            ∃ x0, c ≤ |proj (ann H) f x0| := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊12 * M ^ 4⌋₊ + 1 := ⟨_, rfl⟩
  have hm' : 12 * M ^ 4 < m := by
    rw [hm]
    push_cast
    exact Nat.lt_floor_add_one _
  obtain ⟨cm, hcm, hAC'⟩ := hAC m
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (9 / 16 / (2 * M)) (1 / (2 * (M + 1))))
      (min (9 / 16 * cm / (2 * M)) (cm / (2 * (M + 1)))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hc1 : c ≤ 9 / 16 / (2 * M) := by
    rw [hc]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c * (2 * (M + 1)) ≤ 1 := by
    have h : c ≤ 1 / (2 * (M + 1)) := by
      rw [hc]
      exact (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have hc3 : c ≤ 9 / 16 * cm / (2 * M) := by
    rw [hc]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : c * (2 * (M + 1)) ≤ cm := by
    have h : c ≤ cm / (2 * (M + 1)) := by
      rw [hc]
      exact (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  refine ⟨min (1 / 4) (M ^ 2 / (2 ^ m * (2 * M + 1))), lt_min (by norm_num) (by positivity), c,
    hcpos, fun κ _ _ f ε hfM hε hf hne => ?_⟩
  have hε14 : ε ≤ 1 / 4 := hε.trans (min_le_left _ _)
  have hε12 : ε ≤ 1 / 2 := hε14.trans (by norm_num)
  have hεm : 2 ^ m * ((2 * M + 1) * ε) ≤ M ^ 2 := by
    have h1 : ε ≤ M ^ 2 / (2 ^ m * (2 * M + 1)) := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hsumA := sum_abs_round_le hfM hε12 hf
  have hcsum := mul_le_mul_of_nonneg_left hsumA hcpos.le
  by_cases hfull : ∃ y0, round (f y0) = 0
  · -- translate so that `0 ∉ supp f_ℤ`
    obtain ⟨y0, hy0⟩ := hfull
    have hf'M : anorm (fun x => f (x + y0)) ≤ M := by
      rw [anorm_comp_add]
      exact hfM
    have hf'int : AlmostInt ε (fun x => f (x + y0)) := fun x => hf (x + y0)
    have h0 : (0 : V κ) ∉ univ.filter (fun x => round (f (x + y0)) ≠ 0) := by
      rw [mem_filter, zero_add]
      exact fun h => h.2 hy0
    have hcardA : (univ.filter fun x => round (f (x + y0)) ≠ 0).card =
        (univ.filter fun x => round (f x) ≠ 0).card := by
      refine card_nbij' (fun x => x + y0) (fun x => x + y0) (fun x hx => ?_) (fun x hx => ?_)
        (fun x _ => add_add_cancel_V x y0) (fun x _ => add_add_cancel_V x y0)
      · simpa using hx
      · simpa [add_add_cancel_V] using hx
    obtain ⟨x1, hx1⟩ := hne
    have hA'ne : (univ.filter fun x => round (f (x + y0)) ≠ 0).Nonempty :=
      ⟨x1 + y0, by simpa [add_add_cancel_V] using hx1⟩
    have hconn : IsArithConnected m (univ.filter fun x => round (f (x + y0)) ≠ 0) :=
      isArithConnected_support hM.le hf'M hε12 hf'int hεm hm'
    obtain ⟨H', hH'1, hH'2⟩ := hAC' κ _ hA'ne h0 hconn
    have hsq : 9 / 16 * cm * H'.carrier.card ≤ ∑ x ∈ H'.carrier, f (x + y0) ^ 2 := by
      calc 9 / 16 * cm * H'.carrier.card = 9 / 16 * (cm * H'.carrier.card) := by ring
        _ ≤ 9 / 16 * ((univ.filter fun x => round (f (x + y0)) ≠ 0) ∩ H'.carrier).card :=
            mul_le_mul_of_nonneg_left hH'2 (by norm_num)
        _ = ∑ _x ∈ (univ.filter fun x => round (f (x + y0)) ≠ 0) ∩ H'.carrier, (9 / 16 : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ (univ.filter fun x => round (f (x + y0)) ≠ 0) ∩ H'.carrier,
              f (x + y0) ^ 2 := by
            refine sum_le_sum fun x hx => sq_ge_of_round_ne hε14 hf'int ?_
            exact (mem_filter.1 (mem_inter.1 hx).1).2
        _ ≤ ∑ x ∈ H'.carrier, f (x + y0) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _
    obtain ⟨H, -, hHcard, x0, hx0⟩ := exists_large_avg hM hfM (by positivity) H' y0 hsq
    refine ⟨H, ?_, x0, hc3.trans hx0⟩
    have h1 : cm * ((univ.filter fun x => round (f x) ≠ 0).card : ℝ) ≤ 2 * H.carrier.card := by
      rw [← hcardA]
      calc cm * ((univ.filter fun x => round (f (x + y0)) ≠ 0).card : ℝ)
          ≤ ((univ.filter fun x => round (f (x + y0)) ≠ 0) ∩ H'.carrier).card := hH'1
        _ ≤ H'.carrier.card := by exact_mod_cast card_le_card inter_subset_right
        _ ≤ 2 * H.carrier.card := by exact_mod_cast hHcard
    have h2 := mul_le_mul_of_nonneg_right hc4
      (Nat.cast_nonneg (univ.filter fun x => round (f x) ≠ 0).card : (0 : ℝ) ≤ _)
    nlinarith
  · -- `f_ℤ` vanishes nowhere: use `H' = V`
    have hall : ∀ x, round (f x) ≠ 0 := fun x hx => hfull ⟨x, hx⟩
    have e : (Sub.top κ).carrier = univ := rfl
    have hsq : 9 / 16 * (Sub.top κ).carrier.card ≤ ∑ x ∈ (Sub.top κ).carrier, f (x + 0) ^ 2 := by
      rw [e, card_univ]
      calc (9 / 16 : ℝ) * Fintype.card (V κ) = ∑ _x : V κ, (9 / 16 : ℝ) := by
            rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x, f (x + 0) ^ 2 := sum_le_sum fun x _ => by
            rw [add_zero]
            exact sq_ge_of_round_ne hε14 hf (hall x)
    obtain ⟨H, -, hHcard, x0, hx0⟩ := exists_large_avg hM hfM (by norm_num) (Sub.top κ) 0 hsq
    refine ⟨H, ?_, x0, hc1.trans hx0⟩
    have h1 : ((univ.filter fun x => round (f x) ≠ 0).card : ℝ) ≤ 2 * H.carrier.card := by
      have h : (univ.filter fun x => round (f x) ≠ 0).card ≤ (Sub.top κ).carrier.card := by
        rw [e, card_univ]
        exact card_le_univ _
      exact_mod_cast h.trans hHcard
    have h2 := mul_le_mul_of_nonneg_right hc2
      (Nat.cast_nonneg (univ.filter fun x => round (f x) ≠ 0).card : (0 : ℝ) ≤ _)
    nlinarith

end MathProofs.Erdos86.Barriers.GreenSanders
