import MathProofs.PooledExposure.Atom

/-!
# The entropy converse

Fill the last group completely before recursing on the size still needed.
The resulting sequence starts with the only possibly partial group.
-/

noncomputable section
namespace PooledExposure
open Finset
open scoped Classical

variable {J F V R : Type} [Fintype J] [Fintype F] [Fintype R]
  {p : Plan J} {μ : Law R} {d : (J → F) → R → Shares p V} {B : ℕ}

lemma size_put (A : Roster p) (j : J) (hA : A j = ∅) (U : Finset (Fin (p.n j))) :
    size p (put A j U) = size p A + U.card := by
  have he (l : J) : (put A j U l).card = (A l).card + if l = j then U.card else 0 := by
    by_cases h : l = j
    · subst l
      simp [hA]
    · simp [put_away A U h, h]
  simp only [size, he, sum_add_distrib]
  simp

omit [Fintype J] in
lemma capped_put {A : Roster p} (h : Capped p A) {j : J} {U : Finset (Fin (p.n j))}
    (hu : U.card ≤ p.k j) : Capped p (put A j U) := by
  intro l
  by_cases hl : l = j
  · subst l
    simpa
  · rw [put_away A U hl]
    exact h l

theorem fill (recov : Recovers p d) (priv : Private p B μ d)
    (s : J → F) (y : Shares p V) (A : Roster p) (j : J) (hA : A j = ∅)
    (safe : ∀ U : Finset (Fin (p.n j)), U.card ≤ p.k j → Protected p B (put A j U))
    (U : Finset (Fin (p.n j))) (hu : U.card ≤ p.k j) :
    (Fintype.card F : ℝ) ^ U.card * mass μ d s y (put A j U) ≤ mass μ d s y A := by
  induction U using Finset.induction_on with
  | empty =>
    have h : put A j ∅ = A := by rw [← hA]; exact Function.update_eq_self ..
    simp [h]
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi] at hu ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (one_cell recov priv s y A j hA safe U i hi hu)
      (by positivity)).trans (ih (by omega))

omit [Fintype J] [Fintype F] in
lemma mass_empty (μ : Law R) (d : (J → F) → R → Shares p V) (s : J → F) (y : Shares p V) :
    mass μ d s y (fun _ => ∅) = 1 := by
  simp [mass, Law.prob, Agree, μ.total]

lemma part (recov : Recovers p d) (priv : Private p B μ d)
    (s : J → F) (y : Shares p V) (j : J) (m : ℕ) (hm : m ≤ p.k j) :
    ∃ A : Roster p, Within p {j} A ∧ Capped p A ∧ size p A = m ∧
      (Fintype.card F : ℝ)^m * mass μ d s y A ≤ 1 := by
  let O : Roster p := fun _ => ∅
  have hs (U : Finset (Fin (p.n j))) : Within p {j} (put O j U) := by
    intro l hl
    rw [put_away O U (by simpa using hl)]
  obtain ⟨U, -, hc⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin (p.n j)))) (n := m)
    (by simpa using hm.trans (p.room j).le)
  have safe (T : Finset (Fin (p.n j))) (ht : T.card ≤ p.k j) : Protected p B (put O j T) :=
    ⟨capped_put (by simp [Capped, O]) ht, .inl ⟨j, hs T⟩⟩
  refine ⟨put O j U, hs U, (safe U (hc.le.trans hm)).1, ?_, ?_⟩
  · rw [size_put O j rfl, hc]
    simp [size, O]
  · rw [← hc]
    exact (fill recov priv s y O j rfl safe U (hc.le.trans hm)).trans_eq (mass_empty ..)

theorem pooled (recov : Recovers p d) (priv : Private p B μ d)
    (s : J → F) (y : Shares p V) (T : Finset J)
    (m : ℕ) (hm : m ≤ ∑ j ∈ T, p.k j) (hb : m ≤ B) :
    ∃ A : Roster p, Within p T A ∧ Capped p A ∧ size p A = m ∧
      (Fintype.card F : ℝ)^m * mass μ d s y A ≤ 1 := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    have he : m = 0 := by simpa using hm
    exact ⟨fun _ => ∅, fun _ _ => rfl, by simp [Capped], by simp [size, he],
      by simp [mass_empty, he]⟩
  | @insert j T hj ih =>
    rw [sum_insert hj] at hm
    by_cases h : m ≤ p.k j
    · obtain ⟨A, hA, rest⟩ := part recov priv s y j m h
      exact ⟨A, fun l hl => hA l (by simp at hl ⊢; exact hl.1), rest⟩
    obtain ⟨A, ha, cap, sz, bound⟩ := ih (m - p.k j) (by omega) (by omega)
    have hA := ha j hj
    have safe (U : Finset (Fin (p.n j))) (hu : U.card ≤ p.k j) :
        Protected p B (put A j U) := by
      refine ⟨capped_put cap hu, .inr ?_⟩
      rw [size_put A j hA U, sz]
      omega
    obtain ⟨U, -, hc⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin (p.n j)))) (n := p.k j) (by simpa using (p.room j).le)
    refine ⟨put A j U, ?_, (safe U hc.le).1, ?_, ?_⟩
    · intro l hl
      simp at hl
      rw [put_away A U hl.1, ha l hl.2]
    · rw [size_put A j hA, hc, sz]; omega
    · have hm' : m - p.k j + U.card = m := by omega
      conv_lhs => lhs; rhs; rw [← hm']
      rw [pow_add, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (fill recov priv s y A j hA safe U hc.le)
        (by positivity)).trans bound

/-- A stronger min-entropy inequality for each individual seed. -/
theorem atom_bound [Nonempty F] (recov : Recovers p d) (priv : Private p B μ d)
    (r : R) : μ.w r ≤ ((Fintype.card F : ℝ) ^ words p B)⁻¹ := by
  let s : J → F := fun _ => Classical.arbitrary F
  have has : ∃ A, (Fintype.card F : ℝ)^words p B * mass μ d s (d s r) A ≤ 1 := by
    by_cases hB : ∀ j, p.k j ≤ B
    · have hb : words p B ≤ B := min_le_of_right_le (max_le le_rfl
        (Finset.sup_le_iff.mpr fun j _ => hB j))
      obtain ⟨A, -, -, -, hx⟩ := pooled recov priv s (d s r) univ (words p B)
        (min_le_left ..) hb
      exact ⟨A, hx⟩
    · push Not at hB
      obtain ⟨j, hj⟩ := hB
      obtain ⟨l, -, hl⟩ := exists_mem_eq_sup univ ⟨j, mem_univ _⟩ p.k
      have ws : words p B ≤ p.k l := by
        refine min_le_of_right_le (max_le ?_ hl.le)
        exact hj.le.trans ((le_sup (f := p.k) (mem_univ j)).trans hl.le)
      obtain ⟨A, -, -, -, hx⟩ := part recov priv s (d s r) l _ ws
      exact ⟨A, hx⟩
  obtain ⟨A,hA⟩ := has
  have hle : μ.w r ≤ mass μ d s (d s r) A := by
    unfold mass Law.prob
    refine le_trans ?_ (single_le_sum (f := fun u => if Agree p A (d s u) (d s r)
      then μ.w u else 0) (fun u _ => by split <;> simp [μ.nonneg]) (mem_univ r))
    simp [Agree]
  rw [← one_div, le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hA

/-- Shannon lower bound for arbitrary finite, possibly nonuniform randomness. -/
theorem lower [Nonempty F] (recov : Recovers p d) (priv : Private p B μ d) :
    (words p B : ℝ) * Real.logb 2 (Fintype.card F) ≤ μ.bits := by
  let q := (Fintype.card F : ℝ) ^ words p B
  rw [← Real.logb_pow]
  change Real.logb 2 q ≤ _
  calc
    _ = ∑ r, μ.w r * Real.logb 2 q := by rw [← sum_mul, μ.total, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro r _
      rcases (μ.nonneg r).eq_or_lt with h | h
      · simp [← h]
      apply mul_le_mul_of_nonneg_left _ h.le
      have ht := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h
        (show μ.w r ≤ q⁻¹ from atom_bound recov priv r)
      rw [Real.logb_inv] at ht
      linarith

theorem uniform_bits (F : Type) [Fintype F] [Nonempty F] (m : ℕ) :
    (uniform (Fin m → F)).bits = (m : ℝ) * Real.logb 2 (Fintype.card F) := by
  let μ := uniform (Fin m → F)
  have he (x : Fin m → F) :
      -Real.logb 2 (μ.w x) = (m : ℝ) * Real.logb 2 (Fintype.card F) := by
    simp [μ, uniform, Real.logb_inv, Real.logb_pow]
  change μ.bits = _
  simp only [Law.bits, he, ← sum_mul, μ.total, one_mul]

end PooledExposure
