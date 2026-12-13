import MathProofs.DesignatedAntichainBalance.MarkedNine
import MathProofs.DesignatedAntichainBalance.UnilateralPinCert

/-!
# Unilateral Cap-Two Triple Pin Bounds

Formalizes the unconditional full-poset marked-gap moment cone and all canonical-last pin bounds
for unilateral cap-two designated antichain triples `T` (`|T| = 3`, `HasSideCaps T 2 0`) in
arbitrary finite posets with arbitrary neutral outsiders:
- `marked_gap_addSlot2_first_competition`: general first-slot rank-1 competition on `AddSlot2`,
- `IsUnilateralTriple`, `IsPinned`, `pinProb`, `IsUpperPinned`, `upperPinProb`,
- `exists_unilateral_canonical_order`: when `¬ HasStrictBalance T`, canonical `≥ 2/3` order `σ`,
- `UniBase` and exact `uniVec : ℕ → ℝ` (31 moments matching `UnilateralPinCert`), with complete
  proofs of all 16 literal cuts, 24 SOCs, 7×7 Gram PSD matrix, and 21 harmonic cuts,
- `sole_pair_is_01`: sole size-2 omission type must be `{σ 0, σ 1}`,
- `unilateral_pair_free_pin_lt_eighth`: pair-free last label implies `pinProb T (σ 2) < 1 / 8`,
- `unilateral_pin_deficit_29_120`: unconditionally `pinProb T (σ 2) < 1/3 - 29 * β / 120`,
- `unilateral_pin_medium_M21`: `2 / 7 ≤ β → pinProb T (σ 2) ≤ 9 / 44` (via `UnilateralPinCert`),
- `unilateral_pin_high_M2500`: `β ≤ 3 / 1250 → pinProb T (σ 2) < 5 / 24`,
- `unilateral_pin_high_M_2pow24`: `β ≤ 6 / 2^24 → pinProb T (σ 2) < 1 / 6`.
-/

namespace DesignatedAntichainBalance

open Finset MeasureTheory PosetSharedMiddle UnilateralPinCert

section FirstSlotCompetitionAndCauchy

variable {Q : Type*} [PartialOrder Q] [Fintype Q]

/-- Embeds a subset `E ⊆ E₂` into `AddSlot1 Q m₀ E₂ hE₂` via `some`. -/
def embedSlot1 [DecidableEq Q] {m₀ : Q} {E₂ : Finset Q} {hE₂ : ∀ d ∈ E₂, d < m₀}
    (E : Finset Q) : Finset (AddSlot1 Q m₀ E₂ hE₂) :=
  E.map ⟨fun q => ⟨some q⟩, fun _ _ h => Option.some.inj (congrArg AddSlot1.val h)⟩

omit [Fintype Q] in
private lemma embedSlot1_lt_none [DecidableEq Q] {m₀ : Q} {E₁ E₂ : Finset Q}
    {hE₂ : ∀ d ∈ E₂, d < m₀} (hsub : E₁ ⊆ E₂) :
    ∀ d ∈ embedSlot1 (hE₂ := hE₂) E₁, d < (⟨none⟩ : AddSlot1 Q m₀ E₂ hE₂) := by
  intro d hd
  simp only [embedSlot1, Finset.mem_map] at hd
  obtain ⟨q, hq, rfl⟩ := hd
  exact ⟨q, hsub hq, le_rfl⟩

omit [Fintype Q] in
private lemma embedSlot1_union [DecidableEq Q] {m₀ : Q} {E₂ E₁ E₁' : Finset Q}
    {hE₂ : ∀ d ∈ E₂, d < m₀} :
    embedSlot1 (hE₂ := hE₂) E₁ ∪ embedSlot1 (hE₂ := hE₂) E₁' =
      embedSlot1 (hE₂ := hE₂) (E₁ ∪ E₁') := by
  ext d
  simp only [embedSlot1, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨q, Or.inl hq, rfl⟩
    · exact ⟨q, Or.inr hq, rfl⟩
  · rintro ⟨q, hq | hq, rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩

/-- Exact order isomorphism between `AddSlot2 Q m₀ E₁ E₂` and attaching `s₀` below mark `s₁ = none`
inside `AddSlot1 Q m₀ E₂`. -/
private lemma card_linExt_addSlot2_eq_first_addSlot1 [DecidableEq Q] (m₀ : Q)
    (E₁ E₂ : Finset Q) (hsub : E₁ ⊆ E₂) (hE₂ : ∀ d ∈ E₂, d < m₀) :
    Nat.card (LinExt (AddSlot2 Q m₀ E₁ E₂ hsub hE₂)) =
      Nat.card (LinExt (AddSlot1 (AddSlot1 Q m₀ E₂ hE₂) ⟨none⟩
        (embedSlot1 (hE₂ := hE₂) E₁) (embedSlot1_lt_none hsub))) := by
  let Q₁ := AddSlot1 Q m₀ E₂ hE₂
  let m₁ : Q₁ := ⟨none⟩
  let A₂ := AddSlot2 Q m₀ E₁ E₂ hsub hE₂
  let B₁ := AddSlot1 Q₁ m₁ (embedSlot1 (hE₂ := hE₂) E₁) (embedSlot1_lt_none hsub)
  let toF : A₂ → B₁ := fun x =>
    match x.val with
    | .inl 0 => ⟨none⟩
    | .inl 1 => ⟨some ⟨none⟩⟩
    | .inr q => ⟨some ⟨some q⟩⟩
  let invF : B₁ → A₂ := fun y =>
    match y.val with
    | none => ⟨.inl 0⟩
    | some ⟨none⟩ => ⟨.inl 1⟩
    | some ⟨some q⟩ => ⟨.inr q⟩
  have hL : Function.LeftInverse invF toF := by
    intro x; rcases x with ⟨i | q⟩
    · fin_cases i <;> rfl
    · rfl
  have hR : Function.RightInverse invF toF := by
    intro y; rcases y with ⟨none | ⟨none | q⟩⟩ <;> rfl
  let e : A₂ ≃ B₁ := ⟨toF, invF, hL, hR⟩
  have hlt : ∀ a b : A₂, a < b ↔ e a < e b := by
    intro a b
    rcases a with ⟨ia | xa⟩ <;> rcases b with ⟨ib | xb⟩
    · fin_cases ia <;> fin_cases ib
      · simp [e, toF]
      · constructor
        · intro _; exact (le_rfl : (⟨none⟩ : Q₁) ≤ ⟨none⟩)
        · intro _; trivial
      · constructor
        · intro h; exact False.elim h
        · rintro ⟨d, hd, hle⟩
          simp only [embedSlot1, Finset.mem_map] at hd
          obtain ⟨q, hq, rfl⟩ := hd
          rcases hle with heq | hlt_q
          · cases congrArg AddSlot1.val heq
          · exact lt_irrefl q (lt_of_lt_of_le (hE₂ q (hsub hq)) hlt_q)
      · simp [e, toF]
    · fin_cases ia
      · constructor
        · intro h; exact Or.inr h
        · intro h
          rcases h with heq | hlt_q
          · cases congrArg AddSlot1.val heq
          · exact hlt_q
      · rfl
    · fin_cases ib
      · constructor
        · rintro ⟨d, hd, hxd⟩
          refine ⟨⟨some d⟩, ?_, ?_⟩
          · simp only [embedSlot1, Finset.mem_map]
            exact ⟨d, hd, rfl⟩
          · rcases eq_or_lt_of_le hxd with rfl | hlt_x
            · exact le_rfl
            · exact Or.inr hlt_x
        · rintro ⟨d, hd, hxd⟩
          simp only [embedSlot1, Finset.mem_map] at hd
          obtain ⟨q, hq, rfl⟩ := hd
          refine ⟨q, hq, ?_⟩
          rcases hxd with heq | hlt_x
          · exact (Option.some.inj (congrArg AddSlot1.val heq)).le
          · exact le_of_lt hlt_x
      · rfl
    · rfl
  have hcard_eq : Fintype.card A₂ = Fintype.card B₁ := Fintype.card_congr e
  refine Nat.card_congr
    { toFun := fun L => ⟨(e.symm.trans L.1).trans (finCongr hcard_eq), fun a b hab => by
        change (L.1 (e.symm a)).val < (L.1 (e.symm b)).val
        exact L.2 ((hlt (e.symm a) (e.symm b)).2 (by simpa using hab))⟩
      invFun := fun L => ⟨(e.trans L.1).trans (finCongr hcard_eq.symm), fun a b hab => by
        change (L.1 (e a)).val < (L.1 (e b)).val
        exact L.2 ((hlt a b).1 hab)⟩
      left_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (e.symm (e x))).val = (L.1 x).val; rw [e.symm_apply_apply]
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro y; apply Fin.ext
        change (L.1 (e (e.symm y))).val = (L.1 y).val; rw [e.apply_symm_apply] }

/-- **General First-Slot Competition on `AddSlot2`**:
for any finite poset `Q`, mark `m₀`, and `E₁, E₁' ⊆ E₂ ⊆ {d < m₀}`, writing
`W E = E_Q[G_E * G_{E₂} - G_{E₂}^2 / 2]`, we have
`(W E₁ - W (E₁ ∪ E₁')) * (W E₁' - W (E₁ ∪ E₁')) ≤ W (E₁ ∪ E₁')^2`. -/
theorem marked_gap_addSlot2_first_competition [DecidableEq Q] (m₀ : Q)
    (E₁ E₁' E₂ : Finset Q) (h1 : E₁ ⊆ E₂) (h1' : E₁' ⊆ E₂) (hE₂ : ∀ d ∈ E₂, d < m₀) :
    let W (E : Finset Q) : ℝ :=
      polyExpect (fun x => gap m₀ E x * gap m₀ E₂ x - gap m₀ E₂ x ^ 2 / 2)
    (W E₁ - W (E₁ ∪ E₁')) * (W E₁' - W (E₁ ∪ E₁')) ≤ W (E₁ ∪ E₁') ^ 2 := by
  intro W
  let Q₁ := AddSlot1 Q m₀ E₂ hE₂
  let m₁ : Q₁ := ⟨none⟩
  have h12 : E₁ ∪ E₁' ⊆ E₂ := Finset.union_subset h1 h1'
  have hprod := marked_gap_rank1_product (Q := Q₁) m₁
    (embedSlot1 (hE₂ := hE₂) E₁) (embedSlot1 (hE₂ := hE₂) E₁')
    (embedSlot1_lt_none h1) (embedSlot1_lt_none h1')
  rw [embedSlot1_union] at hprod
  let c₁ : ℝ := ((Fintype.card Q₁ + 1 : ℕ) : ℝ) * (Nat.card (LinExt Q₁) : ℝ)
  let c₂ : ℝ := ((Fintype.card Q + 2 : ℕ) : ℝ) * ((Fintype.card Q + 1 : ℕ) : ℝ) *
    (Nat.card (LinExt Q) : ℝ)
  have hc₂_pos : 0 < c₂ := by
    have hpos : (0 : ℝ) < (Nat.card (LinExt Q) : ℝ) := by
      exact_mod_cast card_linExt_pos (α := Q)
    positivity
  have hrel : ∀ (E : Finset Q) (hsub : E ⊆ E₂),
      c₂ * W E = c₁ * polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) E)) := by
    intro E hsub
    have hA := card_linExt_addSlot2 m₀ E E₂ hsub hE₂
    have hB := card_linExt_addSlot1 m₁ (embedSlot1 (hE₂ := hE₂) E) (embedSlot1_lt_none hsub)
    have hC := card_linExt_addSlot2_eq_first_addSlot1 m₀ E E₂ hsub hE₂
    dsimp only [c₁, c₂, W]
    rw [← hA, ← hB]
    exact_mod_cast hC
  have hmul := mul_le_mul_of_nonneg_left hprod (sq_nonneg c₁)
  have hlhs : c₁ ^ 2 *
      ((polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) E₁)) -
        polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) (E₁ ∪ E₁')))) *
       (polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) E₁')) -
        polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) (E₁ ∪ E₁'))))) =
      c₂ ^ 2 * ((W E₁ - W (E₁ ∪ E₁')) * (W E₁' - W (E₁ ∪ E₁'))) := by
    have hA := hrel E₁ h1
    have hB := hrel E₁' h1'
    have hAB := hrel (E₁ ∪ E₁') h12
    calc _ = (c₁ * polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) E₁)) -
                c₁ * polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) (E₁ ∪ E₁')))) *
              (c₁ * polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) E₁')) -
                c₁ * polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) (E₁ ∪ E₁')))) := by ring
      _ = (c₂ * W E₁ - c₂ * W (E₁ ∪ E₁')) * (c₂ * W E₁' - c₂ * W (E₁ ∪ E₁')) := by
            rw [hA, hB, hAB]
      _ = _ := by ring
  have hrhs : c₁ ^ 2 * polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) (E₁ ∪ E₁'))) ^ 2 =
      c₂ ^ 2 * W (E₁ ∪ E₁') ^ 2 := by
    have hAB := hrel (E₁ ∪ E₁') h12
    calc _ = (c₁ * polyExpect (gap m₁ (embedSlot1 (hE₂ := hE₂) (E₁ ∪ E₁')))) ^ 2 := by ring
      _ = (c₂ * W (E₁ ∪ E₁')) ^ 2 := by rw [hAB]
      _ = _ := by ring
  rw [hlhs, hrhs] at hmul
  exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hc₂_pos)

/-- **Cauchy-Schwarz on `orderPolytope Q`** for integrable (e.g., indicator-masked) functions. -/
theorem polyExpect_cauchy_sq_integrable {f g : (Q → ℝ) → ℝ}
    (hf2 : IntegrableOn (fun x => f x ^ 2) (orderPolytope Q) volume)
    (hg2 : IntegrableOn (fun x => g x ^ 2) (orderPolytope Q) volume)
    (hfg : IntegrableOn (fun x => f x * g x) (orderPolytope Q) volume) :
    polyExpect (fun x => f x * g x) ^ 2 ≤
      polyExpect (fun x => f x ^ 2) * polyExpect (fun x => g x ^ 2) := by
  let A := polyExpect (fun x => f x ^ 2)
  let B := polyExpect (fun x => f x * g x)
  let C := polyExpect (fun x => g x ^ 2)
  have hV : 0 < (volume (orderPolytope Q)).toReal := volume_orderPolytope_toReal_pos
  have hexp : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
    have hnn : 0 ≤ polyExpect (fun x => (t * f x + g x) ^ 2) := by
      unfold polyExpect
      exact div_nonneg (setIntegral_nonneg measurableSet_orderPolytope fun _ _ => sq_nonneg _)
        hV.le
    have hrew : polyExpect (fun x => (t * f x + g x) ^ 2) = A * t ^ 2 + 2 * B * t + C := by
      dsimp only [A, B, C]; unfold polyExpect
      have h1 : IntegrableOn (fun x => t ^ 2 * f x ^ 2) (orderPolytope Q) volume :=
        hf2.const_mul (t ^ 2)
      have h2 : IntegrableOn (fun x => 2 * t * (f x * g x)) (orderPolytope Q) volume :=
        hfg.const_mul (2 * t)
      have h12 : IntegrableOn (fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x))
          (orderPolytope Q) volume := h1.add h2
      have hfun : (fun x => (t * f x + g x) ^ 2) =
          (fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2) := by
        ext x; ring
      rw [hfun, integral_add h12 hg2, integral_add h1 h2,
          integral_const_mul, integral_const_mul]
      field_simp [hV.ne']
    linarith
  have hA : 0 ≤ A := by
    dsimp only [A]; unfold polyExpect
    exact div_nonneg (setIntegral_nonneg measurableSet_orderPolytope fun _ _ => sq_nonneg _) hV.le
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      have hneg := hexp (-(C + 1) / (2 * B))
      rw [hA0] at hneg
      have hmul : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hBne]
      linarith
    change B ^ 2 ≤ A * C
    rw [hA0, hB0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hexp (-B / A)
    have hcalc : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at hmin
    have hle : B ^ 2 / A ≤ C := by linarith
    exact (div_le_iff₀ hApos).1 hle |> fun h => by linarith

lemma polyExpect_nonneg {f : (Q → ℝ) → ℝ} (hf : ∀ x ∈ orderPolytope Q, 0 ≤ f x) :
    0 ≤ polyExpect f := by
  unfold polyExpect
  exact div_nonneg (setIntegral_nonneg measurableSet_orderPolytope hf)
    volume_orderPolytope_toReal_pos.le

lemma polyExpect_le_polyExpect {f g : (Q → ℝ) → ℝ}
    (hf : IntegrableOn f (orderPolytope Q) volume)
    (hg : IntegrableOn g (orderPolytope Q) volume)
    (hle : ∀ x ∈ orderPolytope Q, f x ≤ g x) :
    polyExpect f ≤ polyExpect g := by
  unfold polyExpect
  exact div_le_div_of_nonneg_right
    (setIntegral_mono_on hf hg measurableSet_orderPolytope hle)
    volume_orderPolytope_toReal_pos.le

lemma polyExpect_congr {f g : (Q → ℝ) → ℝ} (heq : ∀ x ∈ orderPolytope Q, f x = g x) :
    polyExpect f = polyExpect g := by
  unfold polyExpect
  rw [setIntegral_congr_fun measurableSet_orderPolytope heq]

lemma polyExpect_add {f g : (Q → ℝ) → ℝ}
    (hf : IntegrableOn f (orderPolytope Q) volume)
    (hg : IntegrableOn g (orderPolytope Q) volume) :
    polyExpect (fun x => f x + g x) = polyExpect f + polyExpect g := by
  unfold polyExpect; rw [integral_add hf hg, add_div]

lemma polyExpect_sub {f g : (Q → ℝ) → ℝ}
    (hf : IntegrableOn f (orderPolytope Q) volume)
    (hg : IntegrableOn g (orderPolytope Q) volume) :
    polyExpect (fun x => f x - g x) = polyExpect f - polyExpect g := by
  unfold polyExpect; rw [integral_sub hf hg, sub_div]

lemma polyExpect_const_mul (c : ℝ) {f : (Q → ℝ) → ℝ} :
    polyExpect (fun x => c * f x) = c * polyExpect f := by
  unfold polyExpect; rw [integral_const_mul, mul_div_assoc]

lemma polyExpect_div_const (c : ℝ) {f : (Q → ℝ) → ℝ} :
    polyExpect (fun x => f x / c) = polyExpect f / c := by
  unfold polyExpect; rw [integral_div, div_div, mul_comm, ← div_div]

end FirstSlotCompetitionAndCauchy

section UnilateralDefsAndCanonical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- A designated antichain `T` is a **unilateral cap-two triple** if `|T| = 3` and
`HasSideCaps T 2 0` (every lower distinguisher omits at most 2 elements of `T`, and every upper
distinguisher lies strictly above all 3 elements of `T`). -/
def IsUnilateralTriple (T : Finset α) : Prop :=
  IsDesignatedAntichain T ∧ T.card = 3 ∧ HasSideCaps T 2 0

/-- Event that label `t` is lower-pinned in `L`: some lower distinguisher `d ∈ lowerDist T`
appears after `t` in `L`. -/
def IsPinned (T : Finset α) (t : α) (L : LinExt α) : Prop :=
  ∃ d ∈ lowerDist T, L.Before t d

/-- Probability that label `t` is lower-pinned in a uniform linear extension. -/
noncomputable def pinProb (T : Finset α) (t : α) : ℝ :=
  prob (IsPinned T t)

/-- Dual event that label `t` is upper-pinned in `L`: some upper distinguisher `u ∈ upperDist T`
appears before `t` in `L`. -/
def IsUpperPinned (T : Finset α) (t : α) (L : LinExt α) : Prop :=
  ∃ u ∈ upperDist T, L.Before u t

/-- Probability that label `t` is upper-pinned in a uniform linear extension. -/
noncomputable def upperPinProb (T : Finset α) (t : α) : ℝ :=
  prob (IsUpperPinned T t)

omit [DecidableEq α] in
/-- Under `IsUnilateralTriple T`, if `¬ HasStrictBalance T`, there exists a canonical majority
ordering `σ : Fin 3 ≃ T` with `(2 : ℝ) / 3 ≤ prob (fun L => L.Before (σ i).1 (σ j).1)` for all
`i < j` in `Fin 3`. -/
theorem exists_unilateral_canonical_order {T : Finset α} (hU : IsUnilateralTriple T)
    (hnb : ¬ HasStrictBalance T) :
    ∃ σ : Fin 3 ≃ T, ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1) := by
  rcases hU with ⟨hT, hcard, hcaps⟩
  have hbase_pos : 0 < prob (IsBaseline T) := by
    have hge := baseline_prob_ge_pow hT hcaps (by omega : 2 + 0 < T.card)
    have hα : 0 < Fintype.card α := by
      have hle := Finset.card_le_univ T; omega
    have hpos : (0 : ℝ) < 1 / (Fintype.card α : ℝ) ^ (2 + 0) := by
      have : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
      positivity
    linarith
  have hge_third : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 : ℝ) / 3 ≤ |signedBias x y| := by
    intro x hx y hy hne
    by_contra hlt; push Not at hlt
    apply hnb
    have h1 := prob_before_of_signedBias hne
    have h2 := prob_before_of_signedBias hne.symm
    rw [signedBias_skew] at h2
    have habs := abs_lt.1 hlt
    exact ⟨x, hx, y, hy, hne, by linarith, by linarith⟩
  have hcard3 : Fintype.card T = 3 := by rw [Fintype.card_coe, hcard]
  let e0 : Fin 3 ≃ T := (finCongr hcard3.symm).trans (Fintype.equivFin T).symm
  let x0 := e0 0; let x1 := e0 1; let x2 := e0 2
  have hne01 : x0.1 ≠ x1.1 := fun h => by
    have := e0.injective (Subtype.ext h); simp at this
  have hne02 : x0.1 ≠ x2.1 := fun h => by
    have := e0.injective (Subtype.ext h); simp at this
  have hne12 : x1.1 ≠ x2.1 := fun h => by
    have := e0.injective (Subtype.ext h); simp at this
  let maj (a b : T) : Prop := (1 : ℝ) / 3 ≤ signedBias a.1 b.1
  have htour : ∀ a b : T, a ≠ b → maj a b ∨ maj b a := by
    intro a b hab
    have h := hge_third a.1 a.2 b.1 b.2 (fun heq => hab (Subtype.ext heq))
    rcases le_or_gt 0 (signedBias a.1 b.1) with h0 | h0
    · left; dsimp only [maj]; rwa [abs_of_nonneg h0] at h
    · right; dsimp only [maj]; rw [signedBias_skew]; rwa [abs_of_neg h0] at h
  have hno_cyc : ∀ a b c : T, a ≠ b → b ≠ c → c ≠ a → ¬ (maj a b ∧ maj b c ∧ maj c a) := by
    rintro a b c hab hbc hca ⟨h1, h2, h3⟩
    have htri := signedBias_triangle_le (unbiasedOn_baseline hT) a.2 b.2 c.2
      (fun h => hab (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
      (fun h => hca (Subtype.ext h))
    dsimp only [maj] at h1 h2 h3
    linarith
  have hmk : ∀ a b c : T, a ≠ b → a ≠ c → b ≠ c → maj a b → maj a c → maj b c →
      ∃ σ : Fin 3 ≃ T, ∀ i j : Fin 3, i < j →
        (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1) := by
    intro a b c hab hac hbc h1 h2 h3
    let f : Fin 3 → T := ![a, b, c]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact False.elim (hab hij)
      · exact False.elim (hac hij)
      · exact False.elim (hab hij.symm)
      · exact False.elim (hbc hij)
      · exact False.elim (hac hij.symm)
      · exact False.elim (hbc hij.symm)
    let σ : Fin 3 ≃ T :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [hcard3]⟩)
    refine ⟨σ, fun i j hij => ?_⟩
    have hmaj : maj (σ i) (σ j) := by
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact h1
      · exact h2
      · exact h3
    have hne_ij : (σ i).1 ≠ (σ j).1 := fun h =>
      (ne_of_lt hij) (σ.injective (Subtype.ext h))
    have hpb := prob_before_of_signedBias hne_ij
    dsimp only [maj] at hmaj
    linarith
  have h01' : x0 ≠ x1 := fun h => hne01 (congrArg Subtype.val h)
  have h02' : x0 ≠ x2 := fun h => hne02 (congrArg Subtype.val h)
  have h12' : x1 ≠ x2 := fun h => hne12 (congrArg Subtype.val h)
  rcases htour x0 x1 h01' with h01 | h10 <;>
    rcases htour x0 x2 h02' with h02 | h20 <;>
    rcases htour x1 x2 h12' with h12 | h21
  · exact hmk x0 x1 x2 h01' h02' h12' h01 h02 h12
  · exact hmk x0 x2 x1 h02' h01' h12'.symm h02 h01 h21
  · exact False.elim (hno_cyc x0 x1 x2 h01' h12' h02'.symm ⟨h01, h12, h20⟩)
  · exact hmk x2 x0 x1 h02'.symm h12'.symm h01' h20 h21 h01
  · exact hmk x1 x0 x2 h01'.symm h12' h02' h10 h12 h02
  · exact False.elim (hno_cyc x0 x2 x1 h02' h12'.symm h01'.symm ⟨h02, h21, h10⟩)
  · exact hmk x1 x2 x0 h12' h01'.symm h02'.symm h12 h10 h20
  · exact hmk x2 x1 x0 h12'.symm h02'.symm h01'.symm h21 h20 h10

end UnilateralDefsAndCanonical

section UniBaseTemplate

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Single-slot base poset `UniBase T hU`: the mark `inl ()` represents the third (last) slot of
`T`, and `inr x` ranges over all outsiders `x ∉ T`. Every `d ∈ lowerDist T` lies strictly below the
mark, and every `u ∈ upperDist T` lies strictly above the mark. -/
@[ext]
structure UniBase (T : Finset α) (hU : IsUnilateralTriple T) where
  val : Unit ⊕ {x : α // x ∉ T}

instance (T : Finset α) (hU : IsUnilateralTriple T) : DecidableEq (UniBase T hU) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨UniBase.ext, congrArg UniBase.val⟩

instance (T : Finset α) (hU : IsUnilateralTriple T) : Fintype (UniBase T hU) :=
  Fintype.ofEquiv (Unit ⊕ {x : α // x ∉ T})
    { toFun := UniBase.mk, invFun := UniBase.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Strict order on `UniBase T hU`. -/
def uniBaseLt {T : Finset α} {hU : IsUnilateralTriple T} (a b : UniBase T hU) : Prop :=
  match a.val, b.val with
  | .inr x, .inr y => x.1 < y.1
  | .inr x, .inl () => x.1 ∈ lowerDist T
  | .inl (), .inr y => y.1 ∈ upperDist T
  | .inl (), .inl () => False

omit [DecidableEq α] in
private lemma lowerDist_downward' {T : Finset α} {x y : α}
    (hxT : x ∉ T) (hyD : y ∈ lowerDist T) (hxy : x < y) : x ∈ lowerDist T := by
  obtain ⟨_, t, ht, hyt⟩ := mem_lowerDist.1 hyD
  exact mem_lowerDist.2 ⟨hxT, t, ht, lt_trans hxy hyt⟩

omit [DecidableEq α] in
private lemma upperDist_upward' {T : Finset α} {x y : α}
    (hxU : x ∈ upperDist T) (hyT : y ∉ T) (hxy : x < y) : y ∈ upperDist T := by
  obtain ⟨_, t, ht, htx⟩ := mem_upperDist.1 hxU
  exact mem_upperDist.2 ⟨hyT, t, ht, lt_trans htx hxy⟩

private lemma fin3_cases_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a : Fin 3) : a = i ∨ a = j ∨ a = k := by
  revert i j k a; decide

instance instPartialOrderUniBase (T : Finset α) (hU : IsUnilateralTriple T) :
    PartialOrder (UniBase T hU) where
  le a b := a = b ∨ uniBaseLt a b
  lt a b := uniBaseLt a b
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · right
        rcases a with ⟨⟨⟩ | xa⟩ <;> rcases b with ⟨⟨⟩ | xb⟩ <;> rcases c with ⟨⟨⟩ | xc⟩
        · exact False.elim h1
        · exact False.elim h1
        · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hU.1) h2 h1)
        · exact upperDist_upward' h1 xc.2 h2
        · exact False.elim h2
        · exact lt_of_lowerDist_upperDist_of_caps hU.1 hU.2.2 (by have := hU.2.1; omega) h1 h2
        · exact lowerDist_downward' xa.2 h2 h1
        · exact lt_trans h1 h2
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exfalso
        rcases a with ⟨⟨⟩ | xa⟩ <;> rcases b with ⟨⟨⟩ | xb⟩
        · exact h1
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hU.1) h2 h1
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hU.1) h1 h2
        · exact lt_asymm h1 h2
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (heq | h2)
      · subst heq; rcases b with ⟨⟨⟩ | x⟩
        · exact h
        · exact lt_irrefl _ h
      · rcases a with ⟨⟨⟩ | xa⟩ <;> rcases b with ⟨⟨⟩ | xb⟩
        · exact h
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hU.1) h2 h
        · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hU.1) h h2
        · exact lt_asymm h h2
    · rintro ⟨rfl | h, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact h

/-- The mark element `s₂` in `UniBase T hU`. -/
def uniMark {T : Finset α} {hU : IsUnilateralTriple T} : UniBase T hU := ⟨.inl ()⟩

/-- All lower distinguishers inside `UniBase T hU`. -/
noncomputable def uniD {T : Finset α} {hU : IsUnilateralTriple T} : Finset (UniBase T hU) :=
  @Finset.filter _ (fun q => match q.val with | .inr x => x.1 ∈ lowerDist T | .inl () => False)
    (Classical.decPred _) Finset.univ

/-- Lower distinguishers below `σ i` (i.e. not omitting `σ i`) inside `UniBase T hU`. -/
noncomputable def uniE {T : Finset α} {hU : IsUnilateralTriple T}
    (σ : Fin 3 ≃ T) (i : Fin 3) : Finset (UniBase T hU) :=
  @Finset.filter _ (fun q => match q.val with
      | .inr x => x.1 ∈ lowerDist T ∧ (σ i).1 ∉ omissionSet T x.1
      | .inl () => False)
    (Classical.decPred _) Finset.univ

lemma uniD_lt_mark {T : Finset α} {hU : IsUnilateralTriple T}
    (d : UniBase T hU) (hd : d ∈ uniD (T := T) (hU := hU)) : d < uniMark := by
  rcases d with ⟨⟨⟩ | x⟩
  · simp [uniD] at hd
  · simp only [uniD, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact hd

lemma uniE_subset_uniD {T : Finset α} {hU : IsUnilateralTriple T}
    (σ : Fin 3 ≃ T) (i : Fin 3) :
    uniE (hU := hU) σ i ⊆ uniD (hU := hU) := by
  intro q hq
  rcases q with ⟨⟨⟩ | x⟩
  · simp [uniE] at hq
  · simp only [uniE, uniD, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq.1

lemma uniE_lt_mark {T : Finset α} {hU : IsUnilateralTriple T}
    (σ : Fin 3 ≃ T) (i : Fin 3) (d : UniBase T hU) (hd : d ∈ uniE (hU := hU) σ i) :
    d < uniMark :=
  uniD_lt_mark d (uniE_subset_uniD σ i hd)

lemma uniE_union_lt_mark {T : Finset α} {hU : IsUnilateralTriple T}
    (σ : Fin 3 ≃ T) (i j : Fin 3) (d : UniBase T hU)
    (hd : d ∈ uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j) : d < uniMark := by
  rcases Finset.mem_union.1 hd with h | h
  · exact uniE_lt_mark σ i d h
  · exact uniE_lt_mark σ j d h

lemma uniE_union_three_eq_uniD {T : Finset α} {hU : IsUnilateralTriple T} (σ : Fin 3 ≃ T) :
    uniE (hU := hU) σ 0 ∪ uniE (hU := hU) σ 1 ∪ uniE (hU := hU) σ 2 = uniD (hU := hU) := by
  ext q
  rcases q with ⟨⟨⟩ | x⟩
  · simp [uniE, uniD]
  · simp only [Finset.mem_union, uniE, uniD, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hxD
      by_contra hnot; push Not at hnot
      have h0 := hnot.1.1 hxD
      have h1 := hnot.1.2 hxD
      have h2 := hnot.2 hxD
      have hsub : T ⊆ omissionSet T x.1 := by
        intro t ht
        have heq := σ.apply_symm_apply ⟨t, ht⟩
        have ht_eq : t = (σ (σ.symm ⟨t, ht⟩)).1 := (congrArg Subtype.val heq).symm
        rw [ht_eq]
        generalize σ.symm ⟨t, ht⟩ = a
        fin_cases a
        · exact h0
        · exact h1
        · exact h2
      have hle := (Finset.card_le_card hsub).trans (hU.2.2.1 x.1 hxD)
      have hc := hU.2.1; omega

lemma uniD_downward {T : Finset α} {hU : IsUnilateralTriple T}
    {x d : UniBase T hU} (hd : d ∈ uniD (hU := hU)) (hxd : x ≤ d) :
    x ∈ uniD (hU := hU) := by
  rcases eq_or_lt_of_le hxd with rfl | hlt
  · exact hd
  · rcases d with ⟨⟨⟩ | yd⟩
    · simp [uniD] at hd
    · rcases x with ⟨⟨⟩ | yx⟩
      · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hU.1)
          (by simpa [uniD] using hd) hlt)
      · simp only [uniD, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        exact lowerDist_downward' yx.2 hd hlt

lemma uniE_downward {T : Finset α} {hU : IsUnilateralTriple T}
    (σ : Fin 3 ≃ T) (i : Fin 3) {x d : UniBase T hU}
    (hd : d ∈ uniE (hU := hU) σ i) (hxd : x ≤ d) : x ∈ uniE (hU := hU) σ i := by
  rcases eq_or_lt_of_le hxd with rfl | hlt
  · exact hd
  · rcases d with ⟨⟨⟩ | yd⟩
    · simp [uniE] at hd
    · rcases x with ⟨⟨⟩ | yx⟩
      · have hd' : yd.1 ∈ lowerDist T ∧ (σ i).1 ∉ omissionSet T yd.1 := by simpa [uniE] using hd
        exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hU.1) hd'.1 hlt)
      · simp only [uniE, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        have hlt' : yx.1 < yd.1 := hlt
        have hxD : yx.1 ∈ lowerDist T := lowerDist_downward' yx.2 hd.1 hlt'
        have hd_lt : yd.1 < (σ i).1 :=
          lt_of_mem_lowerDist_not_mem_omission hU.1 hd.1 (σ i).2 hd.2
        refine ⟨hxD, fun hom => (mem_omissionSet.1 hom).2.1 (lt_trans hlt' hd_lt).le⟩

/-- Master bijection between `AddSlot2 (UniBase T hU) uniMark E₁ E₂` and linear extensions of `α`
placing `T` in order `(σ i, σ j, σ k)` with every element of `E₁` before `σ i` and every element
of `E₂` before `σ j`. -/
private lemma card_linExt_uniSlot2 {T : Finset α} {hU : IsUnilateralTriple T}
    (σ : Fin 3 ≃ T) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (E₁ E₂ : Finset (UniBase T hU)) (hsub : E₁ ⊆ E₂) (hE₂D : E₂ ⊆ uniD (hU := hU))
    (h1i : uniE (hU := hU) σ i ⊆ E₁) (h2j : uniE (hU := hU) σ j ⊆ E₂)
    (hE₁_down : ∀ x d, d ∈ E₁ → x ≤ d → x ∈ E₁)
    (hE₂_down : ∀ x d, d ∈ E₂ → x ≤ d → x ∈ E₂) :
    Nat.card {L : LinExt α //
        L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
        (∀ d ∈ E₁, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ i).1) ∧
        (∀ d ∈ E₂, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ j).1)} =
      Nat.card (LinExt (AddSlot2 (UniBase T hU) uniMark E₁ E₂ hsub
        (fun d hd => uniD_lt_mark d (hE₂D hd)))) := by
  let Q := UniBase T hU
  have hE₂_lt : ∀ d ∈ E₂, d < uniMark := fun d hd => uniD_lt_mark d (hE₂D hd)
  let A₂ := AddSlot2 Q uniMark E₁ E₂ hsub hE₂_lt
  have hne_ij : (σ i).1 ≠ (σ j).1 := fun h => hij (σ.injective (Subtype.ext h))
  have hne_ik : (σ i).1 ≠ (σ k).1 := fun h => hik (σ.injective (Subtype.ext h))
  have hne_jk : (σ j).1 ≠ (σ k).1 := fun h => hjk (σ.injective (Subtype.ext h))
  have hT_cases : ∀ t ∈ T, t = (σ i).1 ∨ t = (σ j).1 ∨ t = (σ k).1 := by
    intro t ht
    have ha_eq : (σ (σ.symm ⟨t, ht⟩)).1 = t :=
      congrArg Subtype.val (σ.apply_symm_apply ⟨t, ht⟩)
    rcases fin3_cases_of_ne hij hik hjk (σ.symm ⟨t, ht⟩) with h | h | h
    · rw [h] at ha_eq; exact Or.inl ha_eq.symm
    · rw [h] at ha_eq; exact Or.inr (Or.inl ha_eq.symm)
    · rw [h] at ha_eq; exact Or.inr (Or.inr ha_eq.symm)
  let toA : α → A₂ := fun x =>
    if hxT : x ∈ T then
      if x = (σ i).1 then ⟨.inl 0⟩
      else if x = (σ j).1 then ⟨.inl 1⟩
      else ⟨.inr ⟨.inl ()⟩⟩
    else ⟨.inr ⟨.inr ⟨x, hxT⟩⟩⟩
  let invA : A₂ → α := fun y =>
    match y.val with
    | .inl 0 => (σ i).1
    | .inl 1 => (σ j).1
    | .inr ⟨.inl ()⟩ => (σ k).1
    | .inr ⟨.inr x⟩ => x.1
  have hL : Function.LeftInverse invA toA := by
    intro x; dsimp only [toA]
    by_cases hxT : x ∈ T
    · simp only [hxT, ↓reduceDIte]
      rcases hT_cases x hxT with rfl | rfl | rfl
      · simp [invA]
      · simp [invA, hne_ij.symm]
      · simp [invA, hne_ik.symm, hne_jk.symm]
    · simp [hxT, invA]
  have hR : Function.RightInverse invA toA := by
    intro y; rcases y with ⟨a | ⟨⟨⟩ | x⟩⟩
    · fin_cases a
      · simp [invA, toA, (σ i).2]
      · simp [invA, toA, (σ j).2, hne_ij.symm]
    · simp [invA, toA, (σ k).2, hne_ik.symm, hne_jk.symm]
    · simp [invA, toA, x.2]
  let e : α ≃ A₂ := ⟨toA, invA, hL, hR⟩
  have hcard_eq : Fintype.card α = Fintype.card A₂ := Fintype.card_congr e
  have hinv_ord : ∀ (L : LinExt A₂), ∀ a b : α, a < b →
      (L.1 (e a)).val < (L.1 (e b)).val := by
    intro L a b hab
    refine L.2 ?_
    by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
    · exact False.elim (hU.1.not_le haT hbT hab.ne hab.le)
    · have hbU : b ∈ upperDist T := mem_upperDist.2 ⟨hbT, a, haT, hab⟩
      have hea : e a = ⟨.inl 0⟩ ∨ e a = ⟨.inl 1⟩ ∨ e a = ⟨.inr ⟨.inl ()⟩⟩ := by
        change toA a = _ ∨ toA a = _ ∨ toA a = _
        dsimp only [toA]
        split_ifs <;> simp
      have heb : e b = ⟨.inr ⟨.inr ⟨b, hbT⟩⟩⟩ := by dsimp only [e, toA]; simp [hbT]
      rw [heb]
      rcases hea with h | h | h <;> rw [h]
      · exact Or.inr hbU
      · exact Or.inr hbU
      · exact hbU
    · have haD : a ∈ lowerDist T := mem_lowerDist.2 ⟨haT, b, hbT, hab⟩
      have hea : e a = ⟨.inr ⟨.inr ⟨a, haT⟩⟩⟩ := by dsimp only [e, toA]; simp [haT]
      rw [hea]
      have hnotom : b ∉ omissionSet T a := fun hom => (mem_omissionSet.1 hom).2.1 hab.le
      rcases hT_cases b hbT with rfl | rfl | rfl
      · have heb : e (σ i).1 = ⟨.inl 0⟩ := by dsimp only [e, toA]; simp [(σ i).2]
        rw [heb]
        refine ⟨⟨.inr ⟨a, haT⟩⟩, h1i ?_, le_rfl⟩
        simp only [uniE, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨haD, hnotom⟩
      · have heb : e (σ j).1 = ⟨.inl 1⟩ := by
          dsimp only [e, toA]; simp [(σ j).2, hne_ij.symm]
        rw [heb]
        refine ⟨⟨.inr ⟨a, haT⟩⟩, h2j ?_, le_rfl⟩
        simp only [uniE, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨haD, hnotom⟩
      · have heb : e (σ k).1 = ⟨.inr ⟨.inl ()⟩⟩ := by
          dsimp only [e, toA]; simp [(σ k).2, hne_ik.symm, hne_jk.symm]
        rw [heb]
        exact haD
    · have hea : e a = ⟨.inr ⟨.inr ⟨a, haT⟩⟩⟩ := by dsimp only [e, toA]; simp [haT]
      have heb : e b = ⟨.inr ⟨.inr ⟨b, hbT⟩⟩⟩ := by dsimp only [e, toA]; simp [hbT]
      rw [hea, heb]; exact hab
  have hto_ord : ∀ (L : LinExt α)
      (hijL : L.Before (σ i).1 (σ j).1) (hjkL : L.Before (σ j).1 (σ k).1)
      (hE₁L : ∀ d ∈ E₁, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ i).1)
      (hE₂L : ∀ d ∈ E₂, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ j).1),
      ∀ a b : A₂, a < b → (L.1 (e.symm a)).val < (L.1 (e.symm b)).val := by
    intro L hijL hjkL hE₁L hE₂L a b hab
    rcases a with ⟨ia | ⟨⟨⟩ | xa⟩⟩ <;> rcases b with ⟨ib | ⟨⟨⟩ | xb⟩⟩
    · fin_cases ia <;> fin_cases ib
      · exact False.elim hab
      · exact hijL
      · exact False.elim hab
      · exact False.elim hab
    · fin_cases ia
      · exact L.before_trans hijL hjkL
      · exact hjkL
    · have hbU : xb.1 ∈ upperDist T := by
        fin_cases ia
        · rcases hab with heq | hlt
          · cases congrArg UniBase.val heq
          · exact hlt
        · rcases hab with heq | hlt
          · cases congrArg UniBase.val heq
          · exact hlt
      have hno : ∀ t ∈ T, t < xb.1 := fun t ht => by
        refine lt_of_mem_upperDist_not_mem_omission hU.1 hbU ht fun hom => ?_
        have hpos : 0 < (omissionSet T xb.1).card := Finset.card_pos.2 ⟨t, hom⟩
        have hle := hU.2.2.2 xb.1 hbU; omega
      fin_cases ia
      · exact L.2 (hno (σ i).1 (σ i).2)
      · exact L.2 (hno (σ j).1 (σ j).2)
    · exfalso
      fin_cases ib
      · obtain ⟨d, hd, hxd⟩ := hab
        exact lt_irrefl _ (lt_of_lt_of_le (uniD_lt_mark d (hE₂D (hsub hd))) hxd)
      · obtain ⟨d, hd, hxd⟩ := hab
        exact lt_irrefl _ (lt_of_lt_of_le (uniD_lt_mark d (hE₂D hd)) hxd)
    · exact False.elim hab
    · have hbU : xb.1 ∈ upperDist T := hab
      have hlt : (σ k).1 < xb.1 := by
        refine lt_of_mem_upperDist_not_mem_omission hU.1 hbU (σ k).2 fun hom => ?_
        have hpos : 0 < (omissionSet T xb.1).card := Finset.card_pos.2 ⟨(σ k).1, hom⟩
        have hle := hU.2.2.2 xb.1 hbU; omega
      exact L.2 hlt
    · fin_cases ib
      · obtain ⟨d, hd, hxd⟩ := hab
        exact hE₁L ⟨.inr xa⟩ (hE₁_down ⟨.inr xa⟩ d hd hxd) xa rfl
      · obtain ⟨d, hd, hxd⟩ := hab
        exact hE₂L ⟨.inr xa⟩ (hE₂_down ⟨.inr xa⟩ d hd hxd) xa rfl
    · have haD : xa.1 ∈ lowerDist T := hab
      have hnot_all : ∃ t ∈ T, t ∉ omissionSet T xa.1 := by
        by_contra hall; push Not at hall
        have hsub : T ⊆ omissionSet T xa.1 := fun t ht => hall t ht
        have hle := (Finset.card_le_card hsub).trans (hU.2.2.1 xa.1 haD)
        have hc := hU.2.1; omega
      obtain ⟨t, ht, hnotom⟩ := hnot_all
      have hxt : L.Before xa.1 t := L.2 (lt_of_mem_lowerDist_not_mem_omission hU.1 haD ht hnotom)
      rcases hT_cases t ht with rfl | rfl | rfl
      · exact L.before_trans hxt (L.before_trans hijL hjkL)
      · exact L.before_trans hxt hjkL
      · exact hxt
    · exact L.2 hab
  refine Nat.card_congr
    { toFun := fun ⟨L, hijL, hjkL, hE₁L, hE₂L⟩ =>
        ⟨(e.symm.trans L.1).trans (finCongr hcard_eq), hto_ord L hijL hjkL hE₁L hE₂L⟩
      invFun := fun L =>
        let Lα : LinExt α := ⟨(e.trans L.1).trans (finCongr hcard_eq.symm), hinv_ord L⟩
        have he_i : e (σ i).1 = ⟨.inl 0⟩ := by dsimp only [e, toA]; simp [(σ i).2]
        have he_j : e (σ j).1 = ⟨.inl 1⟩ := by
          dsimp only [e, toA]; simp [(σ j).2, hne_ij.symm]
        have he_k : e (σ k).1 = ⟨.inr ⟨.inl ()⟩⟩ := by
          dsimp only [e, toA]; simp [(σ k).2, hne_ik.symm, hne_jk.symm]
        have he_x : ∀ x : {x : α // x ∉ T}, e x.1 = ⟨.inr ⟨.inr x⟩⟩ := fun x => by
          dsimp only [e, toA]; simp [x.2]
        ⟨Lα,
          by change (L.1 (e (σ i).1)).val < (L.1 (e (σ j).1)).val
             rw [he_i, he_j]; exact L.2 (show (⟨.inl 0⟩ : A₂) < ⟨.inl 1⟩ from trivial),
          by change (L.1 (e (σ j).1)).val < (L.1 (e (σ k).1)).val
             rw [he_j, he_k]
             exact L.2 (show (⟨.inl 1⟩ : A₂) < ⟨.inr ⟨.inl ()⟩⟩ from (le_rfl : uniMark ≤ uniMark)),
          fun d hd x hx => by
            subst hx
            change (L.1 (e x.1)).val < (L.1 (e (σ i).1)).val
            rw [he_x x, he_i]
            exact L.2 (show (⟨.inr ⟨.inr x⟩⟩ : A₂) < ⟨.inl 0⟩ from ⟨⟨.inr x⟩, hd, le_rfl⟩),
          fun d hd x hx => by
            subst hx
            change (L.1 (e x.1)).val < (L.1 (e (σ j).1)).val
            rw [he_x x, he_j]
            exact L.2 (show (⟨.inr ⟨.inr x⟩⟩ : A₂) < ⟨.inl 1⟩ from ⟨⟨.inr x⟩, hd, le_rfl⟩)⟩
      left_inv := fun ⟨L, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (e.symm (e x))).val = (L.1 x).val; rw [e.symm_apply_apply]
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro y; apply Fin.ext
        change (L.1 (e (e.symm y))).val = (L.1 y).val; rw [e.apply_symm_apply] }

/-- Normalization scale converting `UniBase` marked-gap expectations into `α` extension counts. -/
noncomputable def uniScale {T : Finset α} (hU : IsUnilateralTriple T) : ℝ :=
  ((Fintype.card (UniBase T hU) + 2 : ℕ) : ℝ) * ((Fintype.card (UniBase T hU) + 1 : ℕ) : ℝ) *
    (Nat.card (LinExt (UniBase T hU)) : ℝ)

lemma uniScale_pos {T : Finset α} (hU : IsUnilateralTriple T) : 0 < uniScale hU := by
  have hpos : (0 : ℝ) < (Nat.card (LinExt (UniBase T hU)) : ℝ) := by
    exact_mod_cast card_linExt_pos (α := UniBase T hU)
  unfold uniScale; positivity

/-- Count of extensions of `α` ordering `T` as `(σ i, σ j, σ k)`. -/
noncomputable def uniOrdCount {T : Finset α} (σ : Fin 3 ≃ T) (i j k : Fin 3) : ℕ :=
  Nat.card {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1}

lemma uniOrdCount_eq_expect {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (uniOrdCount σ i j k : ℝ) = uniScale hU *
      polyExpect (fun x : UniBase T hU → ℝ =>
        gap uniMark (uniE (hU := hU) σ i) x *
          gap uniMark (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j) x -
        gap uniMark (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j) x ^ 2 / 2) := by
  let E₁ := uniE (hU := hU) σ i
  let E₂ := uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j
  have hE₂D : E₂ ⊆ uniD (hU := hU) :=
    Finset.union_subset (uniE_subset_uniD σ i) (uniE_subset_uniD σ j)
  have hE₂_down : ∀ x d, d ∈ E₂ → x ≤ d → x ∈ E₂ := fun x d hd hxd => by
    rcases Finset.mem_union.1 hd with h | h
    · exact Finset.mem_union_left _ (uniE_downward σ i h hxd)
    · exact Finset.mem_union_right _ (uniE_downward σ j h hxd)
  have hslot := card_linExt_uniSlot2 (hU := hU) σ hij hik hjk E₁ E₂
    Finset.subset_union_left hE₂D le_rfl Finset.subset_union_right
    (fun _ _ h hxd => uniE_downward σ i h hxd) hE₂_down
  have heqv : {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1} ≃
      {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
        (∀ d ∈ E₁, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ i).1) ∧
        (∀ d ∈ E₂, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ j).1)} :=
    { toFun := fun ⟨L, hijL, hjkL⟩ =>
        ⟨L, hijL, hjkL,
          fun d hd x hx => by
            subst hx
            simp only [E₁, uniE, Finset.mem_filter, Finset.mem_univ, true_and] at hd
            exact L.2 (lt_of_mem_lowerDist_not_mem_omission hU.1 hd.1 (σ i).2 hd.2),
          fun d hd x hx => by
            subst hx
            rcases Finset.mem_union.1 hd with h | h
            · simp only [uniE, Finset.mem_filter, Finset.mem_univ, true_and] at h
              exact L.before_trans
                (L.2 (lt_of_mem_lowerDist_not_mem_omission hU.1 h.1 (σ i).2 h.2)) hijL
            · simp only [uniE, Finset.mem_filter, Finset.mem_univ, true_and] at h
              exact L.2 (lt_of_mem_lowerDist_not_mem_omission hU.1 h.1 (σ j).2 h.2)⟩
      invFun := fun ⟨L, h1, h2, _, _⟩ => ⟨L, h1, h2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold uniOrdCount uniScale
  rw [Nat.card_congr heqv, hslot]
  exact card_linExt_addSlot2 uniMark E₁ E₂ Finset.subset_union_left
    (fun d hd => uniD_lt_mark d (hE₂D hd))

lemma uniOrdUnpinnedMid_eq_expect {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Nat.card {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
      ¬ IsPinned T (σ j).1 L} : ℝ) = uniScale hU *
      polyExpect (fun x : UniBase T hU → ℝ =>
        gap uniMark (uniE (hU := hU) σ i) x * gap uniMark (uniD (hU := hU)) x -
        gap uniMark (uniD (hU := hU)) x ^ 2 / 2) := by
  let E₁ := uniE (hU := hU) σ i
  let E₂ := uniD (hU := hU)
  have hslot := card_linExt_uniSlot2 (hU := hU) σ hij hik hjk E₁ E₂
    (uniE_subset_uniD σ i) le_rfl le_rfl (uniE_subset_uniD σ j)
    (fun _ _ h hxd => uniE_downward σ i h hxd) (fun _ _ h hxd => uniD_downward h hxd)
  have heqv : {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
        ¬ IsPinned T (σ j).1 L} ≃
      {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
        (∀ d ∈ E₁, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ i).1) ∧
        (∀ d ∈ E₂, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ j).1)} :=
    { toFun := fun ⟨L, hijL, hjkL, hnp⟩ =>
        ⟨L, hijL, hjkL,
          fun d hd x hx => by
            subst hx
            simp only [E₁, uniE, Finset.mem_filter, Finset.mem_univ, true_and] at hd
            exact L.2 (lt_of_mem_lowerDist_not_mem_omission hU.1 hd.1 (σ i).2 hd.2),
          fun d hd x hx => by
            subst hx
            simp only [E₂, uniD, Finset.mem_filter, Finset.mem_univ, true_and] at hd
            have hne : x.1 ≠ (σ j).1 := fun h => x.2 (h ▸ (σ j).2)
            exact (L.before_or_before hne).resolve_right (fun hb => hnp ⟨x.1, hd, hb⟩)⟩
      invFun := fun ⟨L, h1, h2, _, hE₂L⟩ =>
        ⟨L, h1, h2, fun ⟨d, hdD, hbef⟩ => by
          have hdT : d ∉ T := (mem_lowerDist.1 hdD).1
          have hmem : (⟨.inr ⟨d, hdT⟩⟩ : UniBase T hU) ∈ E₂ := by
            simp only [E₂, uniD, Finset.mem_filter, Finset.mem_univ, true_and]; exact hdD
          exact L.before_asymm hbef (hE₂L ⟨.inr ⟨d, hdT⟩⟩ hmem ⟨d, hdT⟩ rfl)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold uniScale
  rw [Nat.card_congr heqv, hslot]
  exact card_linExt_addSlot2 uniMark E₁ E₂ (uniE_subset_uniD σ i) uniD_lt_mark

lemma uniOrdBaseline_eq_expect {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (Nat.card {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
      IsBaseline T L} : ℝ) = uniScale hU *
      (polyExpect (fun x : UniBase T hU → ℝ => gap uniMark (uniD (hU := hU)) x ^ 2) / 2) := by
  let E₂ := uniD (hU := hU)
  have hslot := card_linExt_uniSlot2 (hU := hU) σ hij hik hjk E₂ E₂
    le_rfl le_rfl (uniE_subset_uniD σ i) (uniE_subset_uniD σ j)
    (fun _ _ h hxd => uniD_downward h hxd) (fun _ _ h hxd => uniD_downward h hxd)
  have hT_cases : ∀ t ∈ T, t = (σ i).1 ∨ t = (σ j).1 ∨ t = (σ k).1 := by
    intro t ht
    have ha_eq : (σ (σ.symm ⟨t, ht⟩)).1 = t :=
      congrArg Subtype.val (σ.apply_symm_apply ⟨t, ht⟩)
    rcases fin3_cases_of_ne hij hik hjk (σ.symm ⟨t, ht⟩) with h | h | h
    · rw [h] at ha_eq; exact Or.inl ha_eq.symm
    · rw [h] at ha_eq; exact Or.inr (Or.inl ha_eq.symm)
    · rw [h] at ha_eq; exact Or.inr (Or.inr ha_eq.symm)
  have heqv : {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
        IsBaseline T L} ≃
      {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
        (∀ d ∈ E₂, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ i).1) ∧
        (∀ d ∈ E₂, ∀ x : {x : α // x ∉ T}, d = ⟨.inr x⟩ → L.Before x.1 (σ j).1)} :=
    { toFun := fun ⟨L, hijL, hjkL, hB⟩ =>
        ⟨L, hijL, hjkL,
          fun d hd x hx => by
            subst hx
            simp only [E₂, uniD, Finset.mem_filter, Finset.mem_univ, true_and] at hd
            exact hB.1 x.1 hd (σ i).1 (σ i).2,
          fun d hd x hx => by
            subst hx
            simp only [E₂, uniD, Finset.mem_filter, Finset.mem_univ, true_and] at hd
            exact hB.1 x.1 hd (σ j).1 (σ j).2⟩
      invFun := fun ⟨L, hijL, hjkL, h1, _⟩ =>
        ⟨L, hijL, hjkL,
          ⟨fun d hd t ht => by
            have hdT : d ∉ T := (mem_lowerDist.1 hd).1
            have hmem : (⟨.inr ⟨d, hdT⟩⟩ : UniBase T hU) ∈ E₂ := by
              simp only [E₂, uniD, Finset.mem_filter, Finset.mem_univ, true_and]; exact hd
            have hdi := h1 ⟨.inr ⟨d, hdT⟩⟩ hmem ⟨d, hdT⟩ rfl
            rcases hT_cases t ht with rfl | rfl | rfl
            · exact hdi
            · exact L.before_trans hdi hijL
            · exact L.before_trans hdi (L.before_trans hijL hjkL),
          fun u hu t ht => by
            refine L.2 (lt_of_mem_upperDist_not_mem_omission hU.1 hu ht fun hom => ?_)
            have hpos : 0 < (omissionSet T u).card := Finset.card_pos.2 ⟨t, hom⟩
            have hle := hU.2.2.2 u hu; omega⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold uniScale
  rw [Nat.card_congr heqv, hslot, card_linExt_addSlot2 uniMark E₂ E₂ le_rfl uniD_lt_mark]
  congr 1
  have hfun : (fun x : UniBase T hU → ℝ => gap uniMark E₂ x * gap uniMark E₂ x -
      gap uniMark E₂ x ^ 2 / 2) = (fun x => gap uniMark E₂ x ^ 2 / 2) := by
    ext x; ring
  rw [hfun, polyExpect_div_const]

omit [DecidableEq α] in
lemma uniOrdUnpinnedFirst_eq_baseline {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Nat.card {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
      ¬ IsPinned T (σ i).1 L} =
    Nat.card {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
      IsBaseline T L} := by
  have hT_cases : ∀ t ∈ T, t = (σ i).1 ∨ t = (σ j).1 ∨ t = (σ k).1 := by
    intro t ht
    have ha_eq : (σ (σ.symm ⟨t, ht⟩)).1 = t :=
      congrArg Subtype.val (σ.apply_symm_apply ⟨t, ht⟩)
    rcases fin3_cases_of_ne hij hik hjk (σ.symm ⟨t, ht⟩) with h | h | h
    · rw [h] at ha_eq; exact Or.inl ha_eq.symm
    · rw [h] at ha_eq; exact Or.inr (Or.inl ha_eq.symm)
    · rw [h] at ha_eq; exact Or.inr (Or.inr ha_eq.symm)
  refine Nat.card_congr
    { toFun := fun ⟨L, hijL, hjkL, hnp⟩ =>
        ⟨L, hijL, hjkL,
          ⟨fun d hd t ht => by
            have hne : d ≠ (σ i).1 := fun h => (mem_lowerDist.1 hd).1 (h ▸ (σ i).2)
            have hdi : L.Before d (σ i).1 :=
              (L.before_or_before hne).resolve_right (fun hb => hnp ⟨d, hd, hb⟩)
            rcases hT_cases t ht with rfl | rfl | rfl
            · exact hdi
            · exact L.before_trans hdi hijL
            · exact L.before_trans hdi (L.before_trans hijL hjkL),
          fun u hu t ht => by
            refine L.2 (lt_of_mem_upperDist_not_mem_omission hU.1 hu ht fun hom => ?_)
            have hpos : 0 < (omissionSet T u).card := Finset.card_pos.2 ⟨t, hom⟩
            have hle := hU.2.2.2 u hu; omega⟩⟩
      invFun := fun ⟨L, hijL, hjkL, hB⟩ =>
        ⟨L, hijL, hjkL, fun ⟨d, hd, hb⟩ => L.before_asymm hb (hB.1 d hd (σ i).1 (σ i).2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end UniBaseTemplate

section UniMomentCone

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Pointwise baseline gap `B(x) = gap uniMark uniD x` on `orderPolytope (UniBase T hU)`. -/
noncomputable def uniB {T : Finset α} (hU : IsUnilateralTriple T)
    (x : UniBase T hU → ℝ) : ℝ :=
  gap uniMark (uniD (hU := hU)) x

/-- Pointwise label-`i` gap `G_i(x) = gap uniMark (uniE σ i) x`. -/
noncomputable def uniG {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i : Fin 3) (x : UniBase T hU → ℝ) : ℝ :=
  gap uniMark (uniE (hU := hU) σ i) x

/-- Pointwise excess `g_i(x) = G_i(x) - B(x)`. -/
noncomputable def uniEx {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i : Fin 3) (x : UniBase T hU → ℝ) : ℝ :=
  uniG hU σ i x - uniB hU x

/-- Pointwise pair gap `H_{ij}(x) = gap uniMark (uniE σ i ∪ uniE σ j) x`. -/
noncomputable def uniH {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) (x : UniBase T hU → ℝ) : ℝ :=
  gap uniMark (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j) x

/-- Pointwise pair excess `h_{ij}(x) = H_{ij}(x) - B(x) = min (g_i x) (g_j x)`. -/
noncomputable def uniHex {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) (x : UniBase T hU → ℝ) : ℝ :=
  uniH hU σ i j x - uniB hU x

private lemma continuous_uniB {T : Finset α} (hU : IsUnilateralTriple T) :
    Continuous (uniB hU) := continuous_gap _ _

private lemma continuous_uniG {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i : Fin 3) : Continuous (uniG hU σ i) := continuous_gap _ _

private lemma continuous_uniEx {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i : Fin 3) : Continuous (uniEx hU σ i) :=
  (continuous_uniG hU σ i).sub (continuous_uniB hU)

private lemma continuous_uniH {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) : Continuous (uniH hU σ i j) := continuous_gap _ _

private lemma continuous_uniHex {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) : Continuous (uniHex hU σ i j) :=
  (continuous_uniH hU σ i j).sub (continuous_uniB hU)

private lemma uniB_nonneg {T : Finset α} (hU : IsUnilateralTriple T)
    {x : UniBase T hU → ℝ} (hx : x ∈ orderPolytope (UniBase T hU)) :
    0 ≤ uniB hU x :=
  gap_nonneg (fun d hd => (uniD_lt_mark d hd).le) hx

private lemma uniEx_nonneg {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i : Fin 3) {x : UniBase T hU → ℝ} (hx : x ∈ orderPolytope (UniBase T hU)) :
    0 ≤ uniEx hU σ i x := by
  have hle := gap_antitone (m₀ := uniMark) (uniE_subset_uniD (hU := hU) σ i) hx
  unfold uniEx uniG uniB; linarith

private lemma uniHex_eq_min {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) {x : UniBase T hU → ℝ} (hx : x ∈ orderPolytope (UniBase T hU)) :
    uniHex hU σ i j x = min (uniEx hU σ i x) (uniEx hU σ j x) := by
  unfold uniHex uniH uniEx uniG uniB
  rw [gap_union _ _ hx, min_sub_sub_right]

private lemma uniHex_comm {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) (x : UniBase T hU → ℝ) :
    uniHex hU σ i j x = uniHex hU σ j i x := by
  unfold uniHex uniH; rw [Finset.union_comm]

private lemma uniHex_nonneg {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) {x : UniBase T hU → ℝ} (hx : x ∈ orderPolytope (UniBase T hU)) :
    0 ≤ uniHex hU σ i j x := by
  rw [uniHex_eq_min hU σ i j hx]
  exact le_min (uniEx_nonneg hU σ i hx) (uniEx_nonneg hU σ j hx)

private lemma uniHex_le_left {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) {x : UniBase T hU → ℝ} (hx : x ∈ orderPolytope (UniBase T hU)) :
    uniHex hU σ i j x ≤ uniEx hU σ i x := by
  rw [uniHex_eq_min hU σ i j hx]; exact min_le_left _ _

/-- **Pointwise Triple Orthogonality**: at every point `x ∈ orderPolytope`, at least one of
`g_0(x), g_1(x), g_2(x)` vanishes (because `E_0 ∪ E_1 ∪ E_2 = E_all`). -/
private lemma uniEx_zero_of_three {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    {x : UniBase T hU → ℝ} (hx : x ∈ orderPolytope (UniBase T hU)) :
    uniEx hU σ 0 x = 0 ∨ uniEx hU σ 1 x = 0 ∨ uniEx hU σ 2 x = 0 := by
  have hmin : min (min (uniEx hU σ 0 x) (uniEx hU σ 1 x)) (uniEx hU σ 2 x) = 0 := by
    have h1 : gap uniMark (uniE (hU := hU) σ 0 ∪ uniE (hU := hU) σ 1 ∪ uniE (hU := hU) σ 2) x =
        uniB hU x := by
      rw [uniE_union_three_eq_uniD]; rfl
    rw [gap_union _ _ hx, gap_union _ _ hx] at h1
    unfold uniEx uniG uniB at *
    rw [min_sub_sub_right, min_sub_sub_right, h1, sub_self]
  rcases min_cases (min (uniEx hU σ 0 x) (uniEx hU σ 1 x)) (uniEx hU σ 2 x) with
    ⟨h01, _⟩ | ⟨h2, _⟩
  · rw [h01] at hmin
    rcases min_cases (uniEx hU σ 0 x) (uniEx hU σ 1 x) with ⟨h0, _⟩ | ⟨h1, _⟩
    · exact Or.inl (h0 ▸ hmin)
    · exact Or.inr (Or.inl (h1 ▸ hmin))
  · exact Or.inr (Or.inr (h2 ▸ hmin))

/-- Core 31-variable moment vector matching `UnilateralPinCert` indices `0..30`. -/
noncomputable def uniC {T : Finset α} (hU : IsUnilateralTriple T) : ℝ :=
  polyExpect (fun x => uniB hU x ^ 2) / 2

noncomputable def uniL {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i : Fin 3) : ℝ :=
  polyExpect (fun x => uniB hU x * uniEx hU σ i x)

noncomputable def uniD_m {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) : ℝ :=
  polyExpect (fun x => uniEx hU σ i x * uniHex hU σ i j x - uniHex hU σ i j x ^ 2 / 2)

noncomputable def uniP {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) : ℝ :=
  polyExpect (fun x => uniB hU x * uniHex hU σ i j x)

noncomputable def uniK {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) : ℝ :=
  polyExpect (fun x => uniHex hU σ i j x ^ 2) / 2

noncomputable def uniA {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i : Fin 3) : ℝ :=
  polyExpect (fun x => uniEx hU σ i x ^ 2) / 2

noncomputable def uniGam {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) : ℝ :=
  polyExpect (Set.indicator {x | 0 < uniEx hU σ j x}
    (fun x => (uniEx hU σ i x - uniHex hU σ i j x) ^ 2)) / 2

noncomputable def uniLam {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (i j : Fin 3) : ℝ :=
  polyExpect (Set.indicator {x | uniEx hU σ j x < uniEx hU σ i x}
    (fun x => uniHex hU σ i j x ^ 2)) / 2

/-- Packing the 31 moments into a function `Nat → ℝ` matching `UnilateralPinCert`. -/
noncomputable def uniVec {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    ℕ → ℝ
  | 0 => uniC hU
  | 1 => uniL hU σ 0
  | 2 => uniL hU σ 1
  | 3 => uniL hU σ 2
  | 4 => uniD_m hU σ 0 1
  | 5 => uniD_m hU σ 0 2
  | 6 => uniD_m hU σ 1 0
  | 7 => uniD_m hU σ 1 2
  | 8 => uniD_m hU σ 2 0
  | 9 => uniD_m hU σ 2 1
  | 10 => uniP hU σ 0 1
  | 11 => uniP hU σ 0 2
  | 12 => uniP hU σ 1 2
  | 13 => uniK hU σ 0 1
  | 14 => uniK hU σ 0 2
  | 15 => uniK hU σ 1 2
  | 16 => uniA hU σ 0
  | 17 => uniA hU σ 1
  | 18 => uniA hU σ 2
  | 19 => uniGam hU σ 0 1
  | 20 => uniGam hU σ 0 2
  | 21 => uniGam hU σ 1 0
  | 22 => uniGam hU σ 1 2
  | 23 => uniGam hU σ 2 0
  | 24 => uniGam hU σ 2 1
  | 25 => uniLam hU σ 0 1
  | 26 => uniLam hU σ 0 2
  | 27 => uniLam hU σ 1 0
  | 28 => uniLam hU σ 1 2
  | 29 => uniLam hU σ 2 0
  | 30 => uniLam hU σ 2 1
  | _ => 0

lemma uniC_pos {T : Finset α} (hU : IsUnilateralTriple T) : 0 < uniC hU := by
  unfold uniC uniB
  have h := polyExpect_gap_rpow_pos (r := 2) (by norm_num) uniMark (uniD (hU := hU)) uniD_lt_mark
  have h2 : polyExpect (fun x => gap uniMark (uniD (hU := hU)) x ^ 2) =
      polyExpect (fun x => gap uniMark (uniD (hU := hU)) x ^ (2 : ℝ)) :=
    polyExpect_congr fun x _ => (Real.rpow_two _).symm
  linarith

lemma uniP_comm {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) (i j : Fin 3) :
    uniP hU σ i j = uniP hU σ j i :=
  polyExpect_congr fun x _ => by rw [uniHex_comm]

lemma uniK_comm {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) (i j : Fin 3) :
    uniK hU σ i j = uniK hU σ j i := by
  unfold uniK; rw [polyExpect_congr fun x _ => by rw [uniHex_comm]]

lemma uniW_eq_expect {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) (i j : Fin 3) :
    uniC hU + uniL hU σ i + uniD_m hU σ i j =
      polyExpect (fun x => uniG hU σ i x * uniH hU σ i j x - uniH hU σ i j x ^ 2 / 2) := by
  unfold uniC uniL uniD_m
  have h1 : IntegrableOn (fun x => uniB hU x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
    (((continuous_uniB hU).pow 2).div_const 2).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h2 : IntegrableOn (fun x => uniB hU x * uniEx hU σ i x)
      (orderPolytope (UniBase T hU)) volume :=
    ((continuous_uniB hU).mul (continuous_uniEx hU σ i)).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h3 : IntegrableOn (fun x => uniEx hU σ i x * uniHex hU σ i j x -
      uniHex hU σ i j x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
    (((continuous_uniEx hU σ i).mul (continuous_uniHex hU σ i j)).sub
      (((continuous_uniHex hU σ i j).pow 2).div_const 2)).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h12 : IntegrableOn (fun x => uniB hU x ^ 2 / 2 + uniB hU x * uniEx hU σ i x)
      (orderPolytope (UniBase T hU)) volume := h1.add h2
  rw [← polyExpect_div_const 2, ← polyExpect_add h1 h2, ← polyExpect_add h12 h3]
  refine polyExpect_congr fun x _ => ?_
  unfold uniEx uniHex; ring

lemma uniS_eq_expect {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) (i : Fin 3) :
    uniC hU + uniL hU σ i =
      polyExpect (fun x => uniG hU σ i x * uniB hU x - uniB hU x ^ 2 / 2) := by
  unfold uniC uniL
  have h1 : IntegrableOn (fun x => uniB hU x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
    (((continuous_uniB hU).pow 2).div_const 2).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h2 : IntegrableOn (fun x => uniB hU x * uniEx hU σ i x)
      (orderPolytope (UniBase T hU)) volume :=
    ((continuous_uniB hU).mul (continuous_uniEx hU σ i)).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  rw [← polyExpect_div_const 2, ← polyExpect_add h1 h2]
  refine polyExpect_congr fun x _ => ?_
  unfold uniEx; ring

lemma uniQ_eq_expect {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) (i : Fin 3) :
    uniC hU + uniL hU σ i + uniA hU σ i =
      polyExpect (fun x => uniG hU σ i x ^ 2) / 2 := by
  unfold uniC uniL uniA
  have h1 : IntegrableOn (fun x => uniB hU x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
    (((continuous_uniB hU).pow 2).div_const 2).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h2 : IntegrableOn (fun x => uniB hU x * uniEx hU σ i x)
      (orderPolytope (UniBase T hU)) volume :=
    ((continuous_uniB hU).mul (continuous_uniEx hU σ i)).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h3 : IntegrableOn (fun x => uniEx hU σ i x ^ 2 / 2)
      (orderPolytope (UniBase T hU)) volume :=
    (((continuous_uniEx hU σ i).pow 2).div_const 2).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h12 : IntegrableOn (fun x => uniB hU x ^ 2 / 2 + uniB hU x * uniEx hU σ i x)
      (orderPolytope (UniBase T hU)) volume := h1.add h2
  rw [← polyExpect_div_const 2, ← polyExpect_div_const 2, ← polyExpect_div_const 2,
      ← polyExpect_add h1 h2, ← polyExpect_add h12 h3]
  refine polyExpect_congr fun x _ => ?_
  unfold uniEx; ring

lemma uniQ2_eq_expect {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) (i j : Fin 3) :
    uniC hU + uniP hU σ i j + uniK hU σ i j =
      polyExpect (fun x => uniH hU σ i j x ^ 2) / 2 := by
  unfold uniC uniP uniK
  have h1 : IntegrableOn (fun x => uniB hU x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
    (((continuous_uniB hU).pow 2).div_const 2).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h2 : IntegrableOn (fun x => uniB hU x * uniHex hU σ i j x)
      (orderPolytope (UniBase T hU)) volume :=
    ((continuous_uniB hU).mul (continuous_uniHex hU σ i j)).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h3 : IntegrableOn (fun x => uniHex hU σ i j x ^ 2 / 2)
      (orderPolytope (UniBase T hU)) volume :=
    (((continuous_uniHex hU σ i j).pow 2).div_const 2).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h12 : IntegrableOn (fun x => uniB hU x ^ 2 / 2 + uniB hU x * uniHex hU σ i j x)
      (orderPolytope (UniBase T hU)) volume := h1.add h2
  rw [← polyExpect_div_const 2, ← polyExpect_div_const 2, ← polyExpect_div_const 2,
      ← polyExpect_add h1 h2, ← polyExpect_add h12 h3]
  refine polyExpect_congr fun x _ => ?_
  unfold uniHex; ring

lemma uniS2_eq_expect {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) (i j : Fin 3) :
    uniC hU + uniP hU σ i j =
      polyExpect (fun x => uniH hU σ i j x * uniB hU x - uniB hU x ^ 2 / 2) := by
  unfold uniC uniP
  have h1 : IntegrableOn (fun x => uniB hU x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
    (((continuous_uniB hU).pow 2).div_const 2).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  have h2 : IntegrableOn (fun x => uniB hU x * uniHex hU σ i j x)
      (orderPolytope (UniBase T hU)) volume :=
    ((continuous_uniB hU).mul (continuous_uniHex hU σ i j)).continuousOn.integrableOn_compact
      isCompact_orderPolytope
  rw [← polyExpect_div_const 2, ← polyExpect_add h1 h2]
  refine polyExpect_congr fun x _ => ?_
  unfold uniHex; ring

lemma uniOrdCount_eq_W {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (uniOrdCount σ i j k : ℝ) = uniScale hU * (uniC hU + uniL hU σ i + uniD_m hU σ i j) := by
  rw [uniOrdCount_eq_expect hU σ hij hik hjk, uniW_eq_expect]
  rfl

omit [DecidableEq α] in
/-- Partitioning all `LinExt α` across the 6 relative orderings of `T = {σ 0, σ 1, σ 2}`. -/
private lemma card_linExt_partition_six {T : Finset α} (σ : Fin 3 ≃ T) (P : LinExt α → Prop) :
    Nat.card {L : LinExt α // P L} =
      Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 1).1 ∧ L.Before (σ 1).1 (σ 2).1 ∧ P L} +
      Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ 1).1 ∧ P L} +
      Nat.card {L : LinExt α // L.Before (σ 1).1 (σ 0).1 ∧ L.Before (σ 0).1 (σ 2).1 ∧ P L} +
      Nat.card {L : LinExt α // L.Before (σ 1).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ 0).1 ∧ P L} +
      Nat.card {L : LinExt α // L.Before (σ 2).1 (σ 0).1 ∧ L.Before (σ 0).1 (σ 1).1 ∧ P L} +
      Nat.card {L : LinExt α // L.Before (σ 2).1 (σ 1).1 ∧ L.Before (σ 1).1 (σ 0).1 ∧ P L} := by
  classical
  let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
  have hne : ∀ a b : Fin 3, a ≠ b → (σ a).1 ≠ (σ b).1 :=
    fun a b hab h => hab (σ.injective (Subtype.ext h))
  let S := Finset.univ.filter fun L : LinExt α => P L
  let S012 := S.filter fun L => L.Before (σ 0).1 (σ 1).1 ∧ L.Before (σ 1).1 (σ 2).1
  let S021 := S.filter fun L => L.Before (σ 0).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ 1).1
  let S102 := S.filter fun L => L.Before (σ 1).1 (σ 0).1 ∧ L.Before (σ 0).1 (σ 2).1
  let S120 := S.filter fun L => L.Before (σ 1).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ 0).1
  let S201 := S.filter fun L => L.Before (σ 2).1 (σ 0).1 ∧ L.Before (σ 0).1 (σ 1).1
  let S210 := S.filter fun L => L.Before (σ 2).1 (σ 1).1 ∧ L.Before (σ 1).1 (σ 0).1
  have hcard_eq : ∀ a b c : Fin 3,
      (S.filter fun L => L.Before (σ a).1 (σ b).1 ∧ L.Before (σ b).1 (σ c).1).card =
      Nat.card {L : LinExt α // L.Before (σ a).1 (σ b).1 ∧ L.Before (σ b).1 (σ c).1 ∧ P L} := by
    intro a b c
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext L; simp [S, and_left_comm, and_comm]
  have hS_card : Nat.card {L : LinExt α // P L} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpart : S = S012 ∪ S021 ∪ S102 ∪ S120 ∪ S201 ∪ S210 := by
    ext L; simp only [Finset.mem_union, S012, S021, S102, S120, S201, S210, Finset.mem_filter]
    constructor
    · intro hL
      rcases L.before_or_before (hne 0 1 (by decide)) with h01 | h10 <;>
        rcases L.before_or_before (hne 0 2 (by decide)) with h02 | h20 <;>
        rcases L.before_or_before (hne 1 2 (by decide)) with h12 | h21
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hL, h01, h12⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hL, h02, h21⟩))))
      · exact False.elim (L.before_asymm h20 (L.before_trans h01 h12))
      · exact Or.inl (Or.inr ⟨hL, h20, h01⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hL, h10, h02⟩)))
      · exact False.elim (L.before_asymm h02 (L.before_trans h21 h10))
      · exact Or.inl (Or.inl (Or.inr ⟨hL, h12, h20⟩))
      · exact Or.inr ⟨hL, h21, h10⟩
    · rintro (((((h | h) | h) | h) | h) | h) <;> exact h.1
  have hdisj : ∀ (a b c a' b' c' : Fin 3), (a ≠ a' ∨ b ≠ b') →
      a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
      Disjoint (S.filter fun L => L.Before (σ a).1 (σ b).1 ∧ L.Before (σ b).1 (σ c).1)
        (S.filter fun L => L.Before (σ a').1 (σ b').1 ∧ L.Before (σ b').1 (σ c').1) := by
    intro a b c a' b' c' hdiff hab hac hbc ha'b' ha'c' hb'c'
    rw [Finset.disjoint_left]; intro L h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have hL1 := h1.2; have hL2 := h2.2
    have htot1 : ∀ u v : Fin 3, (u = a ∧ v = b) ∨ (u = a ∧ v = c) ∨ (u = b ∧ v = c) →
        L.Before (σ u).1 (σ v).1 := by
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hL1.1
      · exact L.before_trans hL1.1 hL1.2
      · exact hL1.2
    have htot2 : ∀ u v : Fin 3, (u = a' ∧ v = b') ∨ (u = a' ∧ v = c') ∨ (u = b' ∧ v = c') →
        L.Before (σ u).1 (σ v).1 := by
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hL2.1
      · exact L.before_trans hL2.1 hL2.2
      · exact hL2.2
    have hex_all : ∀ a b c a' b' c' : Fin 3, (a ≠ a' ∨ b ≠ b') →
        a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
        ∃ u v : Fin 3,
          ((u = a ∧ v = b) ∨ (u = a ∧ v = c) ∨ (u = b ∧ v = c)) ∧
          ((v = a' ∧ u = b') ∨ (v = a' ∧ u = c') ∨ (v = b' ∧ u = c')) := by decide
    obtain ⟨u, v, huv, hvu⟩ := hex_all a b c a' b' c' hdiff hab hac hbc ha'b' ha'c' hb'c'
    exact L.before_asymm (htot1 u v huv) (htot2 v u hvu)
  rw [hS_card, hpart]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
  · dsimp only [S012, S021, S102, S120, S201, S210]
    rw [hcard_eq, hcard_eq, hcard_eq, hcard_eq, hcard_eq, hcard_eq]
  · exact hdisj 0 1 2 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact Finset.disjoint_union_left.2 ⟨
      hdisj 0 1 2 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hdisj 0 2 1 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩
  · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨
      hdisj 0 1 2 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hdisj 0 2 1 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩,
      hdisj 1 0 2 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩
  · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨
      Finset.disjoint_union_left.2 ⟨
      hdisj 0 1 2 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hdisj 0 2 1 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩,
      hdisj 1 0 2 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩,
      hdisj 1 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩
  · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨
      hdisj 0 1 2 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hdisj 0 2 1 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩,
      hdisj 1 0 2 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩,
      hdisj 1 2 0 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩,
      hdisj 2 0 1 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)⟩

/-- Helper lemmas expanding `vDot` on all named `UnilateralPinCert` vectors applied to `uniVec`. -/
lemma vDot_vC_uni {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot vC (uniVec hU σ) = uniC hU := by
  unfold vC; rw [vDot_vUnit (by omega)]; rfl

private lemma vDot_vL0 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vL 0) (uniVec hU σ) = uniL hU σ 0 := by unfold vL; rw [vDot_vUnit (by omega)]; rfl
private lemma vDot_vL1 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vL 1) (uniVec hU σ) = uniL hU σ 1 := by unfold vL; rw [vDot_vUnit (by omega)]; rfl
private lemma vDot_vL2 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vL 2) (uniVec hU σ) = uniL hU σ 2 := by unfold vL; rw [vDot_vUnit (by omega)]; rfl

private lemma vDot_vD01 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vD 0 1) (uniVec hU σ) = uniD_m hU σ 0 1 := by unfold vD; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vD02 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vD 0 2) (uniVec hU σ) = uniD_m hU σ 0 2 := by unfold vD; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vD10 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vD 1 0) (uniVec hU σ) = uniD_m hU σ 1 0 := by unfold vD; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vD12 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vD 1 2) (uniVec hU σ) = uniD_m hU σ 1 2 := by unfold vD; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vD20 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vD 2 0) (uniVec hU σ) = uniD_m hU σ 2 0 := by unfold vD; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vD21 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vD 2 1) (uniVec hU σ) = uniD_m hU σ 2 1 := by unfold vD; rw [vDot_vUnit (by decide)]; rfl

private lemma vDot_vF01 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vF 0 1) (uniVec hU σ) = uniP hU σ 0 1 := by unfold vF; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vF02 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vF 0 2) (uniVec hU σ) = uniP hU σ 0 2 := by unfold vF; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vF10 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vF 1 0) (uniVec hU σ) = uniP hU σ 1 0 := by
  unfold vF; rw [vDot_vUnit (by decide)]; exact uniP_comm hU σ 0 1
private lemma vDot_vF12 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vF 1 2) (uniVec hU σ) = uniP hU σ 1 2 := by unfold vF; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vF20 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vF 2 0) (uniVec hU σ) = uniP hU σ 2 0 := by
  unfold vF; rw [vDot_vUnit (by decide)]; exact uniP_comm hU σ 0 2
private lemma vDot_vF21 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vF 2 1) (uniVec hU σ) = uniP hU σ 2 1 := by
  unfold vF; rw [vDot_vUnit (by decide)]; exact uniP_comm hU σ 1 2

private lemma vDot_vK01 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vK 0 1) (uniVec hU σ) = uniK hU σ 0 1 := by unfold vK; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vK02 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vK 0 2) (uniVec hU σ) = uniK hU σ 0 2 := by unfold vK; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vK10 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vK 1 0) (uniVec hU σ) = uniK hU σ 1 0 := by
  unfold vK; rw [vDot_vUnit (by decide)]; exact uniK_comm hU σ 0 1
private lemma vDot_vK12 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vK 1 2) (uniVec hU σ) = uniK hU σ 1 2 := by unfold vK; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vK20 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vK 2 0) (uniVec hU σ) = uniK hU σ 2 0 := by
  unfold vK; rw [vDot_vUnit (by decide)]; exact uniK_comm hU σ 0 2
private lemma vDot_vK21 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vK 2 1) (uniVec hU σ) = uniK hU σ 2 1 := by
  unfold vK; rw [vDot_vUnit (by decide)]; exact uniK_comm hU σ 1 2

private lemma vDot_vA0 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vA 0) (uniVec hU σ) = uniA hU σ 0 := by unfold vA; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vA1 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vA 1) (uniVec hU σ) = uniA hU σ 1 := by unfold vA; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vA2 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vA 2) (uniVec hU σ) = uniA hU σ 2 := by unfold vA; rw [vDot_vUnit (by decide)]; rfl

private lemma vDot_vG01 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vG 0 1) (uniVec hU σ) = uniGam hU σ 0 1 := by unfold vG; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vG02 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vG 0 2) (uniVec hU σ) = uniGam hU σ 0 2 := by unfold vG; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vG10 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vG 1 0) (uniVec hU σ) = uniGam hU σ 1 0 := by unfold vG; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vG12 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vG 1 2) (uniVec hU σ) = uniGam hU σ 1 2 := by unfold vG; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vG20 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vG 2 0) (uniVec hU σ) = uniGam hU σ 2 0 := by unfold vG; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vG21 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vG 2 1) (uniVec hU σ) = uniGam hU σ 2 1 := by unfold vG; rw [vDot_vUnit (by decide)]; rfl

private lemma vDot_vLam01 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vLam 0 1) (uniVec hU σ) = uniLam hU σ 0 1 := by
  unfold vLam; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vLam02 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vLam 0 2) (uniVec hU σ) = uniLam hU σ 0 2 := by
  unfold vLam; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vLam10 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vLam 1 0) (uniVec hU σ) = uniLam hU σ 1 0 := by
  unfold vLam; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vLam12 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vLam 1 2) (uniVec hU σ) = uniLam hU σ 1 2 := by
  unfold vLam; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vLam20 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vLam 2 0) (uniVec hU σ) = uniLam hU σ 2 0 := by
  unfold vLam; rw [vDot_vUnit (by decide)]; rfl
private lemma vDot_vLam21 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vLam 2 1) (uniVec hU σ) = uniLam hU σ 2 1 := by
  unfold vLam; rw [vDot_vUnit (by decide)]; rfl

private lemma vDot_vS0 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vS 0) (uniVec hU σ) = uniC hU + uniL hU σ 0 := by
  unfold vS; rw [vDot_vAdd, vDot_vC_uni, vDot_vL0]
private lemma vDot_vS1 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vS 1) (uniVec hU σ) = uniC hU + uniL hU σ 1 := by
  unfold vS; rw [vDot_vAdd, vDot_vC_uni, vDot_vL1]
private lemma vDot_vS2 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vS 2) (uniVec hU σ) = uniC hU + uniL hU σ 2 := by
  unfold vS; rw [vDot_vAdd, vDot_vC_uni, vDot_vL2]

private lemma vDot_vW01 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vW 0 1) (uniVec hU σ) = uniC hU + uniL hU σ 0 + uniD_m hU σ 0 1 := by
  unfold vW; rw [vDot_vAdd, vDot_vS0, vDot_vD01]
private lemma vDot_vW02 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vW 0 2) (uniVec hU σ) = uniC hU + uniL hU σ 0 + uniD_m hU σ 0 2 := by
  unfold vW; rw [vDot_vAdd, vDot_vS0, vDot_vD02]
private lemma vDot_vW10 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vW 1 0) (uniVec hU σ) = uniC hU + uniL hU σ 1 + uniD_m hU σ 1 0 := by
  unfold vW; rw [vDot_vAdd, vDot_vS1, vDot_vD10]
private lemma vDot_vW12 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vW 1 2) (uniVec hU σ) = uniC hU + uniL hU σ 1 + uniD_m hU σ 1 2 := by
  unfold vW; rw [vDot_vAdd, vDot_vS1, vDot_vD12]
private lemma vDot_vW20 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vW 2 0) (uniVec hU σ) = uniC hU + uniL hU σ 2 + uniD_m hU σ 2 0 := by
  unfold vW; rw [vDot_vAdd, vDot_vS2, vDot_vD20]
private lemma vDot_vW21 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vW 2 1) (uniVec hU σ) = uniC hU + uniL hU σ 2 + uniD_m hU σ 2 1 := by
  unfold vW; rw [vDot_vAdd, vDot_vS2, vDot_vD21]

private lemma vDot_vQ0 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vQ 0) (uniVec hU σ) = uniC hU + uniL hU σ 0 + uniA hU σ 0 := by
  unfold vQ; rw [vDot_vAdd, vDot_vS0, vDot_vA0]
private lemma vDot_vQ1 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vQ 1) (uniVec hU σ) = uniC hU + uniL hU σ 1 + uniA hU σ 1 := by
  unfold vQ; rw [vDot_vAdd, vDot_vS1, vDot_vA1]
private lemma vDot_vQ2 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vQ 2) (uniVec hU σ) = uniC hU + uniL hU σ 2 + uniA hU σ 2 := by
  unfold vQ; rw [vDot_vAdd, vDot_vS2, vDot_vA2]

private lemma vDot_vQ2_01 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vQ2 0 1) (uniVec hU σ) = uniC hU + uniP hU σ 0 1 + uniK hU σ 0 1 := by
  unfold vQ2; rw [vDot_vAdd, vDot_vAdd, vDot_vC_uni, vDot_vF01, vDot_vK01]
private lemma vDot_vQ2_02 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vQ2 0 2) (uniVec hU σ) = uniC hU + uniP hU σ 0 2 + uniK hU σ 0 2 := by
  unfold vQ2; rw [vDot_vAdd, vDot_vAdd, vDot_vC_uni, vDot_vF02, vDot_vK02]
private lemma vDot_vQ2_10 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vQ2 1 0) (uniVec hU σ) = uniC hU + uniP hU σ 1 0 + uniK hU σ 1 0 := by
  unfold vQ2; rw [vDot_vAdd, vDot_vAdd, vDot_vC_uni, vDot_vF10, vDot_vK10]
private lemma vDot_vQ2_12 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vQ2 1 2) (uniVec hU σ) = uniC hU + uniP hU σ 1 2 + uniK hU σ 1 2 := by
  unfold vQ2; rw [vDot_vAdd, vDot_vAdd, vDot_vC_uni, vDot_vF12, vDot_vK12]
private lemma vDot_vQ2_20 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vQ2 2 0) (uniVec hU σ) = uniC hU + uniP hU σ 2 0 + uniK hU σ 2 0 := by
  unfold vQ2; rw [vDot_vAdd, vDot_vAdd, vDot_vC_uni, vDot_vF20, vDot_vK20]
private lemma vDot_vQ2_21 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot (vQ2 2 1) (uniVec hU σ) = uniC hU + uniP hU σ 2 1 + uniK hU σ 2 1 := by
  unfold vQ2; rw [vDot_vAdd, vDot_vAdd, vDot_vC_uni, vDot_vF21, vDot_vK21]

lemma vDot_vZ_uni {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot vZ (uniVec hU σ) =
      (uniC hU + uniL hU σ 0 + uniD_m hU σ 0 1) +
      (uniC hU + uniL hU σ 0 + uniD_m hU σ 0 2) +
      (uniC hU + uniL hU σ 1 + uniD_m hU σ 1 0) +
      (uniC hU + uniL hU σ 1 + uniD_m hU σ 1 2) +
      (uniC hU + uniL hU σ 2 + uniD_m hU σ 2 0) +
      (uniC hU + uniL hU σ 2 + uniD_m hU σ 2 1) := by
  unfold vZ epList
  rw [vDot_vSum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [vDot_vW01, vDot_vW02, vDot_vW10, vDot_vW12, vDot_vW20, vDot_vW21]
  ring

lemma vDot_vPIN_uni {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    vDot vPIN (uniVec hU σ) =
      2 * uniL hU σ 2 + uniD_m hU σ 0 2 + uniD_m hU σ 1 2 +
      uniD_m hU σ 2 0 + uniD_m hU σ 2 1 := by
  unfold vPIN
  rw [vDot_vAdd, vDot_vScale, vDot_vL2, vDot_vSum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [vDot_vD02, vDot_vD12, vDot_vD20, vDot_vD21]
  norm_num; ring

/-- Exact identity linking `|LinExt α|` with `uniScale hU * vDot vZ (uniVec hU σ)`. -/
lemma card_linExt_eq_scale_Z {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    (Nat.card (LinExt α) : ℝ) = uniScale hU * vDot vZ (uniVec hU σ) := by
  have hpart := card_linExt_partition_six σ (fun _ => True)
  have htot : Nat.card {L : LinExt α // True} = Nat.card (LinExt α) :=
    Nat.card_congr ⟨fun x => x.1, fun L => ⟨L, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  have hord : ∀ i j k : Fin 3,
      Nat.card {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧ True} =
      uniOrdCount σ i j k := fun i j k =>
    Nat.card_congr ⟨fun ⟨L, h1, h2, _⟩ => ⟨L, h1, h2⟩, fun ⟨L, h1, h2⟩ => ⟨L, h1, h2, trivial⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [htot, hord, hord, hord, hord, hord, hord] at hpart
  have hR : (Nat.card (LinExt α) : ℝ) =
      (uniOrdCount σ 0 1 2 : ℝ) + (uniOrdCount σ 0 2 1 : ℝ) +
      (uniOrdCount σ 1 0 2 : ℝ) + (uniOrdCount σ 1 2 0 : ℝ) +
      (uniOrdCount σ 2 0 1 : ℝ) + (uniOrdCount σ 2 1 0 : ℝ) := by exact_mod_cast hpart
  rw [hR, vDot_vZ_uni,
      uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
      uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
      uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
      uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
      uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
      uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide)]
  ring

lemma uniZ_pos {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    0 < vDot vZ (uniVec hU σ) := by
  have htot : (0 : ℝ) < (Nat.card (LinExt α) : ℝ) := by
    exact_mod_cast card_linExt_pos (α := α)
  rw [card_linExt_eq_scale_Z hU σ] at htot
  exact pos_of_mul_pos_right htot (uniScale_pos hU).le

/-- Exact identity `prob (IsBaseline T) = 6 * uniC hU / vDot vZ (uniVec hU σ)`. -/
lemma uni_baseline_prob_eq {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    prob (IsBaseline T) = 6 * uniC hU / vDot vZ (uniVec hU σ) := by
  have hpart := card_linExt_partition_six σ (IsBaseline T)
  have hR : (Nat.card {L : LinExt α // IsBaseline T L} : ℝ) =
      uniScale hU * (6 * uniC hU) := by
    have hcast : (Nat.card {L : LinExt α // IsBaseline T L} : ℝ) =
        (Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 1).1 ∧ L.Before (σ 1).1 (σ 2).1 ∧
          IsBaseline T L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ 1).1 ∧
          IsBaseline T L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 1).1 (σ 0).1 ∧ L.Before (σ 0).1 (σ 2).1 ∧
          IsBaseline T L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 1).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ 0).1 ∧
          IsBaseline T L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 2).1 (σ 0).1 ∧ L.Before (σ 0).1 (σ 1).1 ∧
          IsBaseline T L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 2).1 (σ 1).1 ∧ L.Before (σ 1).1 (σ 0).1 ∧
          IsBaseline T L} : ℝ) := by exact_mod_cast hpart
    rw [hcast,
        uniOrdBaseline_eq_expect hU σ (by decide) (by decide) (by decide),
        uniOrdBaseline_eq_expect hU σ (by decide) (by decide) (by decide),
        uniOrdBaseline_eq_expect hU σ (by decide) (by decide) (by decide),
        uniOrdBaseline_eq_expect hU σ (by decide) (by decide) (by decide),
        uniOrdBaseline_eq_expect hU σ (by decide) (by decide) (by decide),
        uniOrdBaseline_eq_expect hU σ (by decide) (by decide) (by decide)]
    unfold uniC uniB; ring
  unfold prob
  rw [hR, card_linExt_eq_scale_Z hU σ, mul_div_mul_left _ _ (uniScale_pos hU).ne']

/-- Exact identity `pinProb T (σ 2).1 = vDot vPIN (uniVec hU σ) / vDot vZ (uniVec hU σ)`. -/
lemma uni_pinProb_eq {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    pinProb T (σ 2).1 = vDot vPIN (uniVec hU σ) / vDot vZ (uniVec hU σ) := by
  classical
  let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
  have hpart := card_linExt_partition_six σ (IsPinned T (σ 2).1)
  have hlast_zero : ∀ {i j : Fin 3}, i ≠ j → i ≠ 2 → j ≠ 2 →
      Nat.card {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ 2).1 ∧
        IsPinned T (σ 2).1 L} = 0 := by
    intro i j hij hi2 hj2
    have hemp : IsEmpty {L : LinExt α // L.Before (σ i).1 (σ j).1 ∧ L.Before (σ j).1 (σ 2).1 ∧
        IsPinned T (σ 2).1 L} := by
      refine ⟨fun ⟨L, hijL, hj2L, d, hdD, h2d⟩ => ?_⟩
      have hsub : T ⊆ omissionSet T d := by
        intro t ht
        by_contra hno
        have hdt := L.2 (lt_of_mem_lowerDist_not_mem_omission hU.1 hdD ht hno)
        let a := σ.symm ⟨t, ht⟩
        have ht_eq : t = (σ a).1 := (congrArg Subtype.val (σ.apply_symm_apply ⟨t, ht⟩)).symm
        rw [ht_eq] at hdt
        have ha_cases : a = i ∨ a = j ∨ a = 2 := fin3_cases_of_ne hij hi2 hj2 a
        rcases ha_cases with ha | ha | ha
        · rw [ha] at hdt; exact L.before_asymm h2d (L.before_trans hdt (L.before_trans hijL hj2L))
        · rw [ha] at hdt; exact L.before_asymm h2d (L.before_trans hdt hj2L)
        · rw [ha] at hdt; exact L.before_asymm h2d hdt
      have hle := (Finset.card_le_card hsub).trans (hU.2.2.1 d hdD)
      have hc := hU.2.1; omega
    exact Nat.card_eq_zero.2 (Or.inl hemp)
  have hcomp : ∀ (P Q : LinExt α → Prop),
      (Nat.card {L : LinExt α // P L ∧ Q L} : ℝ) +
      (Nat.card {L : LinExt α // P L ∧ ¬ Q L} : ℝ) =
      (Nat.card {L : LinExt α // P L} : ℝ) := by
    intro P Q
    have hnat : Nat.card {L : LinExt α // P L ∧ Q L} + Nat.card {L : LinExt α // P L ∧ ¬ Q L} =
        Nat.card {L : LinExt α // P L} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
      have h1 : (Finset.univ.filter fun L : LinExt α => P L ∧ Q L) =
          (Finset.univ.filter P).filter Q := by ext L; simp
      have h2 : (Finset.univ.filter fun L : LinExt α => P L ∧ ¬ Q L) =
          (Finset.univ.filter P).filter (fun L => ¬ Q L) := by ext L; simp
      rw [h1, h2]; exact Finset.card_filter_add_card_filter_not _
    exact_mod_cast hnat
  have hmid : ∀ {i k : Fin 3}, i ≠ 2 → i ≠ k → (2 : Fin 3) ≠ k →
      (Nat.card {L : LinExt α // L.Before (σ i).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ k).1 ∧
        IsPinned T (σ 2).1 L} : ℝ) = uniScale hU * uniD_m hU σ i 2 := by
    intro i k hi2 hik h2k
    have hc := hcomp (fun L : LinExt α => L.Before (σ i).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ k).1)
      (IsPinned T (σ 2).1)
    have hA : Nat.card {L : LinExt α // (L.Before (σ i).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ k).1) ∧
        IsPinned T (σ 2).1 L} =
        Nat.card {L : LinExt α // L.Before (σ i).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ k).1 ∧
        IsPinned T (σ 2).1 L} :=
      Nat.card_congr ⟨fun ⟨L, ⟨h1, h2⟩, h3⟩ => ⟨L, h1, h2, h3⟩,
        fun ⟨L, h1, h2, h3⟩ => ⟨L, ⟨h1, h2⟩, h3⟩, fun _ => rfl, fun _ => rfl⟩
    have hB : Nat.card {L : LinExt α // (L.Before (σ i).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ k).1) ∧
        ¬ IsPinned T (σ 2).1 L} =
        Nat.card {L : LinExt α // L.Before (σ i).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ k).1 ∧
        ¬ IsPinned T (σ 2).1 L} :=
      Nat.card_congr ⟨fun ⟨L, ⟨h1, h2⟩, h3⟩ => ⟨L, h1, h2, h3⟩,
        fun ⟨L, h1, h2, h3⟩ => ⟨L, ⟨h1, h2⟩, h3⟩, fun _ => rfl, fun _ => rfl⟩
    rw [hA, hB] at hc
    have hW := uniOrdCount_eq_W hU σ hi2 hik h2k
    have hS := uniOrdUnpinnedMid_eq_expect hU σ hi2 hik h2k
    change _ = uniScale hU * polyExpect (fun x => uniG hU σ i x * uniB hU x - uniB hU x ^ 2 / 2)
      at hS
    rw [← uniS_eq_expect hU σ i] at hS
    unfold uniOrdCount at hW
    linarith
  have hfst : ∀ {j k : Fin 3}, (2 : Fin 3) ≠ j → (2 : Fin 3) ≠ k → j ≠ k →
      (Nat.card {L : LinExt α // L.Before (σ 2).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
        IsPinned T (σ 2).1 L} : ℝ) = uniScale hU * (uniL hU σ 2 + uniD_m hU σ 2 j) := by
    intro j k h2j h2k hjk
    have hc := hcomp (fun L : LinExt α => L.Before (σ 2).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1)
      (IsPinned T (σ 2).1)
    have hA : Nat.card {L : LinExt α // (L.Before (σ 2).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1) ∧
        IsPinned T (σ 2).1 L} =
        Nat.card {L : LinExt α // L.Before (σ 2).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
        IsPinned T (σ 2).1 L} :=
      Nat.card_congr ⟨fun ⟨L, ⟨h1, h2⟩, h3⟩ => ⟨L, h1, h2, h3⟩,
        fun ⟨L, h1, h2, h3⟩ => ⟨L, ⟨h1, h2⟩, h3⟩, fun _ => rfl, fun _ => rfl⟩
    have hB : Nat.card {L : LinExt α // (L.Before (σ 2).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1) ∧
        ¬ IsPinned T (σ 2).1 L} =
        Nat.card {L : LinExt α // L.Before (σ 2).1 (σ j).1 ∧ L.Before (σ j).1 (σ k).1 ∧
        ¬ IsPinned T (σ 2).1 L} :=
      Nat.card_congr ⟨fun ⟨L, ⟨h1, h2⟩, h3⟩ => ⟨L, h1, h2, h3⟩,
        fun ⟨L, h1, h2, h3⟩ => ⟨L, ⟨h1, h2⟩, h3⟩, fun _ => rfl, fun _ => rfl⟩
    rw [hA, hB, uniOrdUnpinnedFirst_eq_baseline hU σ h2j h2k hjk] at hc
    have hW := uniOrdCount_eq_W hU σ h2j h2k hjk
    have hC := uniOrdBaseline_eq_expect hU σ h2j h2k hjk
    change _ = uniScale hU * uniC hU at hC
    unfold uniOrdCount at hW
    linarith
  have hcast : (Nat.card {L : LinExt α // IsPinned T (σ 2).1 L} : ℝ) =
      uniScale hU * vDot vPIN (uniVec hU σ) := by
    have hR : (Nat.card {L : LinExt α // IsPinned T (σ 2).1 L} : ℝ) =
        (Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 1).1 ∧ L.Before (σ 1).1 (σ 2).1 ∧
          IsPinned T (σ 2).1 L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ 1).1 ∧
          IsPinned T (σ 2).1 L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 1).1 (σ 0).1 ∧ L.Before (σ 0).1 (σ 2).1 ∧
          IsPinned T (σ 2).1 L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 1).1 (σ 2).1 ∧ L.Before (σ 2).1 (σ 0).1 ∧
          IsPinned T (σ 2).1 L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 2).1 (σ 0).1 ∧ L.Before (σ 0).1 (σ 1).1 ∧
          IsPinned T (σ 2).1 L} : ℝ) +
        (Nat.card {L : LinExt α // L.Before (σ 2).1 (σ 1).1 ∧ L.Before (σ 1).1 (σ 0).1 ∧
          IsPinned T (σ 2).1 L} : ℝ) := by exact_mod_cast hpart
    rw [hR,
        hlast_zero (i := 0) (j := 1) (by decide) (by decide) (by decide),
        hlast_zero (i := 1) (j := 0) (by decide) (by decide) (by decide),
        hmid (i := 0) (k := 1) (by decide) (by decide) (by decide),
        hmid (i := 1) (k := 0) (by decide) (by decide) (by decide),
        hfst (j := 0) (k := 1) (by decide) (by decide) (by decide),
        hfst (j := 1) (k := 0) (by decide) (by decide) (by decide),
        vDot_vPIN_uni]
    push_cast; ring
  unfold pinProb prob
  rw [hcast, card_linExt_eq_scale_Z hU σ, mul_div_mul_left _ _ (uniScale_pos hU).ne']

/-- Exact formulas for the three forward pair probabilities in terms of `W_ij`. -/
lemma uni_pair_probs {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    let W (i j : Fin 3) := uniC hU + uniL hU σ i + uniD_m hU σ i j
    let Z := vDot vZ (uniVec hU σ)
    prob (fun L : LinExt α => L.Before (σ 0).1 (σ 1).1) = (W 0 1 + W 0 2 + W 2 0) / Z ∧
    prob (fun L : LinExt α => L.Before (σ 0).1 (σ 2).1) = (W 0 1 + W 0 2 + W 1 0) / Z ∧
    prob (fun L : LinExt α => L.Before (σ 1).1 (σ 2).1) = (W 0 1 + W 1 0 + W 1 2) / Z := by
  intro W Z
  have hzero : ∀ {a b c u v : Fin 3},
      ((u = b ∧ v = a) ∨ (u = c ∧ v = a) ∨ (u = c ∧ v = b)) →
      Nat.card {L : LinExt α // L.Before (σ a).1 (σ b).1 ∧ L.Before (σ b).1 (σ c).1 ∧
        L.Before (σ u).1 (σ v).1} = 0 := by
    intro a b c u v hrev
    have hemp : IsEmpty {L : LinExt α // L.Before (σ a).1 (σ b).1 ∧ L.Before (σ b).1 (σ c).1 ∧
        L.Before (σ u).1 (σ v).1} := ⟨fun ⟨L, h1, h2, h3⟩ => by
      rcases hrev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact L.before_asymm h1 h3
      · exact L.before_asymm (L.before_trans h1 h2) h3
      · exact L.before_asymm h2 h3⟩
    exact Nat.card_eq_zero.2 (Or.inl hemp)
  have hkeep : ∀ {a b c u v : Fin 3},
      ((u = a ∧ v = b) ∨ (u = a ∧ v = c) ∨ (u = b ∧ v = c)) →
      Nat.card {L : LinExt α // L.Before (σ a).1 (σ b).1 ∧ L.Before (σ b).1 (σ c).1 ∧
        L.Before (σ u).1 (σ v).1} = uniOrdCount σ a b c := by
    intro a b c u v hfwd
    refine Nat.card_congr
      { toFun := fun ⟨L, h1, h2, _⟩ => ⟨L, h1, h2⟩
        invFun := fun ⟨L, h1, h2⟩ => ⟨L, h1, h2, by
          rcases hfwd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1
          · exact L.before_trans h1 h2
          · exact h2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine ⟨?_, ?_, ?_⟩
  · unfold prob
    have hpart := card_linExt_partition_six σ (fun L => L.Before (σ 0).1 (σ 1).1)
    rw [hkeep (Or.inl ⟨rfl, rfl⟩), hkeep (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        hzero (Or.inl ⟨rfl, rfl⟩), hzero (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        hkeep (Or.inr (Or.inr ⟨rfl, rfl⟩)), hzero (Or.inr (Or.inr ⟨rfl, rfl⟩))] at hpart
    have hR : (Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 1).1} : ℝ) =
        uniScale hU * (W 0 1 + W 0 2 + W 2 0) := by
      have hc : (Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 1).1} : ℝ) =
          (uniOrdCount σ 0 1 2 : ℝ) + (uniOrdCount σ 0 2 1 : ℝ) + (uniOrdCount σ 2 0 1 : ℝ) := by
        exact_mod_cast (by omega : Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 1).1} =
          uniOrdCount σ 0 1 2 + uniOrdCount σ 0 2 1 + uniOrdCount σ 2 0 1)
      rw [hc, uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
          uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
          uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide)]
      dsimp only [W]; ring
    rw [hR, card_linExt_eq_scale_Z hU σ, mul_div_mul_left _ _ (uniScale_pos hU).ne']
  · unfold prob
    have hpart := card_linExt_partition_six σ (fun L => L.Before (σ 0).1 (σ 2).1)
    rw [hkeep (Or.inr (Or.inl ⟨rfl, rfl⟩)), hkeep (Or.inl ⟨rfl, rfl⟩),
        hkeep (Or.inr (Or.inr ⟨rfl, rfl⟩)), hzero (Or.inr (Or.inr ⟨rfl, rfl⟩)),
        hzero (Or.inl ⟨rfl, rfl⟩), hzero (Or.inr (Or.inl ⟨rfl, rfl⟩))] at hpart
    have hR : (Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 2).1} : ℝ) =
        uniScale hU * (W 0 1 + W 0 2 + W 1 0) := by
      have hc : (Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 2).1} : ℝ) =
          (uniOrdCount σ 0 1 2 : ℝ) + (uniOrdCount σ 0 2 1 : ℝ) + (uniOrdCount σ 1 0 2 : ℝ) := by
        exact_mod_cast (by omega : Nat.card {L : LinExt α // L.Before (σ 0).1 (σ 2).1} =
          uniOrdCount σ 0 1 2 + uniOrdCount σ 0 2 1 + uniOrdCount σ 1 0 2)
      rw [hc, uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
          uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
          uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide)]
      dsimp only [W]; ring
    rw [hR, card_linExt_eq_scale_Z hU σ, mul_div_mul_left _ _ (uniScale_pos hU).ne']
  · unfold prob
    have hpart := card_linExt_partition_six σ (fun L => L.Before (σ 1).1 (σ 2).1)
    rw [hkeep (Or.inr (Or.inr ⟨rfl, rfl⟩)), hzero (Or.inr (Or.inr ⟨rfl, rfl⟩)),
        hkeep (Or.inr (Or.inl ⟨rfl, rfl⟩)), hkeep (Or.inl ⟨rfl, rfl⟩),
        hzero (Or.inr (Or.inl ⟨rfl, rfl⟩)), hzero (Or.inl ⟨rfl, rfl⟩)] at hpart
    have hR : (Nat.card {L : LinExt α // L.Before (σ 1).1 (σ 2).1} : ℝ) =
        uniScale hU * (W 0 1 + W 1 0 + W 1 2) := by
      have hc : (Nat.card {L : LinExt α // L.Before (σ 1).1 (σ 2).1} : ℝ) =
          (uniOrdCount σ 0 1 2 : ℝ) + (uniOrdCount σ 1 0 2 : ℝ) + (uniOrdCount σ 1 2 0 : ℝ) := by
        exact_mod_cast (by omega : Nat.card {L : LinExt α // L.Before (σ 1).1 (σ 2).1} =
          uniOrdCount σ 0 1 2 + uniOrdCount σ 1 0 2 + uniOrdCount σ 1 2 0)
      rw [hc, uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
          uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide),
          uniOrdCount_eq_W hU σ (by decide) (by decide) (by decide)]
      dsimp only [W]; ring
    rw [hR, card_linExt_eq_scale_Z hU σ, mul_div_mul_left _ _ (uniScale_pos hU).ne']

/-- Nonnegativity of all 31 coordinates of `uniVec hU σ`. -/
lemma uniVec_nonneg {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    ∀ k < 31, 0 ≤ uniVec hU σ k := by
  have hC : 0 ≤ uniC hU := (uniC_pos hU).le
  have hL : ∀ i, 0 ≤ uniL hU σ i := fun i =>
    polyExpect_nonneg fun x hx => mul_nonneg (uniB_nonneg hU hx) (uniEx_nonneg hU σ i hx)
  have hD : ∀ i j, 0 ≤ uniD_m hU σ i j := fun i j =>
    polyExpect_nonneg fun x hx => by
      have h1 := uniHex_nonneg hU σ i j hx
      have h2 := uniHex_le_left hU σ i j hx
      nlinarith
  have hP : ∀ i j, 0 ≤ uniP hU σ i j := fun i j =>
    polyExpect_nonneg fun x hx => mul_nonneg (uniB_nonneg hU hx) (uniHex_nonneg hU σ i j hx)
  have hK : ∀ i j, 0 ≤ uniK hU σ i j := fun i j =>
    div_nonneg (polyExpect_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hA : ∀ i, 0 ≤ uniA hU σ i := fun i =>
    div_nonneg (polyExpect_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hG : ∀ i j, 0 ≤ uniGam hU σ i j := fun i j =>
    div_nonneg (polyExpect_nonneg fun x _ =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) x) (by norm_num)
  have hLam : ∀ i j, 0 ≤ uniLam hU σ i j := fun i j =>
    div_nonneg (polyExpect_nonneg fun x _ =>
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) x) (by norm_num)
  intro k hk
  match k, hk with
  | 0, _ => exact hC
  | 1, _ => exact hL 0
  | 2, _ => exact hL 1
  | 3, _ => exact hL 2
  | 4, _ => exact hD 0 1
  | 5, _ => exact hD 0 2
  | 6, _ => exact hD 1 0
  | 7, _ => exact hD 1 2
  | 8, _ => exact hD 2 0
  | 9, _ => exact hD 2 1
  | 10, _ => exact hP 0 1
  | 11, _ => exact hP 0 2
  | 12, _ => exact hP 1 2
  | 13, _ => exact hK 0 1
  | 14, _ => exact hK 0 2
  | 15, _ => exact hK 1 2
  | 16, _ => exact hA 0
  | 17, _ => exact hA 1
  | 18, _ => exact hA 2
  | 19, _ => exact hG 0 1
  | 20, _ => exact hG 0 2
  | 21, _ => exact hG 1 0
  | 22, _ => exact hG 1 2
  | 23, _ => exact hG 2 0
  | 24, _ => exact hG 2 1
  | 25, _ => exact hLam 0 1
  | 26, _ => exact hLam 0 2
  | 27, _ => exact hLam 1 0
  | 28, _ => exact hLam 1 2
  | 29, _ => exact hLam 2 0
  | 30, _ => exact hLam 2 1
  | _ + 31, hk => omega

/-- The 15 unconditional linear inequalities of the moment cone (indices `0..14` of
`validLiterals`). -/
lemma uni_linear_cuts {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      uniP hU σ i j + uniP hU σ i k ≤ uniL hU σ i) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      uniD_m hU σ i j + uniD_m hU σ i k + uniGam hU σ i j + uniGam hU σ i k ≤ uniA hU σ i) ∧
    (∀ i j : Fin 3, i ≠ j → uniLam hU σ i j + uniLam hU σ j i ≤ uniK hU σ i j) ∧
    (∀ i j : Fin 3, uniK hU σ i j ≤ uniD_m hU σ i j) := by
  have hEx_zero : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ {x}, x ∈ orderPolytope (UniBase T hU) →
        uniEx hU σ i x = 0 ∨ uniEx hU σ j x = 0 ∨ uniEx hU σ k x = 0 := by
    intro i j k hij hik hjk x hx
    rcases uniEx_zero_of_three hU σ hx with h0 | h1 | h2
    · rcases fin3_cases_of_ne hij hik hjk 0 with h | h | h <;> rw [h] at h0 <;> tauto
    · rcases fin3_cases_of_ne hij hik hjk 1 with h | h | h <;> rw [h] at h1 <;> tauto
    · rcases fin3_cases_of_ne hij hik hjk 2 with h | h | h <;> rw [h] at h2 <;> tauto
  have hP_le : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      uniP hU σ i j + uniP hU σ i k ≤ uniL hU σ i := by
    intro i j k hij hik hjk
    unfold uniP uniL
    have hi1 : IntegrableOn (fun x => uniB hU x * uniHex hU σ i j x)
        (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniB hU).mul (continuous_uniHex hU σ i j)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hi2 : IntegrableOn (fun x => uniB hU x * uniHex hU σ i k x)
        (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniB hU).mul (continuous_uniHex hU σ i k)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hi3 : IntegrableOn (fun x => uniB hU x * uniEx hU σ i x)
        (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniB hU).mul (continuous_uniEx hU σ i)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hi12 : IntegrableOn (fun x => uniB hU x * uniHex hU σ i j x +
        uniB hU x * uniHex hU σ i k x) (orderPolytope (UniBase T hU)) volume := hi1.add hi2
    rw [← polyExpect_add hi1 hi2]
    refine polyExpect_le_polyExpect hi12 hi3 fun x hx => ?_
    have hB := uniB_nonneg hU hx
    have hsum : uniHex hU σ i j x + uniHex hU σ i k x ≤ uniEx hU σ i x := by
      have hijk := hEx_zero hij hik hjk hx
      rw [uniHex_eq_min hU σ i j hx, uniHex_eq_min hU σ i k hx]
      have hgi := uniEx_nonneg hU σ i hx
      have hgj := uniEx_nonneg hU σ j hx
      have hgk := uniEx_nonneg hU σ k hx
      rcases hijk with hi | hj | hk
      · rw [hi, min_eq_left hgj, min_eq_left hgk]; linarith
      · rw [hj, min_eq_right hgi]; linarith [min_le_left (uniEx hU σ i x) (uniEx hU σ k x)]
      · rw [hk, min_eq_right hgi]; linarith [min_le_left (uniEx hU σ i x) (uniEx hU σ j x)]
    nlinarith
  have hD_le : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      uniD_m hU σ i j + uniD_m hU σ i k + uniGam hU σ i j + uniGam hU σ i k ≤ uniA hU σ i := by
    intro i j k hij hik hjk
    unfold uniD_m uniGam uniA
    let fD (a : Fin 3) (x : UniBase T hU → ℝ) : ℝ :=
      uniEx hU σ i x * uniHex hU σ i a x - uniHex hU σ i a x ^ 2 / 2
    let fG (a : Fin 3) (x : UniBase T hU → ℝ) : ℝ :=
      Set.indicator {x | 0 < uniEx hU σ a x}
        (fun x => (uniEx hU σ i x - uniHex hU σ i a x) ^ 2 / 2) x
    have hfD_int : ∀ a, IntegrableOn (fD a) (orderPolytope (UniBase T hU)) volume := fun a =>
      (((continuous_uniEx hU σ i).mul (continuous_uniHex hU σ i a)).sub
        (((continuous_uniHex hU σ i a).pow 2).div_const 2)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hfG_int : ∀ a, IntegrableOn (fG a) (orderPolytope (UniBase T hU)) volume := fun a => by
      have hopen : MeasurableSet {x : UniBase T hU → ℝ | 0 < uniEx hU σ a x} :=
        (isOpen_lt continuous_const (continuous_uniEx hU σ a)).measurableSet
      have hc : IntegrableOn (fun x => (uniEx hU σ i x - uniHex hU σ i a x) ^ 2 / 2)
          (orderPolytope (UniBase T hU)) volume :=
        ((((continuous_uniEx hU σ i).sub (continuous_uniHex hU σ i a)).pow 2).div_const
          2).continuousOn.integrableOn_compact isCompact_orderPolytope
      exact hc.indicator hopen
    have hfG_eq : ∀ a, polyExpect (Set.indicator {x | 0 < uniEx hU σ a x}
        (fun x => (uniEx hU σ i x - uniHex hU σ i a x) ^ 2)) / 2 = polyExpect (fG a) := fun a => by
      rw [← polyExpect_div_const 2]
      refine polyExpect_congr fun x _ => ?_
      dsimp only [fG]
      by_cases h : 0 < uniEx hU σ a x <;> simp [Set.indicator, h]
    have hsum1 : IntegrableOn (fun x => fD j x + fD k x)
        (orderPolytope (UniBase T hU)) volume := (hfD_int j).add (hfD_int k)
    have hsum2 : IntegrableOn (fun x => fD j x + fD k x + fG j x)
        (orderPolytope (UniBase T hU)) volume := hsum1.add (hfG_int j)
    have hsum3 : IntegrableOn (fun x => fD j x + fD k x + fG j x + fG k x)
        (orderPolytope (UniBase T hU)) volume := hsum2.add (hfG_int k)
    rw [hfG_eq j, hfG_eq k, ← polyExpect_div_const 2]
    change polyExpect (fD j) + polyExpect (fD k) + polyExpect (fG j) + polyExpect (fG k) ≤ _
    rw [← polyExpect_add (hfD_int j) (hfD_int k),
        ← polyExpect_add hsum1 (hfG_int j),
        ← polyExpect_add hsum2 (hfG_int k)]
    have hA_int : IntegrableOn (fun x => uniEx hU σ i x ^ 2 / 2)
        (orderPolytope (UniBase T hU)) volume :=
      (((continuous_uniEx hU σ i).pow 2).div_const 2).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    refine polyExpect_le_polyExpect hsum3 hA_int fun x hx => ?_
    have hijk := hEx_zero hij hik hjk hx
    have hgi := uniEx_nonneg hU σ i hx
    have hgj := uniEx_nonneg hU σ j hx
    have hgk := uniEx_nonneg hU σ k hx
    dsimp only [fD, fG]
    rcases hijk with hi | hj | hk
    · have hij0 : uniHex hU σ i j x = 0 := by rw [uniHex_eq_min hU σ i j hx, hi, min_eq_left hgj]
      have hik0 : uniHex hU σ i k x = 0 := by rw [uniHex_eq_min hU σ i k hx, hi, min_eq_left hgk]
      by_cases h1 : 0 < uniEx hU σ j x <;> by_cases h2 : 0 < uniEx hU σ k x
      · rw [Set.indicator_of_mem (show x ∈ ({y | 0 < uniEx hU σ j y} : Set _) from h1),
            Set.indicator_of_mem (show x ∈ ({y | 0 < uniEx hU σ k y} : Set _) from h2),
            hi, hij0, hik0]; norm_num
      · rw [Set.indicator_of_mem (show x ∈ ({y | 0 < uniEx hU σ j y} : Set _) from h1),
            Set.indicator_of_notMem (show x ∉ ({y | 0 < uniEx hU σ k y} : Set _) from h2),
            hi, hij0, hik0]; norm_num
      · rw [Set.indicator_of_notMem (show x ∉ ({y | 0 < uniEx hU σ j y} : Set _) from h1),
            Set.indicator_of_mem (show x ∈ ({y | 0 < uniEx hU σ k y} : Set _) from h2),
            hi, hij0, hik0]; norm_num
      · rw [Set.indicator_of_notMem (show x ∉ ({y | 0 < uniEx hU σ j y} : Set _) from h1),
            Set.indicator_of_notMem (show x ∉ ({y | 0 < uniEx hU σ k y} : Set _) from h2),
            hi, hij0, hik0]; norm_num
    · have hij0 : uniHex hU σ i j x = 0 := by rw [uniHex_eq_min hU σ i j hx, hj, min_eq_right hgi]
      have hnj : x ∉ ({y | 0 < uniEx hU σ j y} : Set _) := by
        change ¬ (0 < uniEx hU σ j x); linarith
      rw [hij0, Set.indicator_of_notMem hnj]
      by_cases h2 : 0 < uniEx hU σ k x
      · rw [Set.indicator_of_mem (show x ∈ ({y | 0 < uniEx hU σ k y} : Set _) from h2)]; linarith
      · rw [Set.indicator_of_notMem (show x ∉ ({y | 0 < uniEx hU σ k y} : Set _) from h2)]
        have hk0 : uniEx hU σ k x = 0 := by linarith
        have hik0 : uniHex hU σ i k x = 0 := by
          rw [uniHex_eq_min hU σ i k hx, hk0, min_eq_right hgi]
        rw [hik0]; nlinarith
    · have hik0 : uniHex hU σ i k x = 0 := by rw [uniHex_eq_min hU σ i k hx, hk, min_eq_right hgi]
      have hnk : x ∉ ({y | 0 < uniEx hU σ k y} : Set _) := by
        change ¬ (0 < uniEx hU σ k x); linarith
      rw [hik0, Set.indicator_of_notMem hnk]
      by_cases h1 : 0 < uniEx hU σ j x
      · rw [Set.indicator_of_mem (show x ∈ ({y | 0 < uniEx hU σ j y} : Set _) from h1)]; linarith
      · rw [Set.indicator_of_notMem (show x ∉ ({y | 0 < uniEx hU σ j y} : Set _) from h1)]
        have hj0 : uniEx hU σ j x = 0 := by linarith
        have hij0 : uniHex hU σ i j x = 0 := by
          rw [uniHex_eq_min hU σ i j hx, hj0, min_eq_right hgi]
        rw [hij0]; nlinarith
  have hLam_le : ∀ i j : Fin 3, i ≠ j → uniLam hU σ i j + uniLam hU σ j i ≤ uniK hU σ i j := by
    intro i j _
    unfold uniLam uniK
    have h1 : IntegrableOn (Set.indicator {x | uniEx hU σ j x < uniEx hU σ i x}
        (fun x => uniHex hU σ i j x ^ 2)) (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniHex hU σ i j).pow 2).continuousOn.integrableOn_compact
        isCompact_orderPolytope |>.indicator
        (isOpen_lt (continuous_uniEx hU σ j) (continuous_uniEx hU σ i)).measurableSet
    have h2 : IntegrableOn (Set.indicator {x | uniEx hU σ i x < uniEx hU σ j x}
        (fun x => uniHex hU σ j i x ^ 2)) (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniHex hU σ j i).pow 2).continuousOn.integrableOn_compact
        isCompact_orderPolytope |>.indicator
        (isOpen_lt (continuous_uniEx hU σ i) (continuous_uniEx hU σ j)).measurableSet
    have h3 : IntegrableOn (fun x => uniHex hU σ i j x ^ 2)
        (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniHex hU σ i j).pow 2).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have h12 : IntegrableOn (fun x =>
        Set.indicator {x | uniEx hU σ j x < uniEx hU σ i x} (fun x => uniHex hU σ i j x ^ 2) x +
        Set.indicator {x | uniEx hU σ i x < uniEx hU σ j x} (fun x => uniHex hU σ j i x ^ 2) x)
        (orderPolytope (UniBase T hU)) volume := h1.add h2
    rw [← add_div, ← polyExpect_add h1 h2]
    refine div_le_div_of_nonneg_right (polyExpect_le_polyExpect h12 h3 fun x _ => ?_)
      (by norm_num)
    by_cases hlt1 : uniEx hU σ j x < uniEx hU σ i x
    · have hnot2 : ¬ (uniEx hU σ i x < uniEx hU σ j x) := lt_asymm hlt1
      rw [Set.indicator_of_mem (show x ∈ ({y | uniEx hU σ j y < uniEx hU σ i y} : Set _) from hlt1),
          Set.indicator_of_notMem
            (show x ∉ ({y | uniEx hU σ i y < uniEx hU σ j y} : Set _) from hnot2)]
      linarith
    · rw [Set.indicator_of_notMem
            (show x ∉ ({y | uniEx hU σ j y < uniEx hU σ i y} : Set _) from hlt1)]
      by_cases hlt2 : uniEx hU σ i x < uniEx hU σ j x
      · rw [Set.indicator_of_mem
              (show x ∈ ({y | uniEx hU σ i y < uniEx hU σ j y} : Set _) from hlt2),
            uniHex_comm hU σ j i x]
        linarith
      · rw [Set.indicator_of_notMem
              (show x ∉ ({y | uniEx hU σ i y < uniEx hU σ j y} : Set _) from hlt2)]
        linarith [sq_nonneg (uniHex hU σ i j x)]
  have hK_le : ∀ i j : Fin 3, uniK hU σ i j ≤ uniD_m hU σ i j := by
    intro i j
    unfold uniK uniD_m
    rw [← polyExpect_div_const 2]
    have h1 : IntegrableOn (fun x => uniHex hU σ i j x ^ 2 / 2)
        (orderPolytope (UniBase T hU)) volume :=
      (((continuous_uniHex hU σ i j).pow 2).div_const 2).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have h2 : IntegrableOn (fun x => uniEx hU σ i x * uniHex hU σ i j x -
        uniHex hU σ i j x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
      (((continuous_uniEx hU σ i).mul (continuous_uniHex hU σ i j)).sub
        (((continuous_uniHex hU σ i j).pow 2).div_const 2)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    refine polyExpect_le_polyExpect h1 h2 fun x hx => ?_
    have hnn := uniHex_nonneg hU σ i j hx
    have hle := uniHex_le_left hU σ i j hx
    nlinarith
  exact ⟨hP_le, hD_le, hLam_le, hK_le⟩

/-- All 24 second-order cone inequalities of `UnilateralPinCert.socList` hold for `uniVec hU σ`. -/
lemma uni_soc_cuts {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    (∀ i j : Fin 3, uniP hU σ i j ^ 2 ≤ 4 * uniC hU * uniK hU σ i j) ∧
    (∀ i : Fin 3, uniL hU σ i ^ 2 ≤ 4 * uniC hU * uniA hU σ i) ∧
    (∀ i j : Fin 3, (uniD_m hU σ i j + uniK hU σ i j) ^ 2 ≤ 4 * uniA hU σ i * uniK hU σ i j) ∧
    (∀ i j : Fin 3, (uniD_m hU σ i j - uniK hU σ i j) ^ 2 ≤
      4 * uniLam hU σ i j * uniGam hU σ i j) ∧
    (∀ i j : Fin 3,
      ((uniC hU + uniL hU σ i + uniD_m hU σ i j) +
        (uniC hU + uniL hU σ j + uniD_m hU σ j i)) ^ 2 ≤
      4 * (uniC hU + uniL hU σ i + uniA hU σ i) * (uniC hU + uniL hU σ j + uniA hU σ j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hc := polyExpect_cauchy_sq (continuous_uniB hU) (continuous_uniHex hU σ i j)
    unfold uniP uniC uniK; linarith
  · intro i
    have hc := polyExpect_cauchy_sq (continuous_uniB hU) (continuous_uniEx hU σ i)
    unfold uniL uniC uniA; linarith
  · intro i j
    have hc := polyExpect_cauchy_sq (continuous_uniEx hU σ i) (continuous_uniHex hU σ i j)
    have hsum : uniD_m hU σ i j + uniK hU σ i j =
        polyExpect (fun x => uniEx hU σ i x * uniHex hU σ i j x) := by
      unfold uniD_m uniK
      have h1 : IntegrableOn (fun x => uniEx hU σ i x * uniHex hU σ i j x -
          uniHex hU σ i j x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
        (((continuous_uniEx hU σ i).mul (continuous_uniHex hU σ i j)).sub
          (((continuous_uniHex hU σ i j).pow 2).div_const 2)).continuousOn.integrableOn_compact
          isCompact_orderPolytope
      have h2 : IntegrableOn (fun x => uniHex hU σ i j x ^ 2 / 2)
          (orderPolytope (UniBase T hU)) volume :=
        (((continuous_uniHex hU σ i j).pow 2).div_const 2).continuousOn.integrableOn_compact
          isCompact_orderPolytope
      rw [← polyExpect_div_const 2, ← polyExpect_add h1 h2]
      exact polyExpect_congr fun x _ => by ring
    rw [hsum]; unfold uniA uniK; linarith
  · intro i j
    let S₁ : Set (UniBase T hU → ℝ) := {x | uniEx hU σ j x < uniEx hU σ i x}
    let S₂ : Set (UniBase T hU → ℝ) := {x | 0 < uniEx hU σ j x}
    have hS₁ : MeasurableSet S₁ :=
      (isOpen_lt (continuous_uniEx hU σ j) (continuous_uniEx hU σ i)).measurableSet
    have hS₂ : MeasurableSet S₂ :=
      (isOpen_lt continuous_const (continuous_uniEx hU σ j)).measurableSet
    let f : (UniBase T hU → ℝ) → ℝ := Set.indicator S₁ (fun x => uniHex hU σ i j x)
    let g : (UniBase T hU → ℝ) → ℝ :=
      Set.indicator S₂ (fun x => uniEx hU σ i x - uniHex hU σ i j x)
    have hf2_eq : (fun x => f x ^ 2) = Set.indicator S₁ (fun x => uniHex hU σ i j x ^ 2) := by
      ext x; by_cases h : x ∈ S₁ <;> simp [f, Set.indicator, h]
    have hg2_eq : (fun x => g x ^ 2) =
        Set.indicator S₂ (fun x => (uniEx hU σ i x - uniHex hU σ i j x) ^ 2) := by
      ext x; by_cases h : x ∈ S₂ <;> simp [g, Set.indicator, h]
    have hfg_eq : ∀ {x}, x ∈ orderPolytope (UniBase T hU) →
        f x * g x = (uniEx hU σ i x - uniHex hU σ i j x) * uniHex hU σ i j x := by
      intro x hx; dsimp only [f, g]
      by_cases h1 : uniEx hU σ j x < uniEx hU σ i x
      · rw [Set.indicator_of_mem (show x ∈ S₁ from h1)]
        by_cases h2 : 0 < uniEx hU σ j x
        · rw [Set.indicator_of_mem (show x ∈ S₂ from h2)]; ring
        · rw [Set.indicator_of_notMem (show x ∉ S₂ from h2)]
          have hj0 : uniEx hU σ j x = 0 := le_antisymm (not_lt.1 h2) (uniEx_nonneg hU σ j hx)
          have hh0 : uniHex hU σ i j x = 0 := by
            rw [uniHex_eq_min hU σ i j hx, hj0, min_eq_right (uniEx_nonneg hU σ i hx)]
          rw [hh0]; ring
      · rw [Set.indicator_of_notMem (show x ∉ S₁ from h1)]
        have hle : uniEx hU σ i x ≤ uniEx hU σ j x := not_lt.1 h1
        have hheq : uniHex hU σ i j x = uniEx hU σ i x := by
          rw [uniHex_eq_min hU σ i j hx, min_eq_left hle]
        rw [hheq]; ring
    have hf2_int : IntegrableOn (fun x => f x ^ 2) (orderPolytope (UniBase T hU)) volume := by
      rw [hf2_eq]
      exact ((continuous_uniHex hU σ i j).pow 2).continuousOn.integrableOn_compact
        isCompact_orderPolytope |>.indicator hS₁
    have hg2_int : IntegrableOn (fun x => g x ^ 2) (orderPolytope (UniBase T hU)) volume := by
      rw [hg2_eq]
      exact (((continuous_uniEx hU σ i).sub (continuous_uniHex hU σ i j)).pow
        2).continuousOn.integrableOn_compact isCompact_orderPolytope |>.indicator hS₂
    have hfg_int : IntegrableOn (fun x => f x * g x) (orderPolytope (UniBase T hU)) volume :=
      ((((continuous_uniEx hU σ i).sub (continuous_uniHex hU σ i j)).mul
        (continuous_uniHex hU σ i j)).continuousOn.integrableOn_compact
          isCompact_orderPolytope).congr_fun
        (fun _ hx => (hfg_eq hx).symm) isCompact_orderPolytope.measurableSet
    have hc := polyExpect_cauchy_sq_integrable hf2_int hg2_int hfg_int
    have hsub : uniD_m hU σ i j - uniK hU σ i j = polyExpect (fun x => f x * g x) := by
      unfold uniD_m uniK
      have h1 : IntegrableOn (fun x => uniEx hU σ i x * uniHex hU σ i j x -
          uniHex hU σ i j x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
        (((continuous_uniEx hU σ i).mul (continuous_uniHex hU σ i j)).sub
          (((continuous_uniHex hU σ i j).pow 2).div_const 2)).continuousOn.integrableOn_compact
          isCompact_orderPolytope
      have h2 : IntegrableOn (fun x => uniHex hU σ i j x ^ 2 / 2)
          (orderPolytope (UniBase T hU)) volume :=
        (((continuous_uniHex hU σ i j).pow 2).div_const 2).continuousOn.integrableOn_compact
          isCompact_orderPolytope
      rw [← polyExpect_div_const 2, ← polyExpect_sub h1 h2]
      exact polyExpect_congr fun _ hx => by rw [hfg_eq hx]; ring
    rw [hsub]
    rw [hf2_eq, hg2_eq] at hc
    unfold uniLam uniGam; linarith
  · intro i j
    rw [uniW_eq_expect hU σ i j, uniW_eq_expect hU σ j i,
        uniQ_eq_expect hU σ i, uniQ_eq_expect hU σ j]
    have h1 : IntegrableOn (fun x => uniG hU σ i x * uniH hU σ i j x -
        uniH hU σ i j x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
      (((continuous_uniG hU σ i).mul (continuous_uniH hU σ i j)).sub
        (((continuous_uniH hU σ i j).pow 2).div_const 2)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have h2 : IntegrableOn (fun x => uniG hU σ j x * uniH hU σ j i x -
        uniH hU σ j i x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
      (((continuous_uniG hU σ j).mul (continuous_uniH hU σ j i)).sub
        (((continuous_uniH hU σ j i).pow 2).div_const 2)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    rw [← polyExpect_add h1 h2]
    have heq : polyExpect (fun x => (uniG hU σ i x * uniH hU σ i j x - uniH hU σ i j x ^ 2 / 2) +
        (uniG hU σ j x * uniH hU σ j i x - uniH hU σ j i x ^ 2 / 2)) =
        polyExpect (fun x => uniG hU σ i x * uniG hU σ j x) := by
      refine polyExpect_congr fun x hx => ?_
      have hH_ij : uniH hU σ i j x = min (uniG hU σ i x) (uniG hU σ j x) := gap_union _ _ hx
      have hH_ji : uniH hU σ j i x = min (uniG hU σ i x) (uniG hU σ j x) := by
        unfold uniH uniG; rw [gap_union _ _ hx, min_comm]
      rw [hH_ij, hH_ji]
      rcases le_total (uniG hU σ i x) (uniG hU σ j x) with hle | hle
      · rw [min_eq_left hle]; ring
      · rw [min_eq_right hle]; ring
    rw [heq]
    have hc := polyExpect_cauchy_sq (continuous_uniG hU σ i) (continuous_uniG hU σ j)
    linarith

/-- The 7 Gram basis functions `[B, h_01, h_02, h_12, r_0, r_1, r_2]` on `orderPolytope UniBase`. -/
private noncomputable def uniGramFn {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    ℕ → (UniBase T hU → ℝ) → ℝ
  | 0 => uniB hU
  | 1 => uniHex hU σ 0 1
  | 2 => uniHex hU σ 0 2
  | 3 => uniHex hU σ 1 2
  | 4 => fun x => uniEx hU σ 0 x - uniHex hU σ 0 1 x - uniHex hU σ 0 2 x
  | 5 => fun x => uniEx hU σ 1 x - uniHex hU σ 1 0 x - uniHex hU σ 1 2 x
  | 6 => fun x => uniEx hU σ 2 x - uniHex hU σ 2 0 x - uniHex hU σ 2 1 x
  | _ => fun _ => 0

private lemma continuous_uniGramFn {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (r : ℕ) : Continuous (uniGramFn hU σ r) := by
  match r with
  | 0 => exact continuous_uniB hU
  | 1 => exact continuous_uniHex hU σ 0 1
  | 2 => exact continuous_uniHex hU σ 0 2
  | 3 => exact continuous_uniHex hU σ 1 2
  | 4 =>
    exact ((continuous_uniEx hU σ 0).sub (continuous_uniHex hU σ 0 1)).sub
      (continuous_uniHex hU σ 0 2)
  | 5 =>
    exact ((continuous_uniEx hU σ 1).sub (continuous_uniHex hU σ 1 0)).sub
      (continuous_uniHex hU σ 1 2)
  | 6 =>
    exact ((continuous_uniEx hU σ 2).sub (continuous_uniHex hU σ 2 0)).sub
      (continuous_uniHex hU σ 2 1)
  | _ + 7 => exact continuous_const

private lemma uniGramFn_orth {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    {x : UniBase T hU → ℝ} (hx : x ∈ orderPolytope (UniBase T hU)) :
    uniHex hU σ 0 1 x * uniHex hU σ 0 2 x = 0 ∧
    uniHex hU σ 0 1 x * uniHex hU σ 1 2 x = 0 ∧
    uniHex hU σ 0 2 x * uniHex hU σ 1 2 x = 0 ∧
    uniGramFn hU σ 4 x * uniGramFn hU σ 5 x = 0 ∧
    uniGramFn hU σ 4 x * uniGramFn hU σ 6 x = 0 ∧
    uniGramFn hU σ 5 x * uniGramFn hU σ 6 x = 0 ∧
    uniHex hU σ 0 1 x * uniGramFn hU σ 6 x = 0 ∧
    uniHex hU σ 0 2 x * uniGramFn hU σ 5 x = 0 ∧
    uniHex hU σ 1 2 x * uniGramFn hU σ 4 x = 0 := by
  have h0 := uniEx_nonneg hU σ 0 hx
  have h1 := uniEx_nonneg hU σ 1 hx
  have h2 := uniEx_nonneg hU σ 2 hx
  simp only [uniGramFn]
  rw [uniHex_comm hU σ 1 0 x, uniHex_comm hU σ 2 0 x, uniHex_comm hU σ 2 1 x]
  rw [uniHex_eq_min hU σ 0 1 hx, uniHex_eq_min hU σ 0 2 hx, uniHex_eq_min hU σ 1 2 hx]
  rcases uniEx_zero_of_three hU σ hx with hz0 | hz1 | hz2
  · rw [hz0, min_eq_left h1, min_eq_left h2]
    rcases le_total (uniEx hU σ 1 x) (uniEx hU σ 2 x) with hle | hle
    · rw [min_eq_left hle]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring⟩
    · rw [min_eq_right hle]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring⟩
  · rw [hz1, min_eq_right h0, min_eq_left h2]
    rcases le_total (uniEx hU σ 0 x) (uniEx hU σ 2 x) with hle | hle
    · rw [min_eq_left hle]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring⟩
    · rw [min_eq_right hle]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring⟩
  · rw [hz2, min_eq_right h0, min_eq_right h1]
    rcases le_total (uniEx hU σ 0 x) (uniEx hU σ 1 x) with hle | hle
    · rw [min_eq_left hle]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring⟩
    · rw [min_eq_right hle]; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring⟩

private lemma uniGram_aux {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      2 * (uniA hU σ i - uniD_m hU σ i j - uniD_m hU σ i k) =
      polyExpect (fun x => (uniEx hU σ i x - uniHex hU σ i j x - uniHex hU σ i k x) ^ 2)) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      uniD_m hU σ i j - uniK hU σ i j =
      polyExpect (fun x => uniHex hU σ i j x *
        (uniEx hU σ i x - uniHex hU σ i j x - uniHex hU σ i k x))) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      uniL hU σ i - uniP hU σ i j - uniP hU σ i k =
      polyExpect (fun x => uniB hU x *
        (uniEx hU σ i x - uniHex hU σ i j x - uniHex hU σ i k x))) := by
  have hprod0_all : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      ∀ x ∈ orderPolytope (UniBase T hU), uniHex hU σ i j x * uniHex hU σ i k x = 0 := by
    intro i j k hij hik hjk x hx
    rw [uniHex_eq_min hU σ i j hx, uniHex_eq_min hU σ i k hx]
    have hgi := uniEx_nonneg hU σ i hx
    have hgj := uniEx_nonneg hU σ j hx
    have hgk := uniEx_nonneg hU σ k hx
    have hijk : uniEx hU σ i x = 0 ∨ uniEx hU σ j x = 0 ∨ uniEx hU σ k x = 0 := by
      rcases uniEx_zero_of_three hU σ hx with h0 | h1 | h2
      · rcases fin3_cases_of_ne hij hik hjk 0 with h | h | h <;> rw [h] at h0 <;> tauto
      · rcases fin3_cases_of_ne hij hik hjk 1 with h | h | h <;> rw [h] at h1 <;> tauto
      · rcases fin3_cases_of_ne hij hik hjk 2 with h | h | h <;> rw [h] at h2 <;> tauto
    rcases hijk with hi | hj | hk
    · rw [hi, min_eq_left hgj]; ring
    · rw [hj, min_eq_right hgi]; ring
    · rw [hk, min_eq_right hgi]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j k hij hik hjk
    unfold uniA uniD_m
    have hi1 : IntegrableOn (fun x => uniEx hU σ i x ^ 2)
        (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniEx hU σ i).pow 2).continuousOn.integrableOn_compact isCompact_orderPolytope
    have hi2 : IntegrableOn (fun x => 2 * (uniEx hU σ i x * uniHex hU σ i j x -
        uniHex hU σ i j x ^ 2 / 2)) (orderPolytope (UniBase T hU)) volume :=
      (continuous_const.mul (((continuous_uniEx hU σ i).mul (continuous_uniHex hU σ i j)).sub
        (((continuous_uniHex hU σ i j).pow 2).div_const 2))).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hi3 : IntegrableOn (fun x => 2 * (uniEx hU σ i x * uniHex hU σ i k x -
        uniHex hU σ i k x ^ 2 / 2)) (orderPolytope (UniBase T hU)) volume :=
      (continuous_const.mul (((continuous_uniEx hU σ i).mul (continuous_uniHex hU σ i k)).sub
        (((continuous_uniHex hU σ i k).pow 2).div_const 2))).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hi12 : IntegrableOn (fun x => uniEx hU σ i x ^ 2 -
        2 * (uniEx hU σ i x * uniHex hU σ i j x - uniHex hU σ i j x ^ 2 / 2))
        (orderPolytope (UniBase T hU)) volume := hi1.sub hi2
    have hrew : 2 * (polyExpect (fun x => uniEx hU σ i x ^ 2) / 2 -
        polyExpect (fun x => uniEx hU σ i x * uniHex hU σ i j x - uniHex hU σ i j x ^ 2 / 2) -
        polyExpect (fun x => uniEx hU σ i x * uniHex hU σ i k x - uniHex hU σ i k x ^ 2 / 2)) =
        polyExpect (fun x => uniEx hU σ i x ^ 2) -
        2 * polyExpect (fun x => uniEx hU σ i x * uniHex hU σ i j x -
          uniHex hU σ i j x ^ 2 / 2) -
        2 * polyExpect (fun x => uniEx hU σ i x * uniHex hU σ i k x -
          uniHex hU σ i k x ^ 2 / 2) := by ring
    rw [hrew, ← polyExpect_const_mul 2, ← polyExpect_const_mul 2,
        ← polyExpect_sub hi1 hi2, ← polyExpect_sub hi12 hi3]
    refine polyExpect_congr fun x hx => ?_
    have hprod0 := hprod0_all hij hik hjk x hx
    linear_combination -2 * hprod0
  · intro i j k hij hik hjk
    unfold uniD_m uniK
    have hi1 : IntegrableOn (fun x => uniEx hU σ i x * uniHex hU σ i j x -
        uniHex hU σ i j x ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
      (((continuous_uniEx hU σ i).mul (continuous_uniHex hU σ i j)).sub
        (((continuous_uniHex hU σ i j).pow 2).div_const 2)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hi2 : IntegrableOn (fun x => uniHex hU σ i j x ^ 2 / 2)
        (orderPolytope (UniBase T hU)) volume :=
      (((continuous_uniHex hU σ i j).pow 2).div_const 2).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    rw [← polyExpect_div_const 2, ← polyExpect_sub hi1 hi2]
    refine polyExpect_congr fun x hx => ?_
    have hprod0 := hprod0_all hij hik hjk x hx
    linear_combination hprod0
  · intro i j k _ _ _
    unfold uniL uniP
    have hi1 : IntegrableOn (fun x => uniB hU x * uniEx hU σ i x)
        (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniB hU).mul (continuous_uniEx hU σ i)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hi2 : IntegrableOn (fun x => uniB hU x * uniHex hU σ i j x)
        (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniB hU).mul (continuous_uniHex hU σ i j)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hi3 : IntegrableOn (fun x => uniB hU x * uniHex hU σ i k x)
        (orderPolytope (UniBase T hU)) volume :=
      ((continuous_uniB hU).mul (continuous_uniHex hU σ i k)).continuousOn.integrableOn_compact
        isCompact_orderPolytope
    have hi12 : IntegrableOn (fun x => uniB hU x * uniEx hU σ i x -
        uniB hU x * uniHex hU σ i j x) (orderPolytope (UniBase T hU)) volume := hi1.sub hi2
    rw [← polyExpect_sub hi1 hi2, ← polyExpect_sub hi12 hi3]
    exact polyExpect_congr fun _ _ => by ring

private lemma uniGram_entry_lo {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (r : ℕ) (hr : r < 4) (s : ℕ) (hs : s < 7) :
    vDot (gramEntry r s) (uniVec hU σ) =
      polyExpect (fun x => uniGramFn hU σ r x * uniGramFn hU σ s x) := by
  obtain ⟨_, hhr, hBr⟩ := uniGram_aux hU σ
  have hzeroE : ∀ {f : (UniBase T hU → ℝ) → ℝ},
      (∀ x ∈ orderPolytope (UniBase T hU), f x = 0) → (0 : ℝ) = polyExpect f := by
    intro f hf
    rw [show polyExpect f = polyExpect (fun _ => 0) from polyExpect_congr hf]
    unfold polyExpect; simp
  match r, hr with
  | 0, _ =>
    match s, hs with
    | 0, _ =>
      rw [show gramEntry 0 0 = vScale 2 vC from rfl, vDot_vScale, vDot_vC_uni]
      unfold uniC; norm_num; rw [mul_div_cancel₀ _ (by norm_num)]
      exact polyExpect_congr fun _ _ => sq _
    | 1, _ =>
      rw [show gramEntry 0 1 = vF 0 1 from rfl, vDot_vF01]; exact polyExpect_congr fun _ _ => rfl
    | 2, _ =>
      rw [show gramEntry 0 2 = vF 0 2 from rfl, vDot_vF02]; exact polyExpect_congr fun _ _ => rfl
    | 3, _ =>
      rw [show gramEntry 0 3 = vF 1 2 from rfl, vDot_vF12]; exact polyExpect_congr fun _ _ => rfl
    | 4, _ =>
      rw [show gramEntry 0 4 = vSub (vSub (vL 0) (vF 0 1)) (vF 0 2) from rfl,
          vDot_vSub, vDot_vSub, vDot_vL0, vDot_vF01, vDot_vF02]
      exact hBr 0 1 2 (by decide) (by decide) (by decide)
    | 5, _ =>
      rw [show gramEntry 0 5 = vSub (vSub (vL 1) (vF 0 1)) (vF 1 2) from rfl,
          vDot_vSub, vDot_vSub, vDot_vL1, vDot_vF01, vDot_vF12, ← uniP_comm hU σ 1 0]
      exact hBr 1 0 2 (by decide) (by decide) (by decide)
    | 6, _ =>
      rw [show gramEntry 0 6 = vSub (vSub (vL 2) (vF 0 2)) (vF 1 2) from rfl,
          vDot_vSub, vDot_vSub, vDot_vL2, vDot_vF02, vDot_vF12,
          ← uniP_comm hU σ 2 0, ← uniP_comm hU σ 2 1]
      exact hBr 2 0 1 (by decide) (by decide) (by decide)
    | _ + 7, hs => omega
  | 1, _ =>
    match s, hs with
    | 0, _ =>
      rw [show gramEntry 1 0 = vF 0 1 from rfl, vDot_vF01]
      exact polyExpect_congr fun _ _ => mul_comm _ _
    | 1, _ =>
      rw [show gramEntry 1 1 = vScale 2 (vK 0 1) from rfl, vDot_vScale, vDot_vK01]
      unfold uniK; norm_num; rw [mul_div_cancel₀ _ (by norm_num)]
      exact polyExpect_congr fun _ _ => sq _
    | 2, _ =>
      rw [show gramEntry 1 2 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => (uniGramFn_orth hU σ hx).1
    | 3, _ =>
      rw [show gramEntry 1 3 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => (uniGramFn_orth hU σ hx).2.1
    | 4, _ =>
      rw [show gramEntry 1 4 = vSub (vD 0 1) (vK 0 1) from rfl, vDot_vSub, vDot_vD01, vDot_vK01]
      exact hhr 0 1 2 (by decide) (by decide) (by decide)
    | 5, _ =>
      rw [show gramEntry 1 5 = vSub (vD 1 0) (vK 0 1) from rfl, vDot_vSub, vDot_vD10, vDot_vK01,
          ← uniK_comm hU σ 1 0, hhr 1 0 2 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun x _ => by simp only [uniGramFn]; rw [uniHex_comm hU σ 0 1 x]
    | 6, _ =>
      rw [show gramEntry 1 6 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => (uniGramFn_orth hU σ hx).2.2.2.2.2.2.1
    | _ + 7, hs => omega
  | 2, _ =>
    match s, hs with
    | 0, _ =>
      rw [show gramEntry 2 0 = vF 0 2 from rfl, vDot_vF02]
      exact polyExpect_congr fun _ _ => mul_comm _ _
    | 1, _ =>
      rw [show gramEntry 2 1 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => by rw [mul_comm]; exact (uniGramFn_orth hU σ hx).1
    | 2, _ =>
      rw [show gramEntry 2 2 = vScale 2 (vK 0 2) from rfl, vDot_vScale, vDot_vK02]
      unfold uniK; norm_num; rw [mul_div_cancel₀ _ (by norm_num)]
      exact polyExpect_congr fun _ _ => sq _
    | 3, _ =>
      rw [show gramEntry 2 3 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => (uniGramFn_orth hU σ hx).2.2.1
    | 4, _ =>
      rw [show gramEntry 2 4 = vSub (vD 0 2) (vK 0 2) from rfl, vDot_vSub, vDot_vD02, vDot_vK02,
          hhr 0 2 1 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => by simp only [uniGramFn]; ring
    | 5, _ =>
      rw [show gramEntry 2 5 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => (uniGramFn_orth hU σ hx).2.2.2.2.2.2.2.1
    | 6, _ =>
      rw [show gramEntry 2 6 = vSub (vD 2 0) (vK 0 2) from rfl, vDot_vSub, vDot_vD20, vDot_vK02,
          ← uniK_comm hU σ 2 0, hhr 2 0 1 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun x _ => by simp only [uniGramFn]; rw [uniHex_comm hU σ 0 2 x]
    | _ + 7, hs => omega
  | 3, _ =>
    match s, hs with
    | 0, _ =>
      rw [show gramEntry 3 0 = vF 1 2 from rfl, vDot_vF12]
      exact polyExpect_congr fun _ _ => mul_comm _ _
    | 1, _ =>
      rw [show gramEntry 3 1 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => by rw [mul_comm]; exact (uniGramFn_orth hU σ hx).2.1
    | 2, _ =>
      rw [show gramEntry 3 2 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => by rw [mul_comm]; exact (uniGramFn_orth hU σ hx).2.2.1
    | 3, _ =>
      rw [show gramEntry 3 3 = vScale 2 (vK 1 2) from rfl, vDot_vScale, vDot_vK12]
      unfold uniK; norm_num; rw [mul_div_cancel₀ _ (by norm_num)]
      exact polyExpect_congr fun _ _ => sq _
    | 4, _ =>
      rw [show gramEntry 3 4 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => (uniGramFn_orth hU σ hx).2.2.2.2.2.2.2.2
    | 5, _ =>
      rw [show gramEntry 3 5 = vSub (vD 1 2) (vK 1 2) from rfl, vDot_vSub, vDot_vD12, vDot_vK12,
          hhr 1 2 0 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => by simp only [uniGramFn]; ring
    | 6, _ =>
      rw [show gramEntry 3 6 = vSub (vD 2 1) (vK 1 2) from rfl, vDot_vSub, vDot_vD21, vDot_vK12,
          ← uniK_comm hU σ 2 1, hhr 2 1 0 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun x _ => by simp only [uniGramFn]; rw [uniHex_comm hU σ 1 2 x]; ring
    | _ + 7, hs => omega
  | _ + 4, hr => omega

private lemma uniGram_entry_hi {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (r : ℕ) (hlo : 4 ≤ r) (hr : r < 7) (s : ℕ) (hs : s < 7) :
    vDot (gramEntry r s) (uniVec hU σ) =
      polyExpect (fun x => uniGramFn hU σ r x * uniGramFn hU σ s x) := by
  obtain ⟨hdiag_r, hhr, hBr⟩ := uniGram_aux hU σ
  have hzeroE : ∀ {f : (UniBase T hU → ℝ) → ℝ},
      (∀ x ∈ orderPolytope (UniBase T hU), f x = 0) → (0 : ℝ) = polyExpect f := by
    intro f hf
    rw [show polyExpect f = polyExpect (fun _ => 0) from polyExpect_congr hf]
    unfold polyExpect; simp
  match r, hlo, hr with
  | 4, _, _ =>
    match s, hs with
    | 0, _ =>
      rw [show gramEntry 4 0 = vSub (vSub (vL 0) (vF 0 1)) (vF 0 2) from rfl,
          vDot_vSub, vDot_vSub, vDot_vL0, vDot_vF01, vDot_vF02,
          hBr 0 1 2 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => mul_comm _ _
    | 1, _ =>
      rw [show gramEntry 4 1 = vSub (vD 0 1) (vK 0 1) from rfl, vDot_vSub, vDot_vD01, vDot_vK01,
          hhr 0 1 2 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => mul_comm _ _
    | 2, _ =>
      rw [show gramEntry 4 2 = vSub (vD 0 2) (vK 0 2) from rfl, vDot_vSub, vDot_vD02, vDot_vK02,
          hhr 0 2 1 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => by simp only [uniGramFn]; ring
    | 3, _ =>
      rw [show gramEntry 4 3 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => by rw [mul_comm]; exact (uniGramFn_orth hU σ hx).2.2.2.2.2.2.2.2
    | 4, _ =>
      rw [show gramEntry 4 4 = vScale 2 (vSub (vSub (vA 0) (vD 0 1)) (vD 0 2)) from rfl,
          vDot_vScale, vDot_vSub, vDot_vSub, vDot_vA0, vDot_vD01, vDot_vD02]; norm_num
      rw [hdiag_r 0 1 2 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => sq _
    | 5, _ =>
      rw [show gramEntry 4 5 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => (uniGramFn_orth hU σ hx).2.2.2.1
    | 6, _ =>
      rw [show gramEntry 4 6 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => (uniGramFn_orth hU σ hx).2.2.2.2.1
    | _ + 7, hs => omega
  | 5, _, _ =>
    match s, hs with
    | 0, _ =>
      rw [show gramEntry 5 0 = vSub (vSub (vL 1) (vF 0 1)) (vF 1 2) from rfl,
          vDot_vSub, vDot_vSub, vDot_vL1, vDot_vF01, vDot_vF12,
          ← uniP_comm hU σ 1 0, hBr 1 0 2 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => mul_comm _ _
    | 1, _ =>
      rw [show gramEntry 5 1 = vSub (vD 1 0) (vK 0 1) from rfl, vDot_vSub, vDot_vD10, vDot_vK01,
          ← uniK_comm hU σ 1 0, hhr 1 0 2 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun x _ => by simp only [uniGramFn]; rw [uniHex_comm hU σ 0 1 x]; ring
    | 2, _ =>
      rw [show gramEntry 5 2 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => by rw [mul_comm]; exact (uniGramFn_orth hU σ hx).2.2.2.2.2.2.2.1
    | 3, _ =>
      rw [show gramEntry 5 3 = vSub (vD 1 2) (vK 1 2) from rfl, vDot_vSub, vDot_vD12, vDot_vK12,
          hhr 1 2 0 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => by simp only [uniGramFn]; ring
    | 4, _ =>
      rw [show gramEntry 5 4 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => by rw [mul_comm]; exact (uniGramFn_orth hU σ hx).2.2.2.1
    | 5, _ =>
      rw [show gramEntry 5 5 = vScale 2 (vSub (vSub (vA 1) (vD 1 0)) (vD 1 2)) from rfl,
          vDot_vScale, vDot_vSub, vDot_vSub, vDot_vA1, vDot_vD10, vDot_vD12]; norm_num
      rw [hdiag_r 1 0 2 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => sq _
    | 6, _ =>
      rw [show gramEntry 5 6 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => (uniGramFn_orth hU σ hx).2.2.2.2.2.1
    | _ + 7, hs => omega
  | 6, _, _ =>
    match s, hs with
    | 0, _ =>
      rw [show gramEntry 6 0 = vSub (vSub (vL 2) (vF 0 2)) (vF 1 2) from rfl,
          vDot_vSub, vDot_vSub, vDot_vL2, vDot_vF02, vDot_vF12,
          ← uniP_comm hU σ 2 0, ← uniP_comm hU σ 2 1,
          hBr 2 0 1 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => mul_comm _ _
    | 1, _ =>
      rw [show gramEntry 6 1 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => by rw [mul_comm]; exact (uniGramFn_orth hU σ hx).2.2.2.2.2.2.1
    | 2, _ =>
      rw [show gramEntry 6 2 = vSub (vD 2 0) (vK 0 2) from rfl, vDot_vSub, vDot_vD20, vDot_vK02,
          ← uniK_comm hU σ 2 0, hhr 2 0 1 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun x _ => by simp only [uniGramFn]; rw [uniHex_comm hU σ 0 2 x]; ring
    | 3, _ =>
      rw [show gramEntry 6 3 = vSub (vD 2 1) (vK 1 2) from rfl, vDot_vSub, vDot_vD21, vDot_vK12,
          ← uniK_comm hU σ 2 1, hhr 2 1 0 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun x _ => by simp only [uniGramFn]; rw [uniHex_comm hU σ 1 2 x]; ring
    | 4, _ =>
      rw [show gramEntry 6 4 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => by rw [mul_comm]; exact (uniGramFn_orth hU σ hx).2.2.2.2.1
    | 5, _ =>
      rw [show gramEntry 6 5 = vZero from rfl, vDot_vZero]
      exact hzeroE fun _ hx => by rw [mul_comm]; exact (uniGramFn_orth hU σ hx).2.2.2.2.2.1
    | 6, _ =>
      rw [show gramEntry 6 6 = vScale 2 (vSub (vSub (vA 2) (vD 2 0)) (vD 2 1)) from rfl,
          vDot_vScale, vDot_vSub, vDot_vSub, vDot_vA2, vDot_vD20, vDot_vD21]; norm_num
      rw [hdiag_r 2 0 1 (by decide) (by decide) (by decide)]
      exact polyExpect_congr fun _ _ => sq _
    | _ + 7, hs => omega
  | 0, hlo, _ | 1, hlo, _ | 2, hlo, _ | 3, hlo, _ => omega
  | _ + 7, _, hr => omega

/-- The 7×7 Gram PSD matrix inequality for `(B, h_01, h_02, h_12, r_0, r_1, r_2)` on `uniVec`. -/
lemma uni_psd_valid {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (u : List Int) (_hu : u.length = 7) :
    0 ≤ ((List.range 7).map fun r =>
      ((List.range 7).map fun s =>
        ((u[r]?.getD 0 : Int) : ℝ) * ((u[s]?.getD 0 : Int) : ℝ) *
          vDot (gramEntry r s) (uniVec hU σ)).sum).sum := by
  let c : ℕ → ℝ := fun r => ((u[r]?.getD 0 : Int) : ℝ)
  have hgram_eq : ∀ r < 7, ∀ s < 7,
      vDot (gramEntry r s) (uniVec hU σ) =
        polyExpect (fun x => uniGramFn hU σ r x * uniGramFn hU σ s x) := by
    intro r hr s hs
    by_cases hlt : r < 4
    · exact uniGram_entry_lo hU σ r hlt s hs
    · exact uniGram_entry_hi hU σ r (by omega) hr s hs
  have hsum_eq : ((List.range 7).map fun r =>
      ((List.range 7).map fun s =>
        c r * c s * vDot (gramEntry r s) (uniVec hU σ)).sum).sum =
      polyExpect (fun x =>
        (c 0 * uniGramFn hU σ 0 x + c 1 * uniGramFn hU σ 1 x + c 2 * uniGramFn hU σ 2 x +
         c 3 * uniGramFn hU σ 3 x + c 4 * uniGramFn hU σ 4 x + c 5 * uniGramFn hU σ 5 x +
         c 6 * uniGramFn hU σ 6 x) ^ 2) := by
    have hterm : ∀ r < 7, ∀ s < 7,
        c r * c s * vDot (gramEntry r s) (uniVec hU σ) =
        polyExpect (fun x => c r * c s * (uniGramFn hU σ r x * uniGramFn hU σ s x)) := by
      intro r hr s hs
      rw [hgram_eq r hr s hs, ← polyExpect_const_mul]
    have hmap : ∀ (f : ℕ → (UniBase T hU → ℝ) → ℝ),
        (∀ k < 7, Continuous (f k)) →
        ((List.range 7).map fun k => polyExpect (f k)).sum =
        polyExpect (fun x => f 0 x + f 1 x + f 2 x + f 3 x + f 4 x + f 5 x + f 6 x) := by
      intro f hfc
      have hi : ∀ k < 7, IntegrableOn (f k) (orderPolytope (UniBase T hU)) volume := fun k hk =>
        (hfc k hk).continuousOn.integrableOn_compact isCompact_orderPolytope
      have h0 := hi 0 (by omega); have h1 := hi 1 (by omega); have h2 := hi 2 (by omega)
      have h3 := hi 3 (by omega); have h4 := hi 4 (by omega); have h5 := hi 5 (by omega)
      have h6 := hi 6 (by omega)
      have h56 : IntegrableOn (fun x => f 5 x + f 6 x)
          (orderPolytope (UniBase T hU)) volume := h5.add h6
      have h456 : IntegrableOn (fun x => f 4 x + (f 5 x + f 6 x))
          (orderPolytope (UniBase T hU)) volume := h4.add h56
      have h3456 : IntegrableOn (fun x => f 3 x + (f 4 x + (f 5 x + f 6 x)))
          (orderPolytope (UniBase T hU)) volume := h3.add h456
      have h23456 : IntegrableOn (fun x => f 2 x + (f 3 x + (f 4 x + (f 5 x + f 6 x))))
          (orderPolytope (UniBase T hU)) volume := h2.add h3456
      have h123456 : IntegrableOn (fun x => f 1 x + (f 2 x + (f 3 x + (f 4 x + (f 5 x + f 6 x)))))
          (orderPolytope (UniBase T hU)) volume := h1.add h23456
      have hr7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
      rw [hr7]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hpe : polyExpect (fun x => f 0 x + f 1 x + f 2 x + f 3 x + f 4 x + f 5 x + f 6 x) =
          polyExpect (fun x => f 0 x + (f 1 x + (f 2 x + (f 3 x + (f 4 x + (f 5 x + f 6 x)))))) :=
        polyExpect_congr fun _ _ => by ring
      rw [hpe, polyExpect_add h0 h123456, polyExpect_add h1 h23456, polyExpect_add h2 h3456,
          polyExpect_add h3 h456, polyExpect_add h4 h56, polyExpect_add h5 h6]
    have hinner : ∀ r ∈ List.range 7,
        ((List.range 7).map fun s => c r * c s * vDot (gramEntry r s) (uniVec hU σ)).sum =
        polyExpect (fun x => c r * uniGramFn hU σ r x *
          (c 0 * uniGramFn hU σ 0 x + c 1 * uniGramFn hU σ 1 x + c 2 * uniGramFn hU σ 2 x +
           c 3 * uniGramFn hU σ 3 x + c 4 * uniGramFn hU σ 4 x + c 5 * uniGramFn hU σ 5 x +
           c 6 * uniGramFn hU σ 6 x)) := by
      intro r hr
      have hr7 := List.mem_range.1 hr
      have h1 : ((List.range 7).map fun s => c r * c s * vDot (gramEntry r s) (uniVec hU σ)) =
          ((List.range 7).map fun s =>
            polyExpect (fun x => c r * c s * (uniGramFn hU σ r x * uniGramFn hU σ s x))) :=
        List.map_congr_left fun s hs => hterm r hr7 s (List.mem_range.1 hs)
      rw [h1, hmap (fun s x => c r * c s * (uniGramFn hU σ r x * uniGramFn hU σ s x))
        (fun s _ => continuous_const.mul ((continuous_uniGramFn hU σ r).mul
          (continuous_uniGramFn hU σ s)))]
      exact polyExpect_congr fun _ _ => by ring
    have hsum_cont : Continuous (fun x =>
        c 0 * uniGramFn hU σ 0 x + c 1 * uniGramFn hU σ 1 x + c 2 * uniGramFn hU σ 2 x +
        c 3 * uniGramFn hU σ 3 x + c 4 * uniGramFn hU σ 4 x + c 5 * uniGramFn hU σ 5 x +
        c 6 * uniGramFn hU σ 6 x) :=
      ((((((continuous_const.mul (continuous_uniGramFn hU σ 0)).add
        (continuous_const.mul (continuous_uniGramFn hU σ 1))).add
        (continuous_const.mul (continuous_uniGramFn hU σ 2))).add
        (continuous_const.mul (continuous_uniGramFn hU σ 3))).add
        (continuous_const.mul (continuous_uniGramFn hU σ 4))).add
        (continuous_const.mul (continuous_uniGramFn hU σ 5))).add
        (continuous_const.mul (continuous_uniGramFn hU σ 6))
    rw [List.map_congr_left hinner,
        hmap (fun r x => c r * uniGramFn hU σ r x *
          (c 0 * uniGramFn hU σ 0 x + c 1 * uniGramFn hU σ 1 x + c 2 * uniGramFn hU σ 2 x +
           c 3 * uniGramFn hU σ 3 x + c 4 * uniGramFn hU σ 4 x + c 5 * uniGramFn hU σ 5 x +
           c 6 * uniGramFn hU σ 6 x))
          (fun r _ => (continuous_const.mul (continuous_uniGramFn hU σ r)).mul hsum_cont)]
    exact polyExpect_congr fun _ _ => by ring
  rw [show ((List.range 7).map fun r => ((List.range 7).map fun s =>
      ((u[r]?.getD 0 : Int) : ℝ) * ((u[s]?.getD 0 : Int) : ℝ) *
        vDot (gramEntry r s) (uniVec hU σ)).sum).sum =
      polyExpect (fun x =>
        (c 0 * uniGramFn hU σ 0 x + c 1 * uniGramFn hU σ 1 x + c 2 * uniGramFn hU σ 2 x +
         c 3 * uniGramFn hU σ 3 x + c 4 * uniGramFn hU σ 4 x + c 5 * uniGramFn hU σ 5 x +
         c 6 * uniGramFn hU σ 6 x) ^ 2) from hsum_eq]
  exact polyExpect_nonneg fun _ _ => sq_nonneg _

/-- All harmonic and quadratic-envelope cuts on the unilateral triple moment cone. -/
lemma uni_harm_cuts {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      uniD_m hU σ i j * uniD_m hU σ i k ≤ (uniC hU + uniL hU σ i) ^ 2) ∧
    (∀ i j : Fin 3, i ≠ j →
      (uniL hU σ i - uniP hU σ i j) * (uniL hU σ j - uniP hU σ i j) ≤
        (uniC hU + uniP hU σ i j) ^ 2) ∧
    (∀ i : Fin 3,
      (uniC hU + uniL hU σ i + uniA hU σ i) * uniC hU ≤ (2 * uniC hU + uniL hU σ i) ^ 2) ∧
    (∀ i j : Fin 3, i ≠ j →
      (Real.sqrt (uniC hU + uniL hU σ i + uniA hU σ i) -
        Real.sqrt (uniC hU + uniP hU σ i j + uniK hU σ i j)) *
      (Real.sqrt (uniC hU + uniL hU σ j + uniA hU σ j) -
        Real.sqrt (uniC hU + uniP hU σ i j + uniK hU σ i j)) ≤
      uniC hU + uniP hU σ i j + uniK hU σ i j) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (Real.sqrt (uniC hU + uniL hU σ i + uniA hU σ i) - Real.sqrt (uniC hU)) *
      (Real.sqrt (uniC hU + uniP hU σ j k + uniK hU σ j k) - Real.sqrt (uniC hU)) ≤
      uniC hU) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (Real.sqrt (uniC hU + uniP hU σ i j + uniK hU σ i j) - Real.sqrt (uniC hU)) *
      (Real.sqrt (uniC hU + uniP hU σ i k + uniK hU σ i k) - Real.sqrt (uniC hU)) ≤
      uniC hU) := by
  have hun3 : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j ∪ uniE (hU := hU) σ k = uniD (hU := hU) := by
    intro i j k hij hik hjk
    rw [← uniE_union_three_eq_uniD (hU := hU) σ]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ext x <;>
      simp only [Finset.mem_union] <;> tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k hij hik hjk
    have hcomp := marked_gap_addSlot2_competition (Q := UniBase T hU) uniMark
      (uniE (hU := hU) σ i)
      (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j)
      (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ k)
      Finset.subset_union_left Finset.subset_union_left
      (uniE_union_lt_mark σ i j) (uniE_union_lt_mark σ i k)
    have hun : (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j) ∪
        (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ k) = uniD (hU := hU) := by
      rw [← hun3 i j k hij hik hjk]; ext x; simp only [Finset.mem_union]; tauto
    dsimp only at hcomp
    rw [hun] at hcomp
    have hW1 : polyExpect (fun x => gap uniMark (uniE (hU := hU) σ i) x *
        gap uniMark (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j) x -
        gap uniMark (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j) x ^ 2 / 2) =
        uniC hU + uniL hU σ i + uniD_m hU σ i j := (uniW_eq_expect hU σ i j).symm
    have hW2 : polyExpect (fun x => gap uniMark (uniE (hU := hU) σ i) x *
        gap uniMark (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ k) x -
        gap uniMark (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ k) x ^ 2 / 2) =
        uniC hU + uniL hU σ i + uniD_m hU σ i k := (uniW_eq_expect hU σ i k).symm
    have hS : polyExpect (fun x => gap uniMark (uniE (hU := hU) σ i) x *
        gap uniMark (uniD (hU := hU)) x - gap uniMark (uniD (hU := hU)) x ^ 2 / 2) =
        uniC hU + uniL hU σ i := (uniS_eq_expect hU σ i).symm
    rw [hW1, hW2, hS] at hcomp
    linarith
  · intro i j _
    have hcomp := marked_gap_addSlot2_first_competition (Q := UniBase T hU) uniMark
      (uniE (hU := hU) σ i) (uniE (hU := hU) σ j) (uniD (hU := hU))
      (uniE_subset_uniD σ i) (uniE_subset_uniD σ j) uniD_lt_mark
    dsimp only at hcomp
    have hSi : polyExpect (fun x => gap uniMark (uniE (hU := hU) σ i) x *
        gap uniMark (uniD (hU := hU)) x - gap uniMark (uniD (hU := hU)) x ^ 2 / 2) =
        uniC hU + uniL hU σ i := (uniS_eq_expect hU σ i).symm
    have hSj : polyExpect (fun x => gap uniMark (uniE (hU := hU) σ j) x *
        gap uniMark (uniD (hU := hU)) x - gap uniMark (uniD (hU := hU)) x ^ 2 / 2) =
        uniC hU + uniL hU σ j := (uniS_eq_expect hU σ j).symm
    have hSij : polyExpect (fun x => gap uniMark (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j) x *
        gap uniMark (uniD (hU := hU)) x - gap uniMark (uniD (hU := hU)) x ^ 2 / 2) =
        uniC hU + uniP hU σ i j := (uniS2_eq_expect hU σ i j).symm
    rw [hSi, hSj, hSij] at hcomp
    linarith
  · intro i
    have hq := marked_gap_quad_envelope (Q := UniBase T hU) uniMark
      (uniE (hU := hU) σ i) (uniD (hU := hU)) (uniE_lt_mark σ i) uniD_lt_mark
    have hGB : polyExpect (fun x => gap uniMark (uniE (hU := hU) σ i) x *
        gap uniMark (uniD (hU := hU)) x) = 2 * uniC hU + uniL hU σ i := by
      unfold uniC uniL
      have h1 : IntegrableOn (fun x => uniB hU x ^ 2)
          (orderPolytope (UniBase T hU)) volume :=
        ((continuous_uniB hU).pow 2).continuousOn.integrableOn_compact isCompact_orderPolytope
      have h2 : IntegrableOn (fun x => uniB hU x * uniEx hU σ i x)
          (orderPolytope (UniBase T hU)) volume :=
        ((continuous_uniB hU).mul (continuous_uniEx hU σ i)).continuousOn.integrableOn_compact
          isCompact_orderPolytope
      rw [mul_div_cancel₀ _ (by norm_num), ← polyExpect_add h1 h2]
      exact polyExpect_congr fun x _ => by unfold uniEx uniG uniB; ring
    rw [uniQ_eq_expect hU σ i]
    rw [hGB] at hq
    exact hq
  · intro i j _
    have hr := marked_gap_rank2_two (Q := UniBase T hU) uniMark
      (uniE (hU := hU) σ i) (uniE (hU := hU) σ j) (uniE_lt_mark σ i) (uniE_lt_mark σ j)
    dsimp only at hr
    rw [uniQ_eq_expect hU σ i, uniQ_eq_expect hU σ j, uniQ2_eq_expect hU σ i j]
    exact hr
  · intro i j k hij hik hjk
    have hr := marked_gap_rank2_two (Q := UniBase T hU) uniMark
      (uniE (hU := hU) σ i) (uniE (hU := hU) σ j ∪ uniE (hU := hU) σ k)
      (uniE_lt_mark σ i) (uniE_union_lt_mark σ j k)
    have hun : uniE (hU := hU) σ i ∪ (uniE (hU := hU) σ j ∪ uniE (hU := hU) σ k) =
        uniD (hU := hU) := by rw [← Finset.union_assoc]; exact hun3 i j k hij hik hjk
    dsimp only at hr; rw [hun] at hr
    rw [uniQ_eq_expect hU σ i, uniQ2_eq_expect hU σ j k]
    exact hr
  · intro i j k hij hik hjk
    have hr := marked_gap_rank2_two (Q := UniBase T hU) uniMark
      (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j)
      (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ k)
      (uniE_union_lt_mark σ i j) (uniE_union_lt_mark σ i k)
    have hun : (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j) ∪
        (uniE (hU := hU) σ i ∪ uniE (hU := hU) σ k) = uniD (hU := hU) := by
      rw [← hun3 i j k hij hik hjk]; ext x; simp only [Finset.mem_union]; tauto
    dsimp only at hr; rw [hun] at hr
    rw [uniQ2_eq_expect hU σ i j, uniQ2_eq_expect hU σ i k]
    exact hr

/-- Helper for `uni_harmValid` on indices `0..9`. -/
private lemma uni_harmValid_lo {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (idx : ℕ) (hidx : idx < 10) :
    match harmList[idx]? with
    | none => True
    | some (deg, a, b, c) =>
        0 ≤ vDot a (uniVec hU σ) ∧ 0 ≤ vDot b (uniVec hU σ) ∧ 0 ≤ vDot c (uniVec hU σ) ∧
        (deg = 1 → vDot a (uniVec hU σ) * vDot b (uniVec hU σ) ≤ vDot c (uniVec hU σ) ^ 2) ∧
        (deg = 2 →
          (Real.sqrt (vDot a (uniVec hU σ)) - Real.sqrt (vDot c (uniVec hU σ))) *
            (Real.sqrt (vDot b (uniVec hU σ)) - Real.sqrt (vDot c (uniVec hU σ))) ≤
          vDot c (uniVec hU σ)) ∧
        (deg = 3 → vDot a (uniVec hU σ) * vDot b (uniVec hU σ) ≤ vDot c (uniVec hU σ) ^ 2) := by
  obtain ⟨hD, _, hQenv, _, hQijk, hQ2⟩ := uni_harm_cuts hU σ
  have hnn := uniVec_nonneg hU σ
  have hC_nn : 0 ≤ uniC hU := (uniC_pos hU).le
  have hL0 : 0 ≤ uniL hU σ 0 := hnn 1 (by omega)
  have hL1 : 0 ≤ uniL hU σ 1 := hnn 2 (by omega)
  have hD01 : 0 ≤ uniD_m hU σ 0 1 := hnn 4 (by omega)
  have hD02 : 0 ≤ uniD_m hU σ 0 2 := hnn 5 (by omega)
  have hD10 : 0 ≤ uniD_m hU σ 1 0 := hnn 6 (by omega)
  have hD12 : 0 ≤ uniD_m hU σ 1 2 := hnn 7 (by omega)
  have hP01 : 0 ≤ uniP hU σ 0 1 := hnn 10 (by omega)
  have hP02 : 0 ≤ uniP hU σ 0 2 := hnn 11 (by omega)
  have hP12 : 0 ≤ uniP hU σ 1 2 := hnn 12 (by omega)
  have hP10 : 0 ≤ uniP hU σ 1 0 := by rw [uniP_comm]; exact hP01
  have hK01 : 0 ≤ uniK hU σ 0 1 := hnn 13 (by omega)
  have hK02 : 0 ≤ uniK hU σ 0 2 := hnn 14 (by omega)
  have hK12 : 0 ≤ uniK hU σ 1 2 := hnn 15 (by omega)
  have hK10 : 0 ≤ uniK hU σ 1 0 := by rw [uniK_comm]; exact hK01
  have hA0 : 0 ≤ uniA hU σ 0 := hnn 16 (by omega)
  have hA1 : 0 ≤ uniA hU σ 1 := hnn 17 (by omega)
  match idx, hidx with
  | 0, _ =>
    rw [show harmList[0]? = some (1, vD 0 1, vD 0 2, vS 0) from rfl]
    dsimp only; rw [vDot_vD01, vDot_vD02, vDot_vS0]
    exact ⟨hD01, hD02, by linarith, fun _ => hD 0 1 2 (by decide) (by decide) (by decide),
      by simp, by simp⟩
  | 1, _ =>
    rw [show harmList[1]? = some (2, vQ 0, vQ2 1 2, vC) from rfl]
    dsimp only; rw [vDot_vQ0, vDot_vQ2_12, vDot_vC_uni]
    exact ⟨by linarith, by linarith, hC_nn, by simp,
      fun _ => hQijk 0 1 2 (by decide) (by decide) (by decide), by simp⟩
  | 2, _ =>
    rw [show harmList[2]? = some (3, vQ 0, vC, vAdd (vS 0) vC) from rfl]
    dsimp only; rw [vDot_vQ0, vDot_vC_uni, vDot_vAdd, vDot_vS0, vDot_vC_uni]
    exact ⟨by linarith, hC_nn, by linarith, by simp, by simp,
      fun _ => by convert hQenv 0 using 2; ring⟩
  | 3, _ =>
    rw [show harmList[3]? = some (2, vQ2 0 1, vQ2 0 2, vC) from rfl]
    dsimp only; rw [vDot_vQ2_01, vDot_vQ2_02, vDot_vC_uni]
    exact ⟨by linarith, by linarith, hC_nn, by simp,
      fun _ => hQ2 0 1 2 (by decide) (by decide) (by decide), by simp⟩
  | 4, _ =>
    rw [show harmList[4]? = some (2, vQ2 0 1, vQ2 0 2, vC) from rfl]
    dsimp only; rw [vDot_vQ2_01, vDot_vQ2_02, vDot_vC_uni]
    exact ⟨by linarith, by linarith, hC_nn, by simp,
      fun _ => hQ2 0 1 2 (by decide) (by decide) (by decide), by simp⟩
  | 5, _ =>
    rw [show harmList[5]? = some (1, vD 1 0, vD 1 2, vS 1) from rfl]
    dsimp only; rw [vDot_vD10, vDot_vD12, vDot_vS1]
    exact ⟨hD10, hD12, by linarith, fun _ => hD 1 0 2 (by decide) (by decide) (by decide),
      by simp, by simp⟩
  | 6, _ =>
    rw [show harmList[6]? = some (2, vQ 1, vQ2 0 2, vC) from rfl]
    dsimp only; rw [vDot_vQ1, vDot_vQ2_02, vDot_vC_uni]
    exact ⟨by linarith, by linarith, hC_nn, by simp,
      fun _ => hQijk 1 0 2 (by decide) (by decide) (by decide), by simp⟩
  | 7, _ =>
    rw [show harmList[7]? = some (3, vQ 1, vC, vAdd (vS 1) vC) from rfl]
    dsimp only; rw [vDot_vQ1, vDot_vC_uni, vDot_vAdd, vDot_vS1, vDot_vC_uni]
    exact ⟨by linarith, hC_nn, by linarith, by simp, by simp,
      fun _ => by convert hQenv 1 using 2; ring⟩
  | 8, _ =>
    rw [show harmList[8]? = some (2, vQ2 1 0, vQ2 1 2, vC) from rfl]
    dsimp only; rw [vDot_vQ2_10, vDot_vQ2_12, vDot_vC_uni]
    exact ⟨by linarith, by linarith, hC_nn, by simp,
      fun _ => hQ2 1 0 2 (by decide) (by decide) (by decide), by simp⟩
  | 9, _ =>
    rw [show harmList[9]? = some (2, vQ2 1 0, vQ2 1 2, vC) from rfl]
    dsimp only; rw [vDot_vQ2_10, vDot_vQ2_12, vDot_vC_uni]
    exact ⟨by linarith, by linarith, hC_nn, by simp,
      fun _ => hQ2 1 0 2 (by decide) (by decide) (by decide), by simp⟩
  | _ + 10, hidx => omega

/-- Helper for `uni_harmValid` on indices `10..20`. -/
private lemma uni_harmValid_hi {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (idx : ℕ) (hlo : 10 ≤ idx) (hhi : idx < 21) :
    match harmList[idx]? with
    | none => True
    | some (deg, a, b, c) =>
        0 ≤ vDot a (uniVec hU σ) ∧ 0 ≤ vDot b (uniVec hU σ) ∧ 0 ≤ vDot c (uniVec hU σ) ∧
        (deg = 1 → vDot a (uniVec hU σ) * vDot b (uniVec hU σ) ≤ vDot c (uniVec hU σ) ^ 2) ∧
        (deg = 2 →
          (Real.sqrt (vDot a (uniVec hU σ)) - Real.sqrt (vDot c (uniVec hU σ))) *
            (Real.sqrt (vDot b (uniVec hU σ)) - Real.sqrt (vDot c (uniVec hU σ))) ≤
          vDot c (uniVec hU σ)) ∧
        (deg = 3 → vDot a (uniVec hU σ) * vDot b (uniVec hU σ) ≤ vDot c (uniVec hU σ) ^ 2) := by
  obtain ⟨hD, hLP, hQenv, hQij, hQijk, hQ2⟩ := uni_harm_cuts hU σ
  obtain ⟨hP_le, _, _, _⟩ := uni_linear_cuts hU σ
  have hnn := uniVec_nonneg hU σ
  have hC_nn : 0 ≤ uniC hU := (uniC_pos hU).le
  have hL0 : 0 ≤ uniL hU σ 0 := hnn 1 (by omega)
  have hL1 : 0 ≤ uniL hU σ 1 := hnn 2 (by omega)
  have hL2 : 0 ≤ uniL hU σ 2 := hnn 3 (by omega)
  have hD20 : 0 ≤ uniD_m hU σ 2 0 := hnn 8 (by omega)
  have hD21 : 0 ≤ uniD_m hU σ 2 1 := hnn 9 (by omega)
  have hP01 : 0 ≤ uniP hU σ 0 1 := hnn 10 (by omega)
  have hP02 : 0 ≤ uniP hU σ 0 2 := hnn 11 (by omega)
  have hP12 : 0 ≤ uniP hU σ 1 2 := hnn 12 (by omega)
  have hP20 : 0 ≤ uniP hU σ 2 0 := by rw [uniP_comm]; exact hP02
  have hP21 : 0 ≤ uniP hU σ 2 1 := by rw [uniP_comm]; exact hP12
  have hK01 : 0 ≤ uniK hU σ 0 1 := hnn 13 (by omega)
  have hK02 : 0 ≤ uniK hU σ 0 2 := hnn 14 (by omega)
  have hK12 : 0 ≤ uniK hU σ 1 2 := hnn 15 (by omega)
  have hK20 : 0 ≤ uniK hU σ 2 0 := by rw [uniK_comm]; exact hK02
  have hK21 : 0 ≤ uniK hU σ 2 1 := by rw [uniK_comm]; exact hK12
  have hA0 : 0 ≤ uniA hU σ 0 := hnn 16 (by omega)
  have hA1 : 0 ≤ uniA hU σ 1 := hnn 17 (by omega)
  have hA2 : 0 ≤ uniA hU σ 2 := hnn 18 (by omega)
  have hLP_nn : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → 0 ≤ uniP hU σ i k →
      0 ≤ uniL hU σ i - uniP hU σ i j := fun i j k hij hik hjk hPik => by
    linarith [hP_le i j k hij hik hjk]
  match idx, hlo, hhi with
  | 10, _, _ =>
    rw [show harmList[10]? = some (1, vD 2 0, vD 2 1, vS 2) from rfl]
    dsimp only; rw [vDot_vD20, vDot_vD21, vDot_vS2]
    exact ⟨hD20, hD21, by linarith, fun _ => hD 2 0 1 (by decide) (by decide) (by decide),
      by simp, by simp⟩
  | 11, _, _ =>
    rw [show harmList[11]? = some (2, vQ 2, vQ2 0 1, vC) from rfl]
    dsimp only; rw [vDot_vQ2, vDot_vQ2_01, vDot_vC_uni]
    exact ⟨by linarith, by linarith, hC_nn, by simp,
      fun _ => hQijk 2 0 1 (by decide) (by decide) (by decide), by simp⟩
  | 12, _, _ =>
    rw [show harmList[12]? = some (3, vQ 2, vC, vAdd (vS 2) vC) from rfl]
    dsimp only; rw [vDot_vQ2, vDot_vC_uni, vDot_vAdd, vDot_vS2, vDot_vC_uni]
    exact ⟨by linarith, hC_nn, by linarith, by simp, by simp,
      fun _ => by convert hQenv 2 using 2; ring⟩
  | 13, _, _ =>
    rw [show harmList[13]? = some (2, vQ2 2 0, vQ2 2 1, vC) from rfl]
    dsimp only; rw [vDot_vQ2_20, vDot_vQ2_21, vDot_vC_uni]
    exact ⟨by linarith, by linarith, hC_nn, by simp,
      fun _ => hQ2 2 0 1 (by decide) (by decide) (by decide), by simp⟩
  | 14, _, _ =>
    rw [show harmList[14]? = some (2, vQ2 2 0, vQ2 2 1, vC) from rfl]
    dsimp only; rw [vDot_vQ2_20, vDot_vQ2_21, vDot_vC_uni]
    exact ⟨by linarith, by linarith, hC_nn, by simp,
      fun _ => hQ2 2 0 1 (by decide) (by decide) (by decide), by simp⟩
  | 15, _, _ =>
    rw [show harmList[15]? =
        some (1, vSub (vL 0) (vF 0 1), vSub (vL 1) (vF 0 1), vAdd vC (vF 0 1)) from rfl]
    dsimp only; rw [vDot_vSub, vDot_vSub, vDot_vAdd, vDot_vL0, vDot_vL1, vDot_vC_uni, vDot_vF01]
    exact ⟨hLP_nn 0 1 2 (by decide) (by decide) (by decide) hP02,
      by rw [uniP_comm]; exact hLP_nn 1 0 2 (by decide) (by decide) (by decide) hP12,
      by linarith, fun _ => hLP 0 1 (by decide), by simp, by simp⟩
  | 16, _, _ =>
    rw [show harmList[16]? = some (2, vQ 0, vQ 1, vQ2 0 1) from rfl]
    dsimp only; rw [vDot_vQ0, vDot_vQ1, vDot_vQ2_01]
    exact ⟨by linarith, by linarith, by linarith, by simp, fun _ => hQij 0 1 (by decide), by simp⟩
  | 17, _, _ =>
    rw [show harmList[17]? =
        some (1, vSub (vL 0) (vF 0 2), vSub (vL 2) (vF 0 2), vAdd vC (vF 0 2)) from rfl]
    dsimp only; rw [vDot_vSub, vDot_vSub, vDot_vAdd, vDot_vL0, vDot_vL2, vDot_vC_uni, vDot_vF02]
    exact ⟨hLP_nn 0 2 1 (by decide) (by decide) (by decide) hP01,
      by rw [uniP_comm]; exact hLP_nn 2 0 1 (by decide) (by decide) (by decide) hP21,
      by linarith, fun _ => hLP 0 2 (by decide), by simp, by simp⟩
  | 18, _, _ =>
    rw [show harmList[18]? = some (2, vQ 0, vQ 2, vQ2 0 2) from rfl]
    dsimp only; rw [vDot_vQ0, vDot_vQ2, vDot_vQ2_02]
    exact ⟨by linarith, by linarith, by linarith, by simp, fun _ => hQij 0 2 (by decide), by simp⟩
  | 19, _, _ =>
    rw [show harmList[19]? =
        some (1, vSub (vL 1) (vF 1 2), vSub (vL 2) (vF 1 2), vAdd vC (vF 1 2)) from rfl]
    dsimp only; rw [vDot_vSub, vDot_vSub, vDot_vAdd, vDot_vL1, vDot_vL2, vDot_vC_uni, vDot_vF12]
    exact ⟨hLP_nn 1 2 0 (by decide) (by decide) (by decide) (by rw [uniP_comm]; exact hP01),
      by rw [uniP_comm]; exact hLP_nn 2 1 0 (by decide) (by decide) (by decide) hP20,
      by linarith, fun _ => hLP 1 2 (by decide), by simp, by simp⟩
  | 20, _, _ =>
    rw [show harmList[20]? = some (2, vQ 1, vQ 2, vQ2 1 2) from rfl]
    dsimp only; rw [vDot_vQ1, vDot_vQ2, vDot_vQ2_12]
    exact ⟨by linarith, by linarith, by linarith, by simp, fun _ => hQij 1 2 (by decide), by simp⟩
  | 0, hlo, _ | 1, hlo, _ | 2, hlo, _ | 3, hlo, _ | 4, hlo, _
  | 5, hlo, _ | 6, hlo, _ | 7, hlo, _ | 8, hlo, _ | 9, hlo, _ => omega
  | _ + 21, _, hhi => omega

/-- Packaging `uni_harm_cuts` into `UnilateralPinCert.HarmValid (uniVec hU σ)`. -/
lemma uni_harmValid {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T) :
    HarmValid (uniVec hU σ) := by
  intro idx hidx
  have hlen : harmList.length = 21 := rfl
  rw [hlen] at hidx
  by_cases hlt : idx < 10
  · exact uni_harmValid_lo hU σ idx hlt
  · exact uni_harmValid_hi hU σ idx (by omega) hidx

/-- Vanishing of pair moments when no lower distinguisher omits `{σ i, σ j}`. -/
lemma uni_pair_zero_of_no_pair_omission {T : Finset α} (hU : IsUnilateralTriple T)
    (σ : Fin 3 ≃ T) {i j : Fin 3} (_hij : i ≠ j)
    (hno : ∀ d ∈ lowerDist T, ¬ ((σ i).1 ∈ omissionSet T d ∧ (σ j).1 ∈ omissionSet T d)) :
    uniP hU σ i j = 0 ∧ uniK hU σ i j = 0 ∧ uniD_m hU σ i j = 0 ∧ uniD_m hU σ j i = 0 := by
  have hun : uniE (hU := hU) σ i ∪ uniE (hU := hU) σ j = uniD (hU := hU) := by
    ext q; rcases q with ⟨⟨⟩ | x⟩
    · simp [uniE, uniD]
    · simp only [Finset.mem_union, uniE, uniD, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hxD
        by_contra hnot; push Not at hnot
        exact hno x.1 hxD ⟨hnot.1 hxD, hnot.2 hxD⟩
  have hh0 : ∀ x : UniBase T hU → ℝ, uniHex hU σ i j x = 0 := fun x => by
    unfold uniHex uniH uniB; rw [hun, sub_self]
  have hh0' : ∀ x : UniBase T hU → ℝ, uniHex hU σ j i x = 0 := fun x => by
    rw [uniHex_comm, hh0]
  have hzero : ∀ {f : (UniBase T hU → ℝ) → ℝ}, (∀ x, f x = 0) → polyExpect f = 0 := fun hf => by
    unfold polyExpect; simp [hf]
  refine ⟨hzero fun x => by simp [hh0 x], ?_, hzero fun x => by simp [hh0 x],
    hzero fun x => by simp [hh0' x]⟩
  unfold uniK; rw [hzero fun x => by simp [hh0 x]]; norm_num

end UniMomentCone

section UnilateralPinTheorems

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- Helper extracting the three canonical majority inequalities in raw moment form. -/
private lemma uni_canonical_maj_ineqs {T : Finset α} (hU : IsUnilateralTriple T)
    (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) :
    let W (i j : Fin 3) := uniC hU + uniL hU σ i + uniD_m hU σ i j
    let Z := vDot vZ (uniVec hU σ)
    2 * Z ≤ 3 * (W 0 1 + W 0 2 + W 2 0) ∧
    2 * Z ≤ 3 * (W 0 1 + W 0 2 + W 1 0) ∧
    2 * Z ≤ 3 * (W 0 1 + W 1 0 + W 1 2) := by
  intro W Z
  obtain ⟨hp01, hp02, hp12⟩ := uni_pair_probs hU σ
  have hZ : 0 < Z := uniZ_pos hU σ
  have h1 := hmaj 0 1 (by decide); rw [hp01] at h1
  have h2 := hmaj 0 2 (by decide); rw [hp02] at h2
  have h3 := hmaj 1 2 (by decide); rw [hp12] at h3
  have h1' := (le_div_iff₀ hZ).1 h1
  have h2' := (le_div_iff₀ hZ).1 h2
  have h3' := (le_div_iff₀ hZ).1 h3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Sole-Pair Rigidity (`balance-unilateral-triple-pin-bound.md`)**:
in a unilateral cap-2 triple with canonical `≥ 2/3` order `σ`, if at most one unordered pair of
elements of `T` occurs as an omission pair among lower distinguishers, then no lower distinguisher
can omit `{σ 0, σ 2}` or `{σ 1, σ 2}` (so any sole size-2 omission type must be `{σ 0, σ 1}`). -/
theorem sole_pair_is_01 {T : Finset α} (hU : IsUnilateralTriple T) (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1))
    (hsole : ∀ d₁ ∈ lowerDist T, ∀ d₂ ∈ lowerDist T,
      (omissionSet T d₁).card = 2 → (omissionSet T d₂).card = 2 →
      omissionSet T d₁ = omissionSet T d₂) :
    ∀ d ∈ lowerDist T,
      ¬ ((σ 0).1 ∈ omissionSet T d ∧ (σ 2).1 ∈ omissionSet T d) ∧
      ¬ ((σ 1).1 ∈ omissionSet T d ∧ (σ 2).1 ∈ omissionSet T d) := by
  obtain ⟨hm01, _, hm12⟩ := uni_canonical_maj_ineqs hU σ hmaj
  have hZ := vDot_vZ_uni hU σ
  have hC : 0 < uniC hU := uniC_pos hU
  have hnn := uniVec_nonneg hU σ
  have hL0 : 0 ≤ uniL hU σ 0 := hnn 1 (by omega)
  have hL1 : 0 ≤ uniL hU σ 1 := hnn 2 (by omega)
  have hL2 : 0 ≤ uniL hU σ 2 := hnn 3 (by omega)
  have hD02 : 0 ≤ uniD_m hU σ 0 2 := hnn 5 (by omega)
  have hD12 : 0 ≤ uniD_m hU σ 1 2 := hnn 7 (by omega)
  have hD20 : 0 ≤ uniD_m hU σ 2 0 := hnn 8 (by omega)
  have hD21 : 0 ≤ uniD_m hU σ 2 1 := hnn 9 (by omega)
  have hne : ∀ a b : Fin 3, a ≠ b → (σ a).1 ≠ (σ b).1 :=
    fun a b hab h => hab (σ.injective (Subtype.ext h))
  have hpair_eq : ∀ d ∈ lowerDist T, ∀ a b : Fin 3, a ≠ b →
      (σ a).1 ∈ omissionSet T d → (σ b).1 ∈ omissionSet T d →
      omissionSet T d = {(σ a).1, (σ b).1} := by
    intro d hd a b hab ha hb
    have hsub : ({(σ a).1, (σ b).1} : Finset α) ⊆ omissionSet T d := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact ha; exact hb
    have h2 : ({(σ a).1, (σ b).1} : Finset α).card = 2 :=
      Finset.card_pair (hne a b hab)
    have hcap := hU.2.2.1 d hd
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  intro d hd
  constructor
  · rintro ⟨h0, h2⟩
    have hdom := hpair_eq d hd 0 2 (by decide) h0 h2
    have hno01 : ∀ d' ∈ lowerDist T,
        ¬ ((σ 0).1 ∈ omissionSet T d' ∧ (σ 1).1 ∈ omissionSet T d') := by
      rintro d' hd' ⟨h0', h1'⟩
      have heq := hsole d hd d' hd' (by rw [hdom, Finset.card_pair (hne 0 2 (by decide))])
        (by rw [hpair_eq d' hd' 0 1 (by decide) h0' h1', Finset.card_pair (hne 0 1 (by decide))])
      rw [hdom, hpair_eq d' hd' 0 1 (by decide) h0' h1'] at heq
      have hmem : (σ 2).1 ∈ ({(σ 0).1, (σ 1).1} : Finset α) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hne 2 0 (by decide) h
      · exact hne 2 1 (by decide) h
    have hno12 : ∀ d' ∈ lowerDist T,
        ¬ ((σ 1).1 ∈ omissionSet T d' ∧ (σ 2).1 ∈ omissionSet T d') := by
      rintro d' hd' ⟨h1', h2'⟩
      have heq := hsole d hd d' hd' (by rw [hdom, Finset.card_pair (hne 0 2 (by decide))])
        (by rw [hpair_eq d' hd' 1 2 (by decide) h1' h2', Finset.card_pair (hne 1 2 (by decide))])
      rw [hdom, hpair_eq d' hd' 1 2 (by decide) h1' h2'] at heq
      have hmem : (σ 0).1 ∈ ({(σ 1).1, (σ 2).1} : Finset α) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hne 0 1 (by decide) h
      · exact hne 0 2 (by decide) h
    have hz01 := uni_pair_zero_of_no_pair_omission hU σ (by decide) hno01
    have hz12 := uni_pair_zero_of_no_pair_omission hU σ (by decide) hno12
    rw [hZ, hz01.2.2.1, hz01.2.2.2, hz12.2.2.1, hz12.2.2.2] at hm01 hm12
    linarith
  · rintro ⟨h1, h2⟩
    have hdom := hpair_eq d hd 1 2 (by decide) h1 h2
    have hno01 : ∀ d' ∈ lowerDist T,
        ¬ ((σ 0).1 ∈ omissionSet T d' ∧ (σ 1).1 ∈ omissionSet T d') := by
      rintro d' hd' ⟨h0', h1'⟩
      have heq := hsole d hd d' hd' (by rw [hdom, Finset.card_pair (hne 1 2 (by decide))])
        (by rw [hpair_eq d' hd' 0 1 (by decide) h0' h1', Finset.card_pair (hne 0 1 (by decide))])
      rw [hdom, hpair_eq d' hd' 0 1 (by decide) h0' h1'] at heq
      have hmem : (σ 2).1 ∈ ({(σ 0).1, (σ 1).1} : Finset α) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hne 2 0 (by decide) h
      · exact hne 2 1 (by decide) h
    have hno02 : ∀ d' ∈ lowerDist T,
        ¬ ((σ 0).1 ∈ omissionSet T d' ∧ (σ 2).1 ∈ omissionSet T d') := by
      rintro d' hd' ⟨h0', h2'⟩
      have heq := hsole d hd d' hd' (by rw [hdom, Finset.card_pair (hne 1 2 (by decide))])
        (by rw [hpair_eq d' hd' 0 2 (by decide) h0' h2', Finset.card_pair (hne 0 2 (by decide))])
      rw [hdom, hpair_eq d' hd' 0 2 (by decide) h0' h2'] at heq
      have hmem : (σ 1).1 ∈ ({(σ 0).1, (σ 2).1} : Finset α) := by
        rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hne 1 0 (by decide) h
      · exact hne 1 2 (by decide) h
    have hz01 := uni_pair_zero_of_no_pair_omission hU σ (by decide) hno01
    have hz02 := uni_pair_zero_of_no_pair_omission hU σ (by decide) hno02
    rw [hZ, hz01.2.2.1, hz01.2.2.2, hz02.2.2.1, hz02.2.2.2] at hm01 hm12
    linarith

/-- Algebraic contradiction for `x ≥ 9/10` (`balance-unilateral-pin-pair-free-eighth.lean`). -/
private lemma pairFree_largeX_contradiction (x a b t Q u : ℝ)
    (hX : 9 / 10 ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht : 1 + x ≤ t) (hCompete : x * (a - 1) ≤ 1)
    (hQ : 0 ≤ Q) (hCap : Q ≤ (1 + a) ^ 2)
    (hU : 0 < u) (hMajor : 2 * a - b + 4 * t ≤ u)
    (hMoment : u ^ 2 ≤ 2 * Q * (u - b - 2 * t)) : False := by
  have ht0 : 19 / 10 ≤ t := by linarith
  have hapos : 0 ≤ a - 1 := by linarith
  have ha0 : a ≤ 19 / 9 := by linarith [mul_le_mul_of_nonneg_right hX hapos]
  have hQt : Q ≤ 784 / 81 := by
    have hs := (sq_le_sq₀ (by linarith : 0 ≤ 1 + a) (by norm_num : (0 : ℝ) ≤ 28 / 9)).mpr
      (by linarith : 1 + a ≤ 28 / 9)
    linarith
  have hcenter : 0 < u - b - 2 * t := by
    by_contra! hn
    have hz := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * Q) hn
    nlinarith [sq_pos_of_pos hU]
  have hQb : 2 * (b + 2 * t) ≤ Q := by
    by_contra! hn
    have hz := mul_lt_mul_of_pos_right hn hcenter
    nlinarith [sq_nonneg (u - 2 * (b + 2 * t))]
  have hQbig : 48 / 5 ≤ Q := by linarith
  have habig : 209 / 100 < a := by
    by_contra! hn
    have hs := (sq_le_sq₀ (by linarith : 0 ≤ 1 + a) (by norm_num : (0 : ℝ) ≤ 309 / 100)).mpr
      (by linarith : 1 + a ≤ 309 / 100)
    nlinarith
  have hbb : b ≤ 392 / 81 - 19 / 5 := by linarith
  have hub : 107 / 10 ≤ u := by linarith
  have hterm : 0 ≤ u - 24 / 5 := by linarith
  have hbound : u ^ 2 ≤ (1568 / 81) * (u - 24 / 5) := by
    have hA := mul_le_mul_of_nonneg_left (show u - b - 2 * t ≤ u - 24 / 5 by linarith)
      (by linarith : 0 ≤ 2 * Q)
    have hB := mul_le_mul_of_nonneg_right (show 2 * Q ≤ 1568 / 81 by linarith) hterm
    exact hMoment.trans (hA.trans hB)
  have hg : 0 ≤ (u - 107 / 10) * (u + 107 / 10 - 1568 / 81) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Pair-Free Canonical-Last Pin Bound `< 1 / 8`** (`balance-unilateral-triple-pin-bound.md`):
in any unilateral cap-2 triple with canonical `≥ 2/3` order `σ`, if no lower distinguisher omits
`{σ 0, σ 2}` or `{σ 1, σ 2}` (in particular whenever there is at most one size-2 omission type),
then `pinProb T (σ 2).1 < 1 / 8`. -/
theorem unilateral_pair_free_pin_lt_eighth {T : Finset α} (hU : IsUnilateralTriple T)
    (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1))
    (hpf02 : ∀ d ∈ lowerDist T, ¬ ((σ 0).1 ∈ omissionSet T d ∧ (σ 2).1 ∈ omissionSet T d))
    (hpf12 : ∀ d ∈ lowerDist T, ¬ ((σ 1).1 ∈ omissionSet T d ∧ (σ 2).1 ∈ omissionSet T d)) :
    pinProb T (σ 2).1 < 1 / 8 := by
  have hz02 := uni_pair_zero_of_no_pair_omission hU σ (by decide) hpf02
  have hz12 := uni_pair_zero_of_no_pair_omission hU σ (by decide) hpf12
  obtain ⟨hm01, hm02, hm12⟩ := uni_canonical_maj_ineqs hU σ hmaj
  obtain ⟨_, hLP, hQenv, _, _, _⟩ := uni_harm_cuts hU σ
  have hC : 0 < uniC hU := uniC_pos hU
  have hnn := uniVec_nonneg hU σ
  have hL0 : 0 ≤ uniL hU σ 0 := hnn 1 (by omega)
  have hL1 : 0 ≤ uniL hU σ 1 := hnn 2 (by omega)
  have hL2 : 0 ≤ uniL hU σ 2 := hnn 3 (by omega)
  have hD01 : 0 ≤ uniD_m hU σ 0 1 := hnn 4 (by omega)
  have hD10 : 0 ≤ uniD_m hU σ 1 0 := hnn 6 (by omega)
  have hA0 : 0 ≤ uniA hU σ 0 := hnn 16 (by omega)
  let C := uniC hU
  let x := uniL hU σ 2 / C
  let a := 1 + uniL hU σ 0 / C
  let b := 1 + uniL hU σ 1 / C
  let t := 1 + x
  let X := (C + uniL hU σ 0 + uniD_m hU σ 0 1) / C
  let Y := (C + uniL hU σ 1 + uniD_m hU σ 1 0) / C
  let Q := (C + uniL hU σ 0 + uniA hU σ 0) / C
  let u := X + Y
  let Z' := vDot vZ (uniVec hU σ) / C
  have hZ'_eq : Z' = u + a + b + 2 * t := by
    dsimp only [Z', u, X, Y, a, b, t, x, C]
    rw [vDot_vZ_uni hU σ, hz02.2.2.1, hz02.2.2.2, hz12.2.2.1, hz12.2.2.2]
    field_simp [hC.ne']; ring
  have hm01' : 2 * Z' ≤ 3 * (X + a + t) := by
    have h1 := div_le_div_of_nonneg_right hm01 hC.le
    dsimp only [Z', X, a, t, x, C] at h1 ⊢
    rw [hz02.2.2.1, hz02.2.2.2] at h1
    field_simp [hC.ne'] at h1 ⊢; linarith
  have hm12' : 2 * Z' ≤ 3 * (X + Y + b) := by
    have h3 := div_le_div_of_nonneg_right hm12 hC.le
    dsimp only [Z', X, Y, b, C] at h3 ⊢
    rw [hz12.2.2.1] at h3
    field_simp [hC.ne'] at h3 ⊢; linarith
  have hx_lt : x < 9 / 10 := by
    by_contra hxge; push Not at hxge
    have ha1 : 1 ≤ a := by dsimp only [a]; linarith [div_nonneg hL0 hC.le]
    have hb1 : 1 ≤ b := by dsimp only [b]; linarith [div_nonneg hL1 hC.le]
    have hcomp : x * (a - 1) ≤ 1 := by
      have hc := hLP 0 2 (by decide)
      rw [hz02.1] at hc
      dsimp only [x, a, C]
      have hdiv := div_le_div_of_nonneg_right hc (sq_pos_of_pos hC).le
      field_simp [hC.ne'] at hdiv ⊢; linarith
    have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
    have hQ_cap : Q ≤ (1 + a) ^ 2 := by
      have hq := hQenv 0
      dsimp only [Q, a, C]
      have hdiv := div_le_div_of_nonneg_right hq (sq_pos_of_pos hC).le
      field_simp [hC.ne'] at hdiv ⊢; linarith
    have hu_eq : u = X + Y := rfl
    have ht_eq : t = 1 + x := rfl
    have hX_pos : 0 < X := by dsimp only [X, C]; positivity
    have hY_pos : 0 < Y := by dsimp only [Y, C]; positivity
    have hu_maj : 2 * a - b + 4 * t ≤ u := by linarith
    have hu_pos : 0 < u := by linarith
    have hXY_le : Y ≤ X := by
      have ha0 : a ≤ 19 / 9 := by
        have := mul_le_mul_of_nonneg_right hxge (show 0 ≤ a - 1 by linarith)
        linarith
      linarith
    have hX_le_Q : X ≤ Q := by
      dsimp only [X, Q, C]
      refine div_le_div_of_nonneg_right ?_ hC.le
      rw [uniW_eq_expect hU σ 0 1, uniQ_eq_expect hU σ 0, ← polyExpect_div_const 2]
      refine polyExpect_le_polyExpect
        ((((continuous_uniG hU σ 0).mul (continuous_uniH hU σ 0 1)).sub
          (((continuous_uniH hU σ 0 1).pow 2).div_const 2)).continuousOn.integrableOn_compact
          isCompact_orderPolytope)
        ((((continuous_uniG hU σ 0).pow 2).div_const 2).continuousOn.integrableOn_compact
          isCompact_orderPolytope)
        fun z _ => by nlinarith [sq_nonneg (uniG hU σ 0 z - uniH hU σ 0 1 z)]
    have hY_ge_H : (polyExpect (fun z => uniH hU σ 0 1 z ^ 2) / 2) / C ≤ Y := by
      dsimp only [Y, C]
      refine div_le_div_of_nonneg_right ?_ hC.le
      rw [uniW_eq_expect hU σ 1 0, ← polyExpect_div_const 2]
      refine polyExpect_le_polyExpect
        ((((continuous_uniH hU σ 0 1).pow 2).div_const 2).continuousOn.integrableOn_compact
          isCompact_orderPolytope)
        ((((continuous_uniG hU σ 1).mul (continuous_uniH hU σ 1 0)).sub
          (((continuous_uniH hU σ 1 0).pow 2).div_const 2)).continuousOn.integrableOn_compact
          isCompact_orderPolytope)
        fun z hz => by
          have hH_eq : uniH hU σ 1 0 z = uniH hU σ 0 1 z := by
            unfold uniH; rw [Finset.union_comm]
          have hH_nn : 0 ≤ uniH hU σ 0 1 z :=
            gap_nonneg (fun d hd => (uniE_union_lt_mark σ 0 1 d hd).le) hz
          have hH_le : uniH hU σ 0 1 z ≤ uniG hU σ 1 z := by
            unfold uniH uniG; rw [gap_union _ _ hz]; exact min_le_right _ _
          rw [hH_eq]; nlinarith
    have hXH_cauchy : (X + (polyExpect (fun z => uniH hU σ 0 1 z ^ 2) / 2) / C) ^ 2 ≤
        4 * Q * ((polyExpect (fun z => uniH hU σ 0 1 z ^ 2) / 2) / C) := by
      have hc := polyExpect_cauchy_sq (continuous_uniG hU σ 0) (continuous_uniH hU σ 0 1)
      have hsum : (C + uniL hU σ 0 + uniD_m hU σ 0 1) +
          polyExpect (fun z => uniH hU σ 0 1 z ^ 2) / 2 =
          polyExpect (fun z => uniG hU σ 0 z * uniH hU σ 0 1 z) := by
        dsimp only [C]
        rw [uniW_eq_expect hU σ 0 1, ← polyExpect_div_const 2]
        have hi1 : IntegrableOn (fun z => uniG hU σ 0 z * uniH hU σ 0 1 z -
            uniH hU σ 0 1 z ^ 2 / 2) (orderPolytope (UniBase T hU)) volume :=
          (((continuous_uniG hU σ 0).mul (continuous_uniH hU σ 0 1)).sub
            (((continuous_uniH hU σ 0 1).pow 2).div_const 2)).continuousOn.integrableOn_compact
            isCompact_orderPolytope
        have hi2 : IntegrableOn (fun z => uniH hU σ 0 1 z ^ 2 / 2)
            (orderPolytope (UniBase T hU)) volume :=
          (((continuous_uniH hU σ 0 1).pow 2).div_const 2).continuousOn.integrableOn_compact
            isCompact_orderPolytope
        rw [← polyExpect_add hi1 hi2]
        exact polyExpect_congr fun z _ => by ring
      dsimp only [X, Q, C]
      rw [← add_div, hsum, uniQ_eq_expect hU σ 0]
      have hdiv := div_le_div_of_nonneg_right hc (sq_pos_of_pos hC).le
      field_simp [hC.ne'] at hdiv ⊢; linarith
    let H' := (polyExpect (fun z => uniH hU σ 0 1 z ^ 2) / 2) / C
    have hH'_nn : 0 ≤ H' :=
      div_nonneg (div_nonneg (polyExpect_nonneg fun _ _ => sq_nonneg _) (by norm_num)) hC.le
    have hY_nn : 0 ≤ Y := le_trans hH'_nn hY_ge_H
    have hX_bound : X ≤ 2 * Real.sqrt (Q * H') - H' := by
      have hsq : (X + H') ^ 2 ≤ (2 * Real.sqrt (Q * H')) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ_nn hH'_nn)]; norm_num; linarith
      have hle := (sq_le_sq₀ (by dsimp only [X, C]; positivity)
        (by positivity : 0 ≤ 2 * Real.sqrt (Q * H'))).1 hsq
      linarith
    have hmono : 2 * Real.sqrt (Q * H') - H' ≤ 2 * Real.sqrt (Q * Y) - Y := by
      rw [Real.sqrt_mul hQ_nn, Real.sqrt_mul hQ_nn]
      have hs1 : Real.sqrt H' ≤ Real.sqrt Y := Real.sqrt_le_sqrt hY_ge_H
      have hs2 : Real.sqrt Y ≤ Real.sqrt Q := Real.sqrt_le_sqrt (hXY_le.trans hX_le_Q)
      have hmul : 0 ≤ (Real.sqrt Y - Real.sqrt H') *
          (2 * Real.sqrt Q - Real.sqrt Y - Real.sqrt H') :=
        mul_nonneg (by linarith) (by linarith)
      have hsqY : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY_nn
      have hsqH : Real.sqrt H' ^ 2 = H' := Real.sq_sqrt hH'_nn
      nlinarith only [hmul, hsqY, hsqH]
    have hu_sq : u ^ 2 ≤ 4 * Q * Y := by
      have hule : u ≤ 2 * Real.sqrt (Q * Y) := by linarith
      have hsq := (sq_le_sq₀ hu_pos.le (by positivity : 0 ≤ 2 * Real.sqrt (Q * Y))).2 hule
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ_nn hY_nn)] at hsq; linarith
    have h2Y : 2 * Y ≤ u - b - 2 * t := by linarith
    have hmom : u ^ 2 ≤ 2 * Q * (u - b - 2 * t) := by
      calc u ^ 2 ≤ 4 * Q * Y := hu_sq
        _ = 2 * Q * (2 * Y) := by ring
        _ ≤ 2 * Q * (u - b - 2 * t) := mul_le_mul_of_nonneg_left h2Y (by linarith)
    exact pairFree_largeX_contradiction x a b t Q u hxge ha1 hb1 le_rfl hcomp hQ_nn hQ_cap
      hu_pos hu_maj hmom
  have hZ'_lb : 9 + 6 * x ≤ Z' := by
    have ha1 : 1 ≤ a := by dsimp only [a]; linarith [div_nonneg hL0 hC.le]
    have hu_eq : u = X + Y := rfl
    have ht_eq : t = 1 + x := rfl
    linarith [hZ'_eq, hm12', ha1, hu_eq, ht_eq]
  have hZ'_pos : 0 < Z' := div_pos (uniZ_pos hU σ) hC
  rw [uni_pinProb_eq hU σ, vDot_vPIN_uni hU σ, hz02.2.2.1, hz02.2.2.2, hz12.2.2.1, hz12.2.2.2]
  have heq_rat : (2 * uniL hU σ 2 + 0 + 0 + 0 + 0) / vDot vZ (uniVec hU σ) = 2 * x / Z' := by
    dsimp only [x, Z', C]; field_simp [hC.ne']; ring
  rw [heq_rat, div_lt_iff₀ hZ'_pos]
  linarith

/-- Degree-8 Bernstein positivity certificate
(`balance-unilateral-pin-deficit-twenty-nine-twentieths.lean`). -/
private def enhancedPoly29 (v : ℝ) : ℝ :=
  (1819419469129) * v ^ 0 + (2095985964580) * v ^ 1 + (-321764305800) * v ^ 2 +
  (-1317366119000) * v ^ 3 + (-293090887500) * v ^ 4 + (329595100000) * v ^ 5 +
  (202509500000) * v ^ 6 + (41880000000) * v ^ 7 + (3025000000) * v ^ 8

private lemma enhancedPoly29_pos (v : ℝ) (hv : 0 ≤ v) : 0 < enhancedPoly29 v := by
  by_cases h0 : v ≤ 1
  · let g := v
    have hg : 0 ≤ g := by dsimp [g]; linarith
    have hg1 : 0 ≤ 1 - g := by dsimp [g]; linarith
    have ident : enhancedPoly29 v =
        1819419469129 * g ^ 0 * (1 - g) ^ 8 + 16651341717612 * g ^ 1 * (1 - g) ^ 7 +
        65293882581872 * g ^ 2 * (1 - g) ^ 6 + 142655243573604 * g ^ 3 * (1 - g) ^ 5 +
        189012485529830 * g ^ 4 * (1 - g) ^ 4 + 154795283275524 * g ^ 5 * (1 - g) ^ 3 +
        76392074089792 * g ^ 6 * (1 - g) ^ 2 + 20973161825292 * g ^ 7 * (1 - g) ^ 1 +
        2560193721409 * g ^ 8 * (1 - g) ^ 0 := by dsimp [enhancedPoly29, g]; ring
    rw [ident]
    by_cases h : 0 < g
    · positivity
    · have hz : g = 0 := by linarith
      norm_num [hz]
  · by_cases h1 : v ≤ 2
    · let g := v - 1
      have hg : 0 ≤ g := by dsimp [g]; linarith
      have hg1 : 0 ≤ 1 - g := by dsimp [g]; linarith
      have ident : enhancedPoly29 v =
          2560193721409 * g ^ 0 * (1 - g) ^ 8 + 19989937717252 * g ^ 1 * (1 - g) ^ 7 +
          69509505333512 * g ^ 2 * (1 - g) ^ 6 + 147130799668684 * g ^ 3 * (1 - g) ^ 5 +
          219515755058430 * g ^ 4 * (1 - g) ^ 4 + 243261690612204 * g ^ 5 * (1 - g) ^ 3 +
          190039595533032 * g ^ 6 * (1 - g) ^ 2 + 90378238871332 * g ^ 7 * (1 - g) ^ 1 +
          19138642223089 * g ^ 8 * (1 - g) ^ 0 := by dsimp [enhancedPoly29, g]; ring
      rw [ident]
      by_cases h : 0 < g
      · positivity
      · have hz : g = 0 := by linarith
        norm_num [hz]
    · let g := v - 2
      have hg : 0 ≤ g := by dsimp [g]; linarith
      have ident : enhancedPoly29 v =
          19138642223089 * g ^ 0 + 62730898913380 * g ^ 1 + 93273905680200 * g ^ 2 +
          70796830781000 * g ^ 3 + 30267830112500 * g ^ 4 + 7632829100000 * g ^ 5 +
          1127629500000 * g ^ 6 + 90280000000 * g ^ 7 + 3025000000 * g ^ 8 := by
        dsimp [enhancedPoly29, g]; ring
      rw [ident]; positivity

private lemma deficit29_cert (A B T x y z w v h q r s K u e : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (hz : 0 ≤ z) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hY : 3 + B - e ≤ y) (hW : 3 + A - e ≤ w)
    (hSum : 6 - A + 2 * B + 5 * T + y + z + w + v + 4 * h ≤ 2 * x)
    (hRow : x * y ≤ (1 + A) ^ 2) (hQ : 1 + A + x + y ≤ q)
    (hr : 0 ≤ r) (hr2 : r ^ 2 = q)
    (hs : 0 ≤ s) (hk : 0 ≤ K) (hk2 : 1 + K ≤ s ^ 2) (harm : r * s ≤ r + s)
    (hu : 0 ≤ u) (hu2 : u ^ 2 = 35 / 4 + 67 * B / 18)
    (hReverse : (w + K) ^ 2 ≤ 4 * (B ^ 2 + 3 * B + 3) * K) : 29 / 20 < e := by
  by_contra! he
  have hX : 91 / 20 + 3 * B / 2 ≤ x := by linarith
  have hy : 31 / 20 + B ≤ y := by linarith
  have hprod : (91 / 20 + 3 * B / 2) * (31 / 20 + B) ≤ x * y :=
    mul_le_mul hX hy (by linarith) (by linarith)
  have hsq : (53 / 20 + 11 * B / 9) ^ 2 ≤ (91 / 20 + 3 * B / 2) * (31 / 20 + B) := by
    nlinarith only [hB, sq_nonneg B]
  have hb : 53 / 20 + 11 * B / 9 ≤ 1 + A :=
    (sq_le_sq₀ (by linarith : 0 ≤ 53 / 20 + 11 * B / 9) (by linarith : 0 ≤ 1 + A)).mp
      (hsq.trans (hprod.trans hRow))
  have hut : u ^ 2 ≤ r ^ 2 := by linarith
  have hur : u ≤ r := (sq_le_sq₀ hu hr).mp hut
  have hu3 : 29 / 10 ≤ u := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 29 / 10) hu).mp (by
    linarith [hu2, hB])
  have hK : K * (u - 1) ^ 2 ≤ 2 * u - 1 := by
    have hs1 : 1 ≤ s := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hs).mp (by linarith)
    have hbu : (u - 1) * s ≤ u := by
      have hm : 0 ≤ (r - u) * (s - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [hm, harm]
    have hsq' : ((u - 1) * s) ^ 2 ≤ u ^ 2 :=
      (sq_le_sq₀ (mul_nonneg (by linarith : 0 ≤ u - 1) hs) (by linarith)).mpr hbu
    have ht : (1 + K) * (u - 1) ^ 2 ≤ s ^ 2 * (u - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
    nlinarith only [hsq', ht]
  let g := (u - 1) ^ 2
  let B1 := B ^ 2 + 3 * B + 3
  have hg : 0 ≤ g := sq_nonneg _
  have hb1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hw0 : 0 ≤ w := by linarith
  have hHa : 2 * u - 1 ≤ B1 * g := by
    have hU' : 2 * u - 1 ≤ 3 * g := by
      dsimp [g]; nlinarith only [hu3, sq_nonneg (u - 29 / 10)]
    have hB3 : 3 ≤ B1 := by dsimp [B1]; nlinarith only [hB, sq_nonneg B]
    exact hU'.trans (mul_le_mul_of_nonneg_right hB3 hg)
  have hSq : (w * g + K * g) ^ 2 ≤ 4 * (B1 * g) * (K * g) := by
    calc (w * g + K * g) ^ 2 = (w + K) ^ 2 * g ^ 2 := by ring
      _ ≤ (4 * B1 * K) * g ^ 2 := mul_le_mul_of_nonneg_right hReverse (sq_nonneg g)
      _ = 4 * (B1 * g) * (K * g) := by ring
  have hRev : (w * g + (2 * u - 1)) ^ 2 ≤ 4 * (B1 * g) * (2 * u - 1) := by
    have hWA : w * g ≤ B1 * g := by
      by_contra! hgt
      have hm : 0 < (w * g - B1 * g) * (w * g + B1 * g + 2 * (K * g)) :=
        mul_pos (by linarith) (by linarith [mul_nonneg hw0 hg, mul_nonneg hb1 hg, mul_nonneg hk hg])
      nlinarith only [hm, hSq, sq_nonneg (B1 * g - K * g)]
    have hm : 0 ≤ (2 * u - 1 - K * g) * (4 * (B1 * g) - 2 * (w * g) - (2 * u - 1) - K * g) :=
      mul_nonneg (by linarith [hK]) (by linarith [hWA, hHa, hK])
    nlinarith only [hm, hSq]
  have hwl : (16 / 5 + 11 * B / 9) * g ≤ w * g := mul_le_mul_of_nonneg_right (by linarith) hg
  have hnon : 0 ≤ 2 * u - 1 := by linarith
  have hFin := ((sq_le_sq₀ (by positivity : 0 ≤ (16 / 5 + 11 * B / 9) * g + (2 * u - 1))
    (by positivity : 0 ≤ w * g + (2 * u - 1))).mpr (by linarith)).trans hRev
  have hp : 0 < ((16 / 5 + 11 * B / 9) * (u - 1) ^ 2 + (2 * u - 1)) ^ 2 -
      4 * (B ^ 2 + 3 * B + 3) * (2 * u - 1) * (u - 1) ^ 2 := by
    have hB_eq : B = 18 * (u ^ 2 - 35 / 4) / 67 := by linarith
    have ident : (28056250000 : ℝ) * (((16 / 5 + 11 * B / 9) * (u - 1) ^ 2 + (2 * u - 1)) ^ 2 -
        4 * (B ^ 2 + 3 * B + 3) * (2 * u - 1) * (u - 1) ^ 2) = enhancedPoly29 (u - 29 / 10) := by
      rw [hB_eq]; unfold enhancedPoly29; ring
    have hpos := enhancedPoly29_pos (u - 29 / 10) (by linarith)
    linarith
  dsimp [g, B1] at hFin
  linarith

/-- **Unconditional Quantitative Unilateral Pin Deficit (`< 1/3 - 29β/120`)**
(`balance-unilateral-pin-third.md`): for every unilateral cap-2 triple with canonical `≥ 2/3`
ordering `σ`, `pinProb T (σ 2).1 < 1 / 3 - 29 * prob (IsBaseline T) / 120`. -/
theorem unilateral_pin_deficit_29_120 {T : Finset α} (hU : IsUnilateralTriple T)
    (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) :
    pinProb T (σ 2).1 < 1 / 3 - 29 * prob (IsBaseline T) / 120 := by
  obtain ⟨hm01, hm02, hm12⟩ := uni_canonical_maj_ineqs hU σ hmaj
  obtain ⟨_, hD_le, _, _⟩ := uni_linear_cuts hU σ
  obtain ⟨_, _, hDK_soc, _, _⟩ := uni_soc_cuts hU σ
  obtain ⟨hD_harm, _, hQenv, _, hQijk, _⟩ := uni_harm_cuts hU σ
  have hC : 0 < uniC hU := uniC_pos hU
  have hnn := uniVec_nonneg hU σ
  let C := uniC hU
  let A := uniL hU σ 0 / C
  let B := uniL hU σ 1 / C
  let L2 := uniL hU σ 2 / C
  let x := uniD_m hU σ 0 1 / C
  let y := uniD_m hU σ 0 2 / C
  let z := uniD_m hU σ 1 0 / C
  let w := uniD_m hU σ 1 2 / C
  let v := uniD_m hU σ 2 0 / C
  let h := uniD_m hU σ 2 1 / C
  let q := (C + uniL hU σ 0 + uniA hU σ 0) / C
  let K := uniK hU σ 1 2 / C
  let Q12 := (C + uniP hU σ 1 2 + uniK hU σ 1 2) / C
  let Z' := vDot vZ (uniVec hU σ) / C
  let P' := vDot vPIN (uniVec hU σ) / C
  let e := (Z' - 3 * P') / 3
  have hZ'_eq : Z' = 6 + 2 * A + 2 * B + 2 * L2 + x + y + z + w + v + h := by
    dsimp only [Z', A, B, L2, x, y, z, w, v, h, C]
    rw [vDot_vZ_uni hU σ]; field_simp [hC.ne']; ring
  have hP'_eq : P' = 2 * L2 + y + w + v + h := by
    dsimp only [P', L2, y, w, v, h, C]
    rw [vDot_vPIN_uni hU σ]; field_simp [hC.ne']
  have hm01' : 2 * Z' ≤ 3 * (3 + 2 * A + L2 + x + y + v) := by
    have hd := div_le_div_of_nonneg_right hm01 hC.le
    dsimp only [Z', A, L2, x, y, v, C] at hd ⊢; field_simp [hC.ne'] at hd ⊢; linarith
  have hm02' : 2 * Z' ≤ 3 * (3 + 2 * A + B + x + y + z) := by
    have hd := div_le_div_of_nonneg_right hm02 hC.le
    dsimp only [Z', A, B, x, y, z, C] at hd ⊢; field_simp [hC.ne'] at hd ⊢; linarith
  have hm12' : 2 * Z' ≤ 3 * (3 + A + 2 * B + x + z + w) := by
    have hd := div_le_div_of_nonneg_right hm12 hC.le
    dsimp only [Z', A, B, x, z, w, C] at hd ⊢; field_simp [hC.ne'] at hd ⊢; linarith
  have hA_nn : 0 ≤ A := div_nonneg (hnn 1 (by omega)) hC.le
  have hB_nn : 0 ≤ B := div_nonneg (hnn 2 (by omega)) hC.le
  have hT_nn : 0 ≤ L2 := div_nonneg (hnn 3 (by omega)) hC.le
  have hz_nn : 0 ≤ z := div_nonneg (hnn 6 (by omega)) hC.le
  have hv_nn : 0 ≤ v := div_nonneg (hnn 8 (by omega)) hC.le
  have hh_nn : 0 ≤ h := div_nonneg (hnn 9 (by omega)) hC.le
  have hK_nn : 0 ≤ K := div_nonneg (hnn 15 (by omega)) hC.le
  have hP12_nn : 0 ≤ uniP hU σ 1 2 := hnn 12 (by omega)
  have hL0_nn : 0 ≤ uniL hU σ 0 := hnn 1 (by omega)
  have hA0_nn : 0 ≤ uniA hU σ 0 := hnn 16 (by omega)
  have hq_nn : 0 ≤ q := div_nonneg (by dsimp only [C]; linarith) hC.le
  have hQ12_ge : 1 + K ≤ Q12 := by
    dsimp only [K, Q12, C]; field_simp [hC.ne']; linarith
  have hRow : x * y ≤ (1 + A) ^ 2 := by
    have hd := div_le_div_of_nonneg_right (hD_harm 0 1 2 (by decide) (by decide) (by decide))
      (sq_pos_of_pos hC).le
    dsimp only [x, y, A, C]; field_simp [hC.ne'] at hd ⊢; linarith
  have hQ_lb : 1 + A + x + y ≤ q := by
    have hDA := hD_le 0 1 2 (by decide) (by decide) (by decide)
    have hg1 : 0 ≤ uniGam hU σ 0 1 := hnn 19 (by omega)
    have hg2 : 0 ≤ uniGam hU σ 0 2 := hnn 20 (by omega)
    dsimp only [A, x, y, q, C]; field_simp [hC.ne']; linarith
  have harm_rs : Real.sqrt q * Real.sqrt Q12 ≤ Real.sqrt q + Real.sqrt Q12 := by
    have hhr := hQijk 0 1 2 (by decide) (by decide) (by decide)
    have hdiv := div_le_div_of_nonneg_right hhr hC.le
    have h1 : (Real.sqrt (C + uniL hU σ 0 + uniA hU σ 0) - Real.sqrt C) / Real.sqrt C =
        Real.sqrt q - 1 := by
      rw [sub_div, div_self (Real.sqrt_pos.2 hC).ne', ← Real.sqrt_div' _ hC.le]
    have h2 : (Real.sqrt (C + uniP hU σ 1 2 + uniK hU σ 1 2) - Real.sqrt C) / Real.sqrt C =
        Real.sqrt Q12 - 1 := by
      rw [sub_div, div_self (Real.sqrt_pos.2 hC).ne', ← Real.sqrt_div' _ hC.le]
    have hprod_eq : (Real.sqrt q - 1) * (Real.sqrt Q12 - 1) =
        ((Real.sqrt (C + uniL hU σ 0 + uniA hU σ 0) - Real.sqrt C) *
          (Real.sqrt (C + uniP hU σ 1 2 + uniK hU σ 1 2) - Real.sqrt C)) / C := by
      rw [← h1, ← h2, div_mul_div_comm, Real.mul_self_sqrt hC.le]
    have hle1 : (Real.sqrt q - 1) * (Real.sqrt Q12 - 1) ≤ 1 := by
      rw [hprod_eq]; simpa [div_self hC.ne'] using hdiv
    linarith
  have hRev : (w + K) ^ 2 ≤ 4 * (B ^ 2 + 3 * B + 3) * K := by
    have hsoc := hDK_soc 1 2
    have hA1_cap : uniA hU σ 1 / C ≤ B ^ 2 + 3 * B + 3 := by
      have hq1 := hQenv 1
      have hdiv := div_le_div_of_nonneg_right hq1 (sq_pos_of_pos hC).le
      dsimp only [B, C]; field_simp [hC.ne'] at hdiv ⊢; linarith
    have hsoc' : (w + K) ^ 2 ≤ 4 * (uniA hU σ 1 / C) * K := by
      have hdiv := div_le_div_of_nonneg_right hsoc (sq_pos_of_pos hC).le
      dsimp only [w, K, C]; field_simp [hC.ne'] at hdiv ⊢; linarith
    nlinarith
  have he_gt : 29 / 20 < e :=
    deficit29_cert A B L2 x y z w v h q (Real.sqrt q) (Real.sqrt Q12) K
      (Real.sqrt (35 / 4 + 67 * B / 18)) e
      hA_nn hB_nn hT_nn hz_nn hv_nn hh_nn
      (by dsimp only [e]; linarith) (by dsimp only [e]; linarith)
      (by linarith) hRow hQ_lb (Real.sqrt_nonneg _) (Real.sq_sqrt hq_nn)
      (Real.sqrt_nonneg _) hK_nn (by rw [Real.sq_sqrt (by linarith)]; exact hQ12_ge)
      harm_rs (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)) hRev
  have hZ_pos : 0 < vDot vZ (uniVec hU σ) := uniZ_pos hU σ
  have hZ'_pos : 0 < Z' := div_pos hZ_pos hC
  rw [uni_pinProb_eq hU σ, uni_baseline_prob_eq hU σ]
  have hp_eq : vDot vPIN (uniVec hU σ) / vDot vZ (uniVec hU σ) = P' / Z' := by
    dsimp only [P', Z', C]; field_simp [hC.ne']
  have hb_eq : 6 * uniC hU / vDot vZ (uniVec hU σ) = 6 / Z' := by
    dsimp only [Z', C]; field_simp [hC.ne']
  rw [hp_eq, hb_eq]
  have h3P : 3 * P' < Z' - 87 / 20 := by dsimp only [e] at he_gt; linarith
  have hdiv := (div_lt_div_iff_of_pos_right hZ'_pos).2 h3P
  rw [mul_div_assoc, sub_div, div_self hZ'_pos.ne'] at hdiv
  have h87 : (87 : ℝ) / 20 / Z' = 3 * (29 * (6 / Z') / 120) := by ring
  linarith

/-- **Medium-Baseline Unilateral Pin Bound (`M ≤ 21 → pin ≤ 9 / 44`)**
(`balance-unilateral-pin-medium.md`): for any unilateral cap-2 triple with canonical `≥ 2/3`
ordering `σ` and baseline mass `2 / 7 ≤ prob (IsBaseline T)` (equivalently `Z ≤ 21 * C`),
`pinProb T (σ 2).1 ≤ 9 / 44`. Verified via the kernel-checked `UnilateralPinCert` certificate. -/
theorem unilateral_pin_medium_M21 {T : Finset α} (hU : IsUnilateralTriple T)
    (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1))
    (hbeta : (2 : ℝ) / 7 ≤ prob (IsBaseline T)) :
    pinProb T (σ 2).1 ≤ 9 / 44 := by
  obtain ⟨hm01, hm02, hm12⟩ := uni_canonical_maj_ineqs hU σ hmaj
  obtain ⟨hP_le, hD_le, hLam_le, hK_le⟩ := uni_linear_cuts hU σ
  obtain ⟨hPK, hLA, hDK, hLG, hWW⟩ := uni_soc_cuts hU σ
  have hZ_pos : 0 < vDot vZ (uniVec hU σ) := uniZ_pos hU σ
  have hZ_le_21 : vDot vZ (uniVec hU σ) ≤ 21 * uniC hU := by
    rw [uni_baseline_prob_eq hU σ] at hbeta
    have h1 := (le_div_iff₀ hZ_pos).1 hbeta
    linarith
  have hmaj_cert : ∀ p < 3, vDot (baseRows4[p]?.getD vZero) (uniVec hU σ) ≤ 0 := by
    dsimp only at hm01 hm02 hm12
    intro p hp
    match p, hp with
    | 0, _ =>
      rw [show baseRows4[0]?.getD vZero =
          vSub (vScale 2 vZ) (vScale 3 (vSum [vW 0 1, vW 0 2, vW 2 0])) from rfl]
      rw [vDot_vSub, vDot_vScale, vDot_vScale, vDot_vSum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [vDot_vW01, vDot_vW02, vDot_vW20]; norm_num; linarith
    | 1, _ =>
      rw [show baseRows4[1]?.getD vZero =
          vSub (vScale 2 vZ) (vScale 3 (vSum [vW 0 1, vW 0 2, vW 1 0])) from rfl]
      rw [vDot_vSub, vDot_vScale, vDot_vScale, vDot_vSum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [vDot_vW01, vDot_vW02, vDot_vW10]; norm_num; linarith
    | 2, _ =>
      rw [show baseRows4[2]?.getD vZero =
          vSub (vScale 2 vZ) (vScale 3 (vSum [vW 0 1, vW 1 0, vW 1 2])) from rfl]
      rw [vDot_vSub, vDot_vScale, vDot_vScale, vDot_vSum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [vDot_vW01, vDot_vW10, vDot_vW12]; norm_num; linarith
    | _ + 3, hp => omega
  have hlit_cert : ∀ i < validLiterals.length,
      vDot (validLiterals[i]?.getD vZero) (uniVec hU σ) ≤ 0 := by
    intro i hi
    have hlen : validLiterals.length = 16 := rfl
    rw [hlen] at hi
    match i, hi with
    | 0, _ =>
      rw [show validLiterals[0]?.getD vZero = vSub (vAdd (vF 0 1) (vF 0 2)) (vL 0) from rfl]
      rw [vDot_vSub, vDot_vAdd, vDot_vF01, vDot_vF02, vDot_vL0]
      linarith [hP_le 0 1 2 (by decide) (by decide) (by decide)]
    | 1, _ =>
      rw [show validLiterals[1]?.getD vZero =
          vSub (vSum [vD 0 1, vD 0 2, vG 0 1, vG 0 2]) (vA 0) from rfl]
      rw [vDot_vSub, vDot_vSum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [vDot_vD01, vDot_vD02, vDot_vG01, vDot_vG02, vDot_vA0]
      linarith [hD_le 0 1 2 (by decide) (by decide) (by decide)]
    | 2, _ =>
      rw [show validLiterals[2]?.getD vZero = vSub (vAdd (vF 1 0) (vF 1 2)) (vL 1) from rfl]
      rw [vDot_vSub, vDot_vAdd, vDot_vF10, vDot_vF12, vDot_vL1]
      linarith [hP_le 1 0 2 (by decide) (by decide) (by decide)]
    | 3, _ =>
      rw [show validLiterals[3]?.getD vZero =
          vSub (vSum [vD 1 0, vD 1 2, vG 1 0, vG 1 2]) (vA 1) from rfl]
      rw [vDot_vSub, vDot_vSum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [vDot_vD10, vDot_vD12, vDot_vG10, vDot_vG12, vDot_vA1]
      linarith [hD_le 1 0 2 (by decide) (by decide) (by decide)]
    | 4, _ =>
      rw [show validLiterals[4]?.getD vZero = vSub (vAdd (vF 2 0) (vF 2 1)) (vL 2) from rfl]
      rw [vDot_vSub, vDot_vAdd, vDot_vF20, vDot_vF21, vDot_vL2]
      linarith [hP_le 2 0 1 (by decide) (by decide) (by decide)]
    | 5, _ =>
      rw [show validLiterals[5]?.getD vZero =
          vSub (vSum [vD 2 0, vD 2 1, vG 2 0, vG 2 1]) (vA 2) from rfl]
      rw [vDot_vSub, vDot_vSum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [vDot_vD20, vDot_vD21, vDot_vG20, vDot_vG21, vDot_vA2]
      linarith [hD_le 2 0 1 (by decide) (by decide) (by decide)]
    | 6, _ =>
      rw [show validLiterals[6]?.getD vZero = vSub (vAdd (vLam 0 1) (vLam 1 0)) (vK 0 1) from rfl]
      rw [vDot_vSub, vDot_vAdd, vDot_vLam01, vDot_vLam10, vDot_vK01]
      linarith [hLam_le 0 1 (by decide)]
    | 7, _ =>
      rw [show validLiterals[7]?.getD vZero = vSub (vAdd (vLam 0 2) (vLam 2 0)) (vK 0 2) from rfl]
      rw [vDot_vSub, vDot_vAdd, vDot_vLam02, vDot_vLam20, vDot_vK02]
      linarith [hLam_le 0 2 (by decide)]
    | 8, _ =>
      rw [show validLiterals[8]?.getD vZero = vSub (vAdd (vLam 1 2) (vLam 2 1)) (vK 1 2) from rfl]
      rw [vDot_vSub, vDot_vAdd, vDot_vLam12, vDot_vLam21, vDot_vK12]
      linarith [hLam_le 1 2 (by decide)]
    | 9, _ =>
      rw [show validLiterals[9]?.getD vZero = vSub (vK 0 1) (vD 0 1) from rfl]
      rw [vDot_vSub, vDot_vK01, vDot_vD01]; linarith [hK_le 0 1]
    | 10, _ =>
      rw [show validLiterals[10]?.getD vZero = vSub (vK 0 2) (vD 0 2) from rfl]
      rw [vDot_vSub, vDot_vK02, vDot_vD02]; linarith [hK_le 0 2]
    | 11, _ =>
      rw [show validLiterals[11]?.getD vZero = vSub (vK 1 0) (vD 1 0) from rfl]
      rw [vDot_vSub, vDot_vK10, vDot_vD10]; linarith [hK_le 1 0]
    | 12, _ =>
      rw [show validLiterals[12]?.getD vZero = vSub (vK 1 2) (vD 1 2) from rfl]
      rw [vDot_vSub, vDot_vK12, vDot_vD12]; linarith [hK_le 1 2]
    | 13, _ =>
      rw [show validLiterals[13]?.getD vZero = vSub (vK 2 0) (vD 2 0) from rfl]
      rw [vDot_vSub, vDot_vK20, vDot_vD20]; linarith [hK_le 2 0]
    | 14, _ =>
      rw [show validLiterals[14]?.getD vZero = vSub (vK 2 1) (vD 2 1) from rfl]
      rw [vDot_vSub, vDot_vK21, vDot_vD21]; linarith [hK_le 2 1]
    | 15, _ =>
      rw [show validLiterals[15]?.getD vZero = vSub vZ (vScale 21 vC) from rfl]
      rw [vDot_vSub, vDot_vScale, vDot_vC_uni]; norm_num; linarith
    | _ + 16, hi => omega
  have hsoc_cert : ∀ i < socList.length,
      let (a, b, c) := socList[i]?.getD (vZero, vZero, vZero)
      0 ≤ vDot b (uniVec hU σ) ∧ 0 ≤ vDot c (uniVec hU σ) ∧
        vDot a (uniVec hU σ) ^ 2 ≤ 4 * vDot b (uniVec hU σ) * vDot c (uniVec hU σ) := by
    have hnn := uniVec_nonneg hU σ
    have hC_nn : 0 ≤ uniC hU := (uniC_pos hU).le
    have hQ_nn : ∀ i : Fin 3, 0 ≤ uniC hU + uniL hU σ i + uniA hU σ i := fun i => by
      match i with
      | 0 =>
        have h1 : 0 ≤ uniL hU σ 0 := hnn 1 (by omega)
        have h2 : 0 ≤ uniA hU σ 0 := hnn 16 (by omega); linarith
      | 1 =>
        have h1 : 0 ≤ uniL hU σ 1 := hnn 2 (by omega)
        have h2 : 0 ≤ uniA hU σ 1 := hnn 17 (by omega); linarith
      | 2 =>
        have h1 : 0 ≤ uniL hU σ 2 := hnn 3 (by omega)
        have h2 : 0 ≤ uniA hU σ 2 := hnn 18 (by omega); linarith
    intro i hi
    have hlen : socList.length = 24 := rfl
    rw [hlen] at hi
    match i, hi with
    | 0, _ =>
      rw [show socList[0]?.getD (vZero, vZero, vZero) = (vF 0 1, vC, vK 0 1) from rfl]
      dsimp only; rw [vDot_vF01, vDot_vC_uni, vDot_vK01]
      exact ⟨hC_nn, hnn 13 (by omega), hPK 0 1⟩
    | 1, _ =>
      rw [show socList[1]?.getD (vZero, vZero, vZero) = (vF 0 2, vC, vK 0 2) from rfl]
      dsimp only; rw [vDot_vF02, vDot_vC_uni, vDot_vK02]
      exact ⟨hC_nn, hnn 14 (by omega), hPK 0 2⟩
    | 2, _ =>
      rw [show socList[2]?.getD (vZero, vZero, vZero) = (vF 1 2, vC, vK 1 2) from rfl]
      dsimp only; rw [vDot_vF12, vDot_vC_uni, vDot_vK12]
      exact ⟨hC_nn, hnn 15 (by omega), hPK 1 2⟩
    | 3, _ =>
      rw [show socList[3]?.getD (vZero, vZero, vZero) = (vL 0, vC, vA 0) from rfl]
      dsimp only; rw [vDot_vL0, vDot_vC_uni, vDot_vA0]
      exact ⟨hC_nn, hnn 16 (by omega), hLA 0⟩
    | 4, _ =>
      rw [show socList[4]?.getD (vZero, vZero, vZero) = (vL 1, vC, vA 1) from rfl]
      dsimp only; rw [vDot_vL1, vDot_vC_uni, vDot_vA1]
      exact ⟨hC_nn, hnn 17 (by omega), hLA 1⟩
    | 5, _ =>
      rw [show socList[5]?.getD (vZero, vZero, vZero) = (vL 2, vC, vA 2) from rfl]
      dsimp only; rw [vDot_vL2, vDot_vC_uni, vDot_vA2]
      exact ⟨hC_nn, hnn 18 (by omega), hLA 2⟩
    | 6, _ =>
      rw [show socList[6]?.getD (vZero, vZero, vZero) =
          (vAdd (vD 0 1) (vK 0 1), vA 0, vK 0 1) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vD01, vDot_vK01, vDot_vA0]
      exact ⟨hnn 16 (by omega), hnn 13 (by omega), hDK 0 1⟩
    | 7, _ =>
      rw [show socList[7]?.getD (vZero, vZero, vZero) =
          (vSub (vD 0 1) (vK 0 1), vLam 0 1, vG 0 1) from rfl]
      dsimp only; rw [vDot_vSub, vDot_vD01, vDot_vK01, vDot_vLam01, vDot_vG01]
      exact ⟨hnn 25 (by omega), hnn 19 (by omega), hLG 0 1⟩
    | 8, _ =>
      rw [show socList[8]?.getD (vZero, vZero, vZero) =
          (vAdd (vW 0 1) (vW 1 0), vQ 0, vQ 1) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vW01, vDot_vW10, vDot_vQ0, vDot_vQ1]
      exact ⟨hQ_nn 0, hQ_nn 1, hWW 0 1⟩
    | 9, _ =>
      rw [show socList[9]?.getD (vZero, vZero, vZero) =
          (vAdd (vD 0 2) (vK 0 2), vA 0, vK 0 2) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vD02, vDot_vK02, vDot_vA0]
      exact ⟨hnn 16 (by omega), hnn 14 (by omega), hDK 0 2⟩
    | 10, _ =>
      rw [show socList[10]?.getD (vZero, vZero, vZero) =
          (vSub (vD 0 2) (vK 0 2), vLam 0 2, vG 0 2) from rfl]
      dsimp only; rw [vDot_vSub, vDot_vD02, vDot_vK02, vDot_vLam02, vDot_vG02]
      exact ⟨hnn 26 (by omega), hnn 20 (by omega), hLG 0 2⟩
    | 11, _ =>
      rw [show socList[11]?.getD (vZero, vZero, vZero) =
          (vAdd (vW 0 2) (vW 2 0), vQ 0, vQ 2) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vW02, vDot_vW20, vDot_vQ0, vDot_vQ2]
      exact ⟨hQ_nn 0, hQ_nn 2, hWW 0 2⟩
    | 12, _ =>
      rw [show socList[12]?.getD (vZero, vZero, vZero) =
          (vAdd (vD 1 0) (vK 1 0), vA 1, vK 1 0) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vD10, vDot_vK10, vDot_vA1]
      exact ⟨hnn 17 (by omega), by rw [uniK_comm]; exact hnn 13 (by omega), hDK 1 0⟩
    | 13, _ =>
      rw [show socList[13]?.getD (vZero, vZero, vZero) =
          (vSub (vD 1 0) (vK 1 0), vLam 1 0, vG 1 0) from rfl]
      dsimp only; rw [vDot_vSub, vDot_vD10, vDot_vK10, vDot_vLam10, vDot_vG10]
      exact ⟨hnn 27 (by omega), hnn 21 (by omega), hLG 1 0⟩
    | 14, _ =>
      rw [show socList[14]?.getD (vZero, vZero, vZero) =
          (vAdd (vW 1 0) (vW 0 1), vQ 1, vQ 0) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vW10, vDot_vW01, vDot_vQ1, vDot_vQ0]
      exact ⟨hQ_nn 1, hQ_nn 0, hWW 1 0⟩
    | 15, _ =>
      rw [show socList[15]?.getD (vZero, vZero, vZero) =
          (vAdd (vD 1 2) (vK 1 2), vA 1, vK 1 2) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vD12, vDot_vK12, vDot_vA1]
      exact ⟨hnn 17 (by omega), hnn 15 (by omega), hDK 1 2⟩
    | 16, _ =>
      rw [show socList[16]?.getD (vZero, vZero, vZero) =
          (vSub (vD 1 2) (vK 1 2), vLam 1 2, vG 1 2) from rfl]
      dsimp only; rw [vDot_vSub, vDot_vD12, vDot_vK12, vDot_vLam12, vDot_vG12]
      exact ⟨hnn 28 (by omega), hnn 22 (by omega), hLG 1 2⟩
    | 17, _ =>
      rw [show socList[17]?.getD (vZero, vZero, vZero) =
          (vAdd (vW 1 2) (vW 2 1), vQ 1, vQ 2) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vW12, vDot_vW21, vDot_vQ1, vDot_vQ2]
      exact ⟨hQ_nn 1, hQ_nn 2, hWW 1 2⟩
    | 18, _ =>
      rw [show socList[18]?.getD (vZero, vZero, vZero) =
          (vAdd (vD 2 0) (vK 2 0), vA 2, vK 2 0) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vD20, vDot_vK20, vDot_vA2]
      exact ⟨hnn 18 (by omega), by rw [uniK_comm]; exact hnn 14 (by omega), hDK 2 0⟩
    | 19, _ =>
      rw [show socList[19]?.getD (vZero, vZero, vZero) =
          (vSub (vD 2 0) (vK 2 0), vLam 2 0, vG 2 0) from rfl]
      dsimp only; rw [vDot_vSub, vDot_vD20, vDot_vK20, vDot_vLam20, vDot_vG20]
      exact ⟨hnn 29 (by omega), hnn 23 (by omega), hLG 2 0⟩
    | 20, _ =>
      rw [show socList[20]?.getD (vZero, vZero, vZero) =
          (vAdd (vW 2 0) (vW 0 2), vQ 2, vQ 0) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vW20, vDot_vW02, vDot_vQ2, vDot_vQ0]
      exact ⟨hQ_nn 2, hQ_nn 0, hWW 2 0⟩
    | 21, _ =>
      rw [show socList[21]?.getD (vZero, vZero, vZero) =
          (vAdd (vD 2 1) (vK 2 1), vA 2, vK 2 1) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vD21, vDot_vK21, vDot_vA2]
      exact ⟨hnn 18 (by omega), by rw [uniK_comm]; exact hnn 15 (by omega), hDK 2 1⟩
    | 22, _ =>
      rw [show socList[22]?.getD (vZero, vZero, vZero) =
          (vSub (vD 2 1) (vK 2 1), vLam 2 1, vG 2 1) from rfl]
      dsimp only; rw [vDot_vSub, vDot_vD21, vDot_vK21, vDot_vLam21, vDot_vG21]
      exact ⟨hnn 30 (by omega), hnn 24 (by omega), hLG 2 1⟩
    | 23, _ =>
      rw [show socList[23]?.getD (vZero, vZero, vZero) =
          (vAdd (vW 2 1) (vW 1 2), vQ 2, vQ 1) from rfl]
      dsimp only; rw [vDot_vAdd, vDot_vW21, vDot_vW12, vDot_vQ2, vDot_vQ1]
      exact ⟨hQ_nn 2, hQ_nn 1, hWW 2 1⟩
    | _ + 24, hi => omega
  have hcert := unilateralPinM21_cert_sound (uniVec hU σ)
    (uniVec_nonneg hU σ) hmaj_cert hlit_cert hsoc_cert (uni_psd_valid hU σ) (uni_harmValid hU σ)
  rw [uni_pinProb_eq hU σ, div_le_iff₀ hZ_pos]
  linarith

/-- Normalized `C = 1` moment helper bundle for high-`M` unilateral pin bounds (`M ≥ 2500` and
`M ≥ 2^24`). -/
private structure UniNorm where
  L : Fin 3 → ℝ
  D : Fin 3 → Fin 3 → ℝ
  P : Fin 3 → Fin 3 → ℝ
  K : Fin 3 → Fin 3 → ℝ
  A : Fin 3 → ℝ
  M : ℝ
  PIN : ℝ
  L_nn : ∀ i, 0 ≤ L i
  D_nn : ∀ i j, 0 ≤ D i j
  P_nn : ∀ i j, 0 ≤ P i j
  K_nn : ∀ i j, 0 ≤ K i j
  A_nn : ∀ i, 0 ≤ A i
  P_comm : ∀ i j, P i j = P j i
  K_comm : ∀ i j, K i j = K j i
  M_eq : M = (1 + L 0 + D 0 1) + (1 + L 0 + D 0 2) + (1 + L 1 + D 1 0) +
    (1 + L 1 + D 1 2) + (1 + L 2 + D 2 0) + (1 + L 2 + D 2 1)
  PIN_eq : PIN = 2 * L 2 + D 0 2 + D 1 2 + D 2 0 + D 2 1
  maj01 : 2 * M ≤ 3 * ((1 + L 0 + D 0 1) + (1 + L 0 + D 0 2) + (1 + L 2 + D 2 0))
  maj02 : 2 * M ≤ 3 * ((1 + L 0 + D 0 1) + (1 + L 0 + D 0 2) + (1 + L 1 + D 1 0))
  maj12 : 2 * M ≤ 3 * ((1 + L 0 + D 0 1) + (1 + L 1 + D 1 0) + (1 + L 1 + D 1 2))
  D_le_A : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → D i j + D i k ≤ A i
  DK_soc : ∀ i j : Fin 3, (D i j + K i j) ^ 2 ≤ 4 * A i * K i j
  LA_soc : ∀ i : Fin 3, L i ^ 2 ≤ 4 * A i
  Q_env : ∀ i : Fin 3, 1 + L i + A i ≤ (2 + L i) ^ 2
  D_comp : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → D i j * D i k ≤ (1 + L i) ^ 2
  harm_star : ∀ i j : Fin 3, i ≠ j →
    (Real.sqrt (1 + L i + A i) - Real.sqrt (1 + P i j + K i j)) *
    (Real.sqrt (1 + L j + A j) - Real.sqrt (1 + P i j + K i j)) ≤ 1 + P i j + K i j
  harm_disj : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (Real.sqrt (1 + L i + A i) - 1) * (Real.sqrt (1 + P j k + K j k) - 1) ≤ 1
  harm_pair : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (Real.sqrt (1 + P i j + K i j) - 1) * (Real.sqrt (1 + P i k + K i k) - 1) ≤ 1

private def UniNorm.F_def (N : UniNorm) : Fin 3 → ℝ
  | 0 => (1 + N.L 0 + N.D 0 1) + (1 + N.L 0 + N.D 0 2)
  | 1 => (1 + N.L 1 + N.D 1 0) + (1 + N.L 1 + N.D 1 2)
  | 2 => (1 + N.L 2 + N.D 2 0) + (1 + N.L 2 + N.D 2 1)

private noncomputable def mkUniNorm {T : Finset α} (hU : IsUnilateralTriple T)
    (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) : UniNorm := by
  have hC : 0 < uniC hU := uniC_pos hU
  have hnn := uniVec_nonneg hU σ
  obtain ⟨hm01, hm02, hm12⟩ := uni_canonical_maj_ineqs hU σ hmaj
  obtain ⟨_, hD_le, _, _⟩ := uni_linear_cuts hU σ
  obtain ⟨_, hLA, hDK, _, _⟩ := uni_soc_cuts hU σ
  obtain ⟨hD_harm, _, hQenv, hQij, hQijk, hQ2⟩ := uni_harm_cuts hU σ
  refine
    { L := fun i => uniL hU σ i / uniC hU
      D := fun i j => uniD_m hU σ i j / uniC hU
      P := fun i j => uniP hU σ i j / uniC hU
      K := fun i j => uniK hU σ i j / uniC hU
      A := fun i => uniA hU σ i / uniC hU
      M := vDot vZ (uniVec hU σ) / uniC hU
      PIN := vDot vPIN (uniVec hU σ) / uniC hU
      L_nn := fun i => div_nonneg (match i with
        | 0 => hnn 1 (by omega)
        | 1 => hnn 2 (by omega)
        | 2 => hnn 3 (by omega)) hC.le
      D_nn := fun i j => div_nonneg (polyExpect_nonneg fun _ hx => by
        nlinarith [uniHex_nonneg hU σ i j hx, uniHex_le_left hU σ i j hx]) hC.le
      P_nn := fun i j => div_nonneg (polyExpect_nonneg fun _ hx =>
        mul_nonneg (uniB_nonneg hU hx) (uniHex_nonneg hU σ i j hx)) hC.le
      K_nn := fun i j => div_nonneg
        (div_nonneg (polyExpect_nonneg fun _ _ => sq_nonneg _) (by norm_num)) hC.le
      A_nn := fun i => div_nonneg (match i with
        | 0 => hnn 16 (by omega)
        | 1 => hnn 17 (by omega)
        | 2 => hnn 18 (by omega)) hC.le
      P_comm := fun i j => by rw [uniP_comm]
      K_comm := fun i j => by rw [uniK_comm]
      M_eq := by rw [vDot_vZ_uni hU σ]; field_simp [hC.ne']
      PIN_eq := by rw [vDot_vPIN_uni hU σ]; field_simp [hC.ne']
      maj01 := by
        have hd := div_le_div_of_nonneg_right hm01 hC.le
        field_simp [hC.ne'] at hd ⊢; linarith
      maj02 := by
        have hd := div_le_div_of_nonneg_right hm02 hC.le
        field_simp [hC.ne'] at hd ⊢; linarith
      maj12 := by
        have hd := div_le_div_of_nonneg_right hm12 hC.le
        field_simp [hC.ne'] at hd ⊢; linarith
      D_le_A := fun i j k hij hik hjk => by
        have h1 := hD_le i j k hij hik hjk
        have hg1 : 0 ≤ uniGam hU σ i j := div_nonneg (polyExpect_nonneg fun x _ =>
          Set.indicator_nonneg (fun _ _ => sq_nonneg _) x) (by norm_num)
        have hg2 : 0 ≤ uniGam hU σ i k := div_nonneg (polyExpect_nonneg fun x _ =>
          Set.indicator_nonneg (fun _ _ => sq_nonneg _) x) (by norm_num)
        field_simp [hC.ne']; linarith
      DK_soc := fun i j => by
        have hd := div_le_div_of_nonneg_right (hDK i j) (sq_pos_of_pos hC).le
        field_simp [hC.ne'] at hd ⊢; linarith
      LA_soc := fun i => by
        have hd := div_le_div_of_nonneg_right (hLA i) (sq_pos_of_pos hC).le
        field_simp [hC.ne'] at hd ⊢; linarith
      Q_env := fun i => by
        have hd := div_le_div_of_nonneg_right (hQenv i) (sq_pos_of_pos hC).le
        field_simp [hC.ne'] at hd ⊢; linarith
      D_comp := fun i j k hij hik hjk => by
        have hd := div_le_div_of_nonneg_right (hD_harm i j k hij hik hjk) (sq_pos_of_pos hC).le
        field_simp [hC.ne'] at hd ⊢; linarith
      harm_star := fun i j hij => by
        have hd := div_le_div_of_nonneg_right (hQij i j hij) hC.le
        have h1 : 1 + uniL hU σ i / uniC hU + uniA hU σ i / uniC hU =
            (uniC hU + uniL hU σ i + uniA hU σ i) / uniC hU := by field_simp [hC.ne']
        have h2 : 1 + uniL hU σ j / uniC hU + uniA hU σ j / uniC hU =
            (uniC hU + uniL hU σ j + uniA hU σ j) / uniC hU := by field_simp [hC.ne']
        have h3 : 1 + uniP hU σ i j / uniC hU + uniK hU σ i j / uniC hU =
            (uniC hU + uniP hU σ i j + uniK hU σ i j) / uniC hU := by field_simp [hC.ne']
        rw [h1, h2, h3, Real.sqrt_div' _ hC.le, Real.sqrt_div' _ hC.le, Real.sqrt_div' _ hC.le,
            ← sub_div, ← sub_div, div_mul_div_comm, Real.mul_self_sqrt hC.le]
        exact hd
      harm_disj := fun i j k hij hik hjk => by
        have hd := div_le_div_of_nonneg_right (hQijk i j k hij hik hjk) hC.le
        have h1 : 1 + uniL hU σ i / uniC hU + uniA hU σ i / uniC hU =
            (uniC hU + uniL hU σ i + uniA hU σ i) / uniC hU := by field_simp [hC.ne']
        have h2 : 1 + uniP hU σ j k / uniC hU + uniK hU σ j k / uniC hU =
            (uniC hU + uniP hU σ j k + uniK hU σ j k) / uniC hU := by field_simp [hC.ne']
        rw [h1, h2, Real.sqrt_div' _ hC.le, Real.sqrt_div' _ hC.le]
        have hsC : 0 < Real.sqrt (uniC hU) := Real.sqrt_pos.2 hC
        have hsub : ∀ x : ℝ, Real.sqrt x / Real.sqrt (uniC hU) - 1 =
            (Real.sqrt x - Real.sqrt (uniC hU)) / Real.sqrt (uniC hU) := fun x => by
          rw [sub_div, div_self hsC.ne']
        rw [hsub, hsub, div_mul_div_comm, Real.mul_self_sqrt hC.le]
        simpa [div_self hC.ne'] using hd
      harm_pair := fun i j k hij hik hjk => by
        have hd := div_le_div_of_nonneg_right (hQ2 i j k hij hik hjk) hC.le
        have h1 : 1 + uniP hU σ i j / uniC hU + uniK hU σ i j / uniC hU =
            (uniC hU + uniP hU σ i j + uniK hU σ i j) / uniC hU := by field_simp [hC.ne']
        have h2 : 1 + uniP hU σ i k / uniC hU + uniK hU σ i k / uniC hU =
            (uniC hU + uniP hU σ i k + uniK hU σ i k) / uniC hU := by field_simp [hC.ne']
        rw [h1, h2, Real.sqrt_div' _ hC.le, Real.sqrt_div' _ hC.le]
        have hsC : 0 < Real.sqrt (uniC hU) := Real.sqrt_pos.2 hC
        have hsub : ∀ x : ℝ, Real.sqrt x / Real.sqrt (uniC hU) - 1 =
            (Real.sqrt x - Real.sqrt (uniC hU)) / Real.sqrt (uniC hU) := fun x => by
          rw [sub_div, div_self hsC.ne']
        rw [hsub, hsub, div_mul_div_comm, Real.mul_self_sqrt hC.le]
        simpa [div_self hC.ne'] using hd }

/-- Basic derived inequalities on a normalized `UniNorm` moment bundle. -/
private lemma uniNorm_basic (N : UniNorm) :
    (∀ i : Fin 3, 1 ≤ Real.sqrt (1 + N.L i + N.A i)) ∧
    (∀ i : Fin 3, 1 + N.L i ≤ 2 * Real.sqrt (1 + N.L i + N.A i) - 1) ∧
    (∀ i : Fin 3, N.A i ≤ (2 + N.L i) ^ 2) ∧
    (∀ i j : Fin 3, N.D i j ≤ 2 * Real.sqrt (N.A i * N.K i j)) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (1 + N.L i + N.D i j) + (1 + N.L i + N.D i k) ≤
        (1 + N.L i + N.A i) + 4 * Real.sqrt (1 + N.L i + N.A i)) ∧
    (∀ i : Fin 3, N.L i ^ 2 / 4 ≤ 1 + N.L i + N.A i) := by
  have hq1 : ∀ i, 1 ≤ Real.sqrt (1 + N.L i + N.A i) := fun i =>
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + N.L i + N.A i) := Real.sqrt_le_sqrt (by linarith [N.L_nn i, N.A_nn i])
  have hS : ∀ i, 1 + N.L i ≤ 2 * Real.sqrt (1 + N.L i + N.A i) - 1 := fun i => by
    have hLA := N.LA_soc i
    have hsq : (2 + N.L i) ^ 2 ≤ (2 * Real.sqrt (1 + N.L i + N.A i)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [N.L_nn i, N.A_nn i])]; nlinarith
    have hle := (sq_le_sq₀ (by linarith [N.L_nn i]) (by positivity)).1 hsq
    linarith
  have hA : ∀ i, N.A i ≤ (2 + N.L i) ^ 2 := fun i => by linarith [N.Q_env i, N.L_nn i]
  have hD : ∀ i j, N.D i j ≤ 2 * Real.sqrt (N.A i * N.K i j) := fun i j => by
    have hsq : N.D i j ^ 2 ≤ (2 * Real.sqrt (N.A i * N.K i j)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (N.A_nn i) (N.K_nn i j))]
      have hdk := N.DK_soc i j
      nlinarith [N.D_nn i j, N.K_nn i j]
    exact (sq_le_sq₀ (N.D_nn i j) (by positivity)).1 hsq
  have hrow : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (1 + N.L i + N.D i j) + (1 + N.L i + N.D i k) ≤
        (1 + N.L i + N.A i) + 4 * Real.sqrt (1 + N.L i + N.A i) := by
    intro i j k hij hik hjk
    have hS_le := hS i
    have hDA := N.D_le_A i j k hij hik hjk
    have hcomp := N.D_comp i j k hij hik hjk
    have hor : N.D i j ≤ 1 + N.L i ∨ N.D i k ≤ 1 + N.L i := by
      by_contra! hn
      have h1 := mul_pos (sub_pos.mpr hn.1) (show 0 < N.D i k by linarith [N.L_nn i])
      have h2 := mul_nonneg (show 0 ≤ 1 + N.L i by linarith [N.L_nn i])
        (sub_nonneg.mpr (le_of_lt hn.2))
      nlinarith
    rcases hor with h | h <;> linarith [N.D_nn i j, N.D_nn i k, hq1 i]
  have hL2 : ∀ i, N.L i ^ 2 / 4 ≤ 1 + N.L i + N.A i := fun i => by
    linarith [N.LA_soc i, N.L_nn i]
  exact ⟨hq1, hS, hA, hD, hrow, hL2⟩

/-- Helper converting `(a - 1) * (b - 1) ≤ 1` with `1 < c ≤ a` into `b ≤ c / (c - 1)`. -/
private lemma harm_disj_upper {a b c : ℝ} (hc : 1 < c) (hca : c ≤ a) (hb : 1 ≤ b)
    (hh : (a - 1) * (b - 1) ≤ 1) : b ≤ c / (c - 1) := by
  have h1 : (c - 1) * (b - 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hh
  have hc1 : 0 < c - 1 := by linarith
  have h2 : b - 1 ≤ 1 / (c - 1) := (le_div_iff₀ hc1).2 (by linarith)
  have h3 : 1 + 1 / (c - 1) = c / (c - 1) := by field_simp [hc1.ne']; ring
  linarith

/-- Helper converting `(a - r) * (b - r) ≤ r^2` into `1 / r ≤ 1 / a + 1 / b`. -/
private lemma harm_star_inv {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hh : (a - r) * (b - r) ≤ r ^ 2) : r⁻¹ ≤ a⁻¹ + b⁻¹ := by
  have h1 : a * b ≤ r * (a + b) := by nlinarith
  have h2 := div_le_div_of_nonneg_right h1 (mul_pos (mul_pos ha hb) hr).le
  have hl : a * b / (a * b * r) = r⁻¹ := by field_simp [ha.ne', hb.ne', hr.ne']
  have hr' : r * (a + b) / (a * b * r) = a⁻¹ + b⁻¹ := by field_simp [ha.ne', hb.ne', hr.ne']; ring
  linarith

/-- Helper: if `N.Q2_def i j ≥ R^2` (`R > 1`), bound complementary star `k` and off-pair `K`. -/
private lemma uniNorm_high_pair_bounds (N : UniNorm) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {R : ℝ} (hR : 1 < R)
    (hQij : R ≤ Real.sqrt (1 + N.P i j + N.K i j)) :
    1 + N.L k + N.A k ≤ (R / (R - 1)) ^ 2 ∧
    N.K i k ≤ (R / (R - 1)) ^ 2 - 1 ∧
    N.K j k ≤ (R / (R - 1)) ^ 2 - 1 := by
  have hq_ge1 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 1 ≤ Real.sqrt (1 + a + b) := fun a b ha hb =>
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + a + b) := Real.sqrt_le_sqrt (by linarith)
  have hQk : Real.sqrt (1 + N.L k + N.A k) ≤ R / (R - 1) :=
    harm_disj_upper hR hQij (hq_ge1 _ _ (N.L_nn k) (N.A_nn k))
      (by have := N.harm_disj k i j hik.symm hjk.symm hij; nlinarith)
  have hQik : Real.sqrt (1 + N.P i k + N.K i k) ≤ R / (R - 1) :=
    harm_disj_upper hR hQij (hq_ge1 _ _ (N.P_nn i k) (N.K_nn i k))
      (N.harm_pair i j k hij hik hjk)
  have hQjk : Real.sqrt (1 + N.P j k + N.K j k) ≤ R / (R - 1) := by
    have hcomm : 1 + N.P j i + N.K j i = 1 + N.P i j + N.K i j := by
      rw [N.P_comm j i, N.K_comm j i]
    exact harm_disj_upper hR (by rwa [hcomm]) (hq_ge1 _ _ (N.P_nn j k) (N.K_nn j k))
      (N.harm_pair j i k hij.symm hjk hik)
  have hRpos : 0 ≤ R / (R - 1) := div_nonneg (by linarith) (by linarith)
  have hsq1 : 1 + N.L k + N.A k ≤ (R / (R - 1)) ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hRpos).2 hQk
    rwa [Real.sq_sqrt (by linarith [N.L_nn k, N.A_nn k])] at h
  have hsq2 : 1 + N.P i k + N.K i k ≤ (R / (R - 1)) ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hRpos).2 hQik
    rwa [Real.sq_sqrt (by linarith [N.P_nn i k, N.K_nn i k])] at h
  have hsq3 : 1 + N.P j k + N.K j k ≤ (R / (R - 1)) ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hRpos).2 hQjk
    rwa [Real.sq_sqrt (by linarith [N.P_nn j k, N.K_nn j k])] at h
  exact ⟨hsq1, by linarith [N.P_nn i k], by linarith [N.P_nn j k]⟩

/-- **High-`M` Unilateral Pin Bound (`M ≥ 2500 → pin < 5 / 24`)**
(`balance-mixed-high-M-and-private-cohorts.md` §1): for any unilateral cap-2 triple with canonical
`≥ 2/3` ordering `σ` and `prob (IsBaseline T) ≤ 3 / 1250` (equivalently `M = 6 / β ≥ 2500`),
`pinProb T (σ 2).1 < 5 / 24`. -/
theorem unilateral_pin_high_M2500 {T : Finset α} (hU : IsUnilateralTriple T)
    (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1))
    (hbeta : prob (IsBaseline T) ≤ 3 / 1250) :
    pinProb T (σ 2).1 < 5 / 24 := by
  let N := mkUniNorm hU σ hmaj
  have hC : 0 < uniC hU := uniC_pos hU
  have hZ_pos : 0 < vDot vZ (uniVec hU σ) := uniZ_pos hU σ
  have hM : 2500 ≤ N.M := by
    rw [uni_baseline_prob_eq hU σ] at hbeta
    have h1 := (div_le_iff₀ hZ_pos).1 hbeta
    change 2500 ≤ vDot vZ (uniVec hU σ) / uniC hU
    rw [le_div_iff₀ hC]; linarith
  obtain ⟨hq1, hS, hA, hD, hrow, _⟩ := uniNorm_basic N
  let q (i : Fin 3) := Real.sqrt (1 + N.L i + N.A i)
  let q2 (i j : Fin 3) := Real.sqrt (1 + N.P i j + N.K i j)
  let F (i : Fin 3) := N.F_def i
  have hM_F : N.M = F 0 + F 1 + F 2 := by dsimp only [F, UniNorm.F_def]; linarith [N.M_eq]
  have hF1_le : F 1 ≤ N.M / 3 := by
    dsimp only [F, UniNorm.F_def]; linarith [N.maj01, N.M_eq, N.L_nn 2, N.D_nn 2 1]
  have hF2_le : F 2 ≤ N.M / 3 := by
    dsimp only [F, UniNorm.F_def]; linarith [N.maj02, N.M_eq, N.L_nn 1, N.D_nn 1 2]
  have hrow_F : ∀ i : Fin 3, F i ≤ q i ^ 2 + 4 * q i := fun i => by
    have hq_sq : q i ^ 2 = 1 + N.L i + N.A i :=
      Real.sq_sqrt (by linarith [N.L_nn i, N.A_nn i])
    fin_cases i
    · dsimp only [F, UniNorm.F_def]; rw [hq_sq]
      exact hrow 0 1 2 (by decide) (by decide) (by decide)
    · dsimp only [F, UniNorm.F_def]; rw [hq_sq]
      exact hrow 1 0 2 (by decide) (by decide) (by decide)
    · dsimp only [F, UniNorm.F_def]; rw [hq_sq]
      exact hrow 2 0 1 (by decide) (by decide) (by decide)
  have hD_lin : ∀ {i j : Fin 3} {kcap c : ℝ}, N.K i j ≤ kcap → 0 ≤ c → 4 * kcap ≤ c ^ 2 →
      N.D i j ≤ c * (2 + N.L i) := by
    intro i j kcap c hK hc hsq
    have h1 := hD i j
    have h2 : N.A i * N.K i j ≤ (2 + N.L i) ^ 2 * kcap :=
      mul_le_mul (hA i) hK (N.K_nn i j) (sq_nonneg _)
    have h3 : 2 * Real.sqrt (N.A i * N.K i j) ≤ c * (2 + N.L i) := by
      have hs : (2 * Real.sqrt (N.A i * N.K i j)) ^ 2 ≤ (c * (2 + N.L i)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (N.A_nn i) (N.K_nn i j))]
        have hpos : 0 ≤ (2 + N.L i) ^ 2 := sq_nonneg _
        nlinarith
      exact (sq_le_sq₀ (by positivity) (mul_nonneg hc (by linarith [N.L_nn i]))).1 hs
    exact h1.trans h3
  have hq02_lt : q2 0 2 < 10 := by
    by_contra hge; push Not at hge
    have hb := uniNorm_high_pair_bounds N (i := 0) (j := 2) (k := 1)
      (by decide) (by decide) (by decide) (by norm_num) hge
    have hQ1 : 1 + N.L 1 + N.A 1 ≤ 100 / 81 := by linarith [hb.1]
    have hF1 : F 1 ≤ 200 / 81 := by
      have h1 := N.D_le_A 1 0 2 (by decide) (by decide) (by decide)
      dsimp only [F, UniNorm.F_def]; linarith [N.L_nn 1, N.A_nn 1]
    have hK01 : N.K 0 1 ≤ 19 / 81 := by linarith [hb.2.1]
    have hD01 : N.D 0 1 ≤ (31 / 32) * (2 + N.L 0) :=
      hD_lin hK01 (by norm_num) (by norm_num)
    have hW01 : 1 + N.L 0 + N.D 0 1 ≤ (63 / 32) * (1 + N.L 0) + 31 / 32 := by linarith
    have hS0 : (1 + N.L 0) + (1 + N.L 0 + N.D 0 1) ≤ N.M := by
      linarith [N.M_eq, N.L_nn 1, N.L_nn 2, N.D_nn 0 2, N.D_nn 1 0, N.D_nn 1 2,
        N.D_nn 2 0, N.D_nn 2 1]
    have hW01_F1 : (1 + N.L 0 + N.D 0 1) + F 1 < 2 * N.M / 3 := by linarith
    dsimp only [F, UniNorm.F_def] at hW01_F1
    linarith [N.maj12]
  have hq12_lt : q2 1 2 < 10 := by
    by_contra hge; push Not at hge
    have hb := uniNorm_high_pair_bounds N (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide) (by norm_num) hge
    have hQ0 : 1 + N.L 0 + N.A 0 ≤ 100 / 81 := by linarith [hb.1]
    have hF0 : F 0 ≤ 200 / 81 := by
      have h1 := N.D_le_A 0 1 2 (by decide) (by decide) (by decide)
      dsimp only [F, UniNorm.F_def]; linarith [N.L_nn 0, N.A_nn 0]
    have hsum_maj : 4 * N.M / 3 ≤ N.M + F 0 := by
      dsimp only [F, UniNorm.F_def]; linarith [N.maj01, N.maj02, N.M_eq]
    linarith
  have hPIN_lt : N.PIN < 5 * N.M / 24 := by
    by_cases hq01 : 22 ≤ q2 0 1
    · have hb := uniNorm_high_pair_bounds N (i := 0) (j := 1) (k := 2)
        (by decide) (by decide) (by decide) (by norm_num) hq01
      have hQ2 : 1 + N.L 2 + N.A 2 ≤ 484 / 441 := by linarith [hb.1]
      have hF2 : F 2 ≤ 11 / 5 := by
        have h1 := N.D_le_A 2 0 1 (by decide) (by decide) (by decide)
        dsimp only [F, UniNorm.F_def]; linarith [N.L_nn 2, N.A_nn 2]
      have hK02 : N.K 0 2 ≤ 43 / 441 := by linarith [hb.2.1]
      have hK12 : N.K 1 2 ≤ 43 / 441 := by linarith [hb.2.2]
      have hD02 : N.D 0 2 ≤ (5 / 8) * (2 + N.L 0) :=
        hD_lin hK02 (by norm_num) (by norm_num)
      have hD12 : N.D 1 2 ≤ (5 / 8) * (2 + N.L 1) :=
        hD_lin hK12 (by norm_num) (by norm_num)
      have h0 : (1 + N.L 0) + N.D 0 2 + F 2 ≤ N.M / 3 := by
        dsimp only [F, UniNorm.F_def]; linarith [N.maj12, N.M_eq]
      have h1 : 2 * (1 + N.L 1) + N.D 1 2 ≤ F 1 := by
        dsimp only [F, UniNorm.F_def]; linarith [N.D_nn 1 0]
      have hpin_eq : N.PIN = N.D 0 2 + N.D 1 2 + F 2 - 2 := by
        dsimp only [F, UniNorm.F_def]; linarith [N.PIN_eq]
      have hyb : N.D 0 2 ≤ (5 / 13) * (N.M / 3 + 1 - F 2) := by linarith
      have htb : N.D 1 2 ≤ (5 / 21) * (N.M / 3 + 2) := by linarith
      linarith
    · push Not at hq01
      have hq2_pos : ∀ i j : Fin 3, 0 < q2 i j := fun i j =>
        Real.sqrt_pos.2 (by linarith [N.P_nn i j, N.K_nn i j])
      have hinv : ∀ i j : Fin 3, i ≠ j → (q2 i j)⁻¹ ≤ (q i)⁻¹ + (q j)⁻¹ := fun i j hij =>
        harm_star_inv (by linarith [hq1 i]) (by linarith [hq1 j]) (hq2_pos i j)
          (by dsimp only [q, q2]; rw [Real.sq_sqrt (by linarith [N.P_nn i j, N.K_nn i j])]
              exact N.harm_star i j hij)
      have hq2_lt20 : q 2 < 20 := by
        by_contra h20; push Not at h20
        have hlt_other : ∀ i : Fin 3, i ≠ 2 → q i < 20 → F i ≤ 480 := by
          intro i _ hlt
          have hsq : q i ^ 2 ≤ 20 ^ 2 :=
            (sq_le_sq₀ (by linarith [hq1 i]) (by norm_num)).2 hlt.le
          linarith [hrow_F i]
        by_cases h0_ge : 20 ≤ q 0
        · have hi := hinv 0 2 (by decide)
          have h1 : (q 0)⁻¹ ≤ (20 : ℝ)⁻¹ :=
            (inv_le_inv₀ (by linarith) (by norm_num)).2 h0_ge
          have h2 : (q 2)⁻¹ ≤ (20 : ℝ)⁻¹ :=
            (inv_le_inv₀ (by linarith) (by norm_num)).2 h20
          have h3 : (10 : ℝ)⁻¹ < (q2 0 2)⁻¹ :=
            (inv_lt_inv₀ (by norm_num) (hq2_pos 0 2)).2 hq02_lt
          linarith
        · push Not at h0_ge
          by_cases h1_ge : 20 ≤ q 1
          · have hi := hinv 1 2 (by decide)
            have h1 : (q 1)⁻¹ ≤ (20 : ℝ)⁻¹ :=
              (inv_le_inv₀ (by linarith) (by norm_num)).2 h1_ge
            have h2 : (q 2)⁻¹ ≤ (20 : ℝ)⁻¹ :=
              (inv_le_inv₀ (by linarith) (by norm_num)).2 h20
            have h3 : (10 : ℝ)⁻¹ < (q2 1 2)⁻¹ :=
              (inv_lt_inv₀ (by norm_num) (hq2_pos 1 2)).2 hq12_lt
            linarith
          · push Not at h1_ge
            have hF0 := hlt_other 0 (by decide) h0_ge
            have hF1 := hlt_other 1 (by decide) h1_ge
            linarith
      have hF2_480 : F 2 ≤ 480 := by
        have hsq : q 2 ^ 2 ≤ 20 ^ 2 :=
          (sq_le_sq₀ (by linarith [hq1 2]) (by norm_num)).2 hq2_lt20.le
        linarith [hrow_F 2]
      have hq0_gt32 : 32 < q 0 := by
        by_contra h32; push Not at h32
        have hsq : q 0 ^ 2 ≤ 32 ^ 2 :=
          (sq_le_sq₀ (by linarith [hq1 0]) (by norm_num)).2 h32
        linarith [hrow_F 0]
      have hq2_lt15 : q 2 < 15 := by
        by_contra h15; push Not at h15
        have hi := hinv 0 2 (by decide)
        have h1 : (q 0)⁻¹ ≤ (32 : ℝ)⁻¹ :=
          (inv_le_inv₀ (by linarith) (by norm_num)).2 hq0_gt32.le
        have h2 : (q 2)⁻¹ ≤ (15 : ℝ)⁻¹ :=
          (inv_le_inv₀ (by linarith) (by norm_num)).2 h15
        have h3 : (10 : ℝ)⁻¹ < (q2 0 2)⁻¹ :=
          (inv_lt_inv₀ (by norm_num) (hq2_pos 0 2)).2 hq02_lt
        linarith
      have hF2_285 : F 2 ≤ 285 := by
        have hsq : q 2 ^ 2 ≤ 15 ^ 2 :=
          (sq_le_sq₀ (by linarith [hq1 2]) (by norm_num)).2 hq2_lt15.le
        linarith [hrow_F 2]
      have hq0_gt35 : 35 < q 0 := by
        by_contra h35; push Not at h35
        have hsq : q 0 ^ 2 ≤ 35 ^ 2 :=
          (sq_le_sq₀ (by linarith [hq1 0]) (by norm_num)).2 h35
        linarith [hrow_F 0]
      have hq2_lt14 : q 2 < 14 := by
        by_contra h14; push Not at h14
        have hi := hinv 0 2 (by decide)
        have h1 : (q 0)⁻¹ < (35 : ℝ)⁻¹ :=
          (inv_lt_inv₀ (by linarith) (by norm_num)).2 hq0_gt35
        have h2 : (q 2)⁻¹ ≤ (14 : ℝ)⁻¹ :=
          (inv_le_inv₀ (by linarith) (by norm_num)).2 h14
        have h3 : (10 : ℝ)⁻¹ < (q2 0 2)⁻¹ :=
          (inv_lt_inv₀ (by norm_num) (hq2_pos 0 2)).2 hq02_lt
        linarith
      have hq1_lt60 : q 1 < 60 := by
        by_contra h60; push Not at h60
        have hi := hinv 0 1 (by decide)
        have h1 : (q 0)⁻¹ ≤ (35 : ℝ)⁻¹ :=
          (inv_le_inv₀ (by linarith) (by norm_num)).2 hq0_gt35.le
        have h2 : (q 1)⁻¹ ≤ (60 : ℝ)⁻¹ :=
          (inv_le_inv₀ (by linarith) (by norm_num)).2 h60
        have h3 : (22 : ℝ)⁻¹ < (q2 0 1)⁻¹ :=
          (inv_lt_inv₀ (by norm_num) (hq2_pos 0 1)).2 hq01
        linarith
      have hF2_252 : F 2 ≤ 252 := by
        have hsq : q 2 ^ 2 ≤ 14 ^ 2 :=
          (sq_le_sq₀ (by linarith [hq1 2]) (by norm_num)).2 hq2_lt14.le
        linarith [hrow_F 2]
      have hK12 : N.K 1 2 ≤ 69 / 1156 := by
        have hq12_ge1 : 1 ≤ q2 1 2 :=
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + N.P 1 2 + N.K 1 2) :=
              Real.sqrt_le_sqrt (by linarith [N.P_nn 1 2, N.K_nn 1 2])
        have hu := harm_disj_upper (a := q 0) (b := q2 1 2) (c := 35) (by norm_num) hq0_gt35.le
          hq12_ge1 (N.harm_disj 0 1 2 (by decide) (by decide) (by decide))
        have hsq : 1 + N.P 1 2 + N.K 1 2 ≤ (35 / 34) ^ 2 := by
          have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 35 / 34)).2
            (by linarith : q2 1 2 ≤ 35 / 34)
          rwa [Real.sq_sqrt (by linarith [N.P_nn 1 2, N.K_nn 1 2])] at h
        linarith [N.P_nn 1 2]
      have hD12_30 : N.D 1 2 ≤ 30 := by
        have h1 := hD 1 2
        have hA1 : N.A 1 ≤ q 1 ^ 2 := by
          dsimp only [q]
          rw [Real.sq_sqrt (by linarith [N.L_nn 1, N.A_nn 1])]; linarith [N.L_nn 1]
        have hq1_sq : q 1 ^ 2 ≤ 60 ^ 2 :=
          (sq_le_sq₀ (by linarith [hq1 1]) (by norm_num)).2 hq1_lt60.le
        have hsq : (2 * Real.sqrt (N.A 1 * N.K 1 2)) ^ 2 ≤ 30 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (N.A_nn 1) (N.K_nn 1 2))]
          have hprod : N.A 1 * N.K 1 2 ≤ 3600 * (69 / 1156) :=
            mul_le_mul (by linarith) hK12 (N.K_nn 1 2) (by norm_num)
          linarith
        have hle := (sq_le_sq₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 30)).1 hsq
        exact h1.trans hle
      have hrow_frac : (N.D 0 2 + F 2) * (2 * N.M / 3 - F 2) ≤ N.M ^ 2 / 9 := by
        have h1 : (1 + N.L 0) + N.D 0 2 + F 2 ≤ N.M / 3 := by
          dsimp only [F, UniNorm.F_def]; linarith [N.maj12, N.M_eq]
        have hx : N.D 0 2 + F 2 ≤ N.D 0 1 := by
          dsimp only [F, UniNorm.F_def] at h1 hF1_le ⊢; linarith [N.M_eq]
        have hprod : (N.D 0 2 + F 2) * N.D 0 2 ≤ N.D 0 1 * N.D 0 2 :=
          mul_le_mul_of_nonneg_right hx (N.D_nn 0 2)
        have hcomp := N.D_comp 0 1 2 (by decide) (by decide) (by decide)
        have hSsq : (1 + N.L 0) ^ 2 ≤ (N.M / 3 - N.D 0 2 - F 2) ^ 2 :=
          (sq_le_sq₀ (by linarith [N.L_nn 0]) (by linarith [N.L_nn 0])).2 (by linarith)
        nlinarith
      have hpin_eq : N.PIN = N.D 0 2 + F 2 + N.D 1 2 - 2 := by
        dsimp only [F, UniNorm.F_def]; linarith [N.PIN_eq]
      have hnn_yF : 0 ≤ N.D 0 2 + F 2 := by
        dsimp only [F, UniNorm.F_def]
        linarith [N.D_nn 0 2, N.L_nn 2, N.D_nn 2 0, N.D_nn 2 1]
      have hcoef : (2 / 3 - 252 / 2500) * N.M ≤ 2 * N.M / 3 - F 2 := by linarith
      have hmul : ((2 / 3 - 252 / 2500) * (N.D 0 2 + F 2)) * N.M ≤ (N.M / 9) * N.M := by
        have h1 := (mul_le_mul_of_nonneg_left hcoef hnn_yF).trans hrow_frac
        linarith
      have hmy : (2 / 3 - 252 / 2500) * (N.D 0 2 + F 2) ≤ N.M / 9 :=
        le_of_mul_le_mul_right hmul (by linarith)
      linarith
  rw [uni_pinProb_eq hU σ]
  have hrat : vDot vPIN (uniVec hU σ) / vDot vZ (uniVec hU σ) = N.PIN / N.M := by
    change vDot vPIN (uniVec hU σ) / vDot vZ (uniVec hU σ) =
      (vDot vPIN (uniVec hU σ) / uniC hU) / (vDot vZ (uniVec hU σ) / uniC hU)
    field_simp [hC.ne']
  rw [hrat, div_lt_iff₀ (by linarith : 0 < N.M)]
  linarith

/-- **Asymptotic Explicit-Cutoff Unilateral Pin Bound (`M ≥ 2^24 → pin < 1 / 6`)**
(`balance-unilateral-pin-asymptotic.md`): for any unilateral cap-2 triple with canonical `≥ 2/3`
ordering `σ` and `prob (IsBaseline T) ≤ 6 / 2^24` (equivalently `M = 6 / β ≥ 2^24`),
`pinProb T (σ 2).1 < 1 / 6`. -/
theorem unilateral_pin_high_M_2pow24 {T : Finset α} (hU : IsUnilateralTriple T)
    (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1))
    (hbeta : prob (IsBaseline T) ≤ 6 / (2 : ℝ) ^ 24) :
    pinProb T (σ 2).1 < 1 / 6 := by
  let N := mkUniNorm hU σ hmaj
  have hC : 0 < uniC hU := uniC_pos hU
  have hZ_pos : 0 < vDot vZ (uniVec hU σ) := uniZ_pos hU σ
  have hM : (16777216 : ℝ) ≤ N.M := by
    rw [uni_baseline_prob_eq hU σ] at hbeta
    have h1 := (div_le_iff₀ hZ_pos).1 hbeta
    change (16777216 : ℝ) ≤ vDot vZ (uniVec hU σ) / uniC hU
    rw [le_div_iff₀ hC]
    norm_num at h1; linarith
  obtain ⟨_, _, hA, hD, _, hL2⟩ := uniNorm_basic N
  let Q2 (i j : Fin 3) := 1 + N.P i j + N.K i j
  let F (i : Fin 3) := N.F_def i
  have hD_lin : ∀ {i j : Fin 3} {kcap c : ℝ}, N.K i j ≤ kcap → 0 ≤ c → 4 * kcap ≤ c ^ 2 →
      N.D i j ≤ c * (2 + N.L i) := by
    intro i j kcap c hK hc hsq
    have h1 := hD i j
    have h2 : N.A i * N.K i j ≤ (2 + N.L i) ^ 2 * kcap :=
      mul_le_mul (hA i) hK (N.K_nn i j) (sq_nonneg _)
    have h3 : 2 * Real.sqrt (N.A i * N.K i j) ≤ c * (2 + N.L i) := by
      have hs : (2 * Real.sqrt (N.A i * N.K i j)) ^ 2 ≤ (c * (2 + N.L i)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (N.A_nn i) (N.K_nn i j))]
        have hpos : 0 ≤ (2 + N.L i) ^ 2 := sq_nonneg _
        nlinarith
      exact (sq_le_sq₀ (by positivity) (mul_nonneg hc (by linarith [N.L_nn i]))).1 hs
    exact h1.trans h3
  have hPIN_lt : N.PIN < N.M / 6 := by
    by_cases hhigh : 10000 ≤ Q2 0 1 ∨ 10000 ≤ Q2 0 2 ∨ 10000 ≤ Q2 1 2
    · have hhigh_bounds : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → 10000 ≤ Q2 i j →
          N.L k ≤ 1 ∧ N.K i k ≤ 1 / 49 ∧ N.K j k ≤ 1 / 49 ∧
          F k ≤ 6 := by
        intro i j k hij hik hjk hQ
        have hsq : 100 ≤ Real.sqrt (Q2 i j) := by
          have h100 : (100 : ℝ) = Real.sqrt (100 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          rw [h100]; exact Real.sqrt_le_sqrt (by norm_num; exact hQ)
        have hb := uniNorm_high_pair_bounds N hij hik hjk (by norm_num) hsq
        have hLk : N.L k ≤ 1 := by linarith [hb.1, N.A_nn k]
        have hKik : N.K i k ≤ 1 / 49 := by linarith [hb.2.1]
        have hKjk : N.K j k ≤ 1 / 49 := by linarith [hb.2.2]
        have hKki : N.K k i ≤ 1 / 49 := by rw [N.K_comm]; exact hKik
        have hKkj : N.K k j ≤ 1 / 49 := by rw [N.K_comm]; exact hKjk
        have hDki : N.D k i ≤ (2 / 7) * (2 + N.L k) := hD_lin hKki (by norm_num) (by norm_num)
        have hDkj : N.D k j ≤ (2 / 7) * (2 + N.L k) := hD_lin hKkj (by norm_num) (by norm_num)
        have hFk : F k ≤ 6 := by
          match k with
          | 0 =>
            match i, j with
            | 1, 2 | 2, 1 => dsimp only [F, UniNorm.F_def]; linarith
            | 0, 0 | 0, 1 | 0, 2 => exact absurd rfl hik
            | 1, 0 | 2, 0 => exact absurd rfl hjk
            | 1, 1 | 2, 2 => exact absurd rfl hij
          | 1 =>
            match i, j with
            | 0, 2 | 2, 0 => dsimp only [F, UniNorm.F_def]; linarith
            | 1, 0 | 1, 1 | 1, 2 => exact absurd rfl hik
            | 0, 1 | 2, 1 => exact absurd rfl hjk
            | 0, 0 | 2, 2 => exact absurd rfl hij
          | 2 =>
            match i, j with
            | 0, 1 | 1, 0 => dsimp only [F, UniNorm.F_def]; linarith
            | 2, 0 | 2, 1 | 2, 2 => exact absurd rfl hik
            | 0, 2 | 1, 2 => exact absurd rfl hjk
            | 0, 0 | 1, 1 => exact absurd rfl hij
        exact ⟨hLk, hKik, hKjk, hFk⟩
      rcases hhigh with h01 | h02 | h12
      · obtain ⟨hL2, hK02, hK12, _⟩ := hhigh_bounds (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (by decide) h01
        have hK20 : N.K 2 0 ≤ 1 / 49 := by rw [N.K_comm]; exact hK02
        have hK21 : N.K 2 1 ≤ 1 / 49 := by rw [N.K_comm]; exact hK12
        have hD02 : N.D 0 2 ≤ (2 / 7) * (2 + N.L 0) := hD_lin hK02 (by norm_num) (by norm_num)
        have hD12 : N.D 1 2 ≤ (2 / 7) * (2 + N.L 1) := hD_lin hK12 (by norm_num) (by norm_num)
        have hD20 : N.D 2 0 ≤ (2 / 7) * (2 + N.L 2) := hD_lin hK20 (by norm_num) (by norm_num)
        have hD21 : N.D 2 1 ≤ (2 / 7) * (2 + N.L 2) := hD_lin hK21 (by norm_num) (by norm_num)
        have hLsum : 2 * (N.L 0 + N.L 1 + N.L 2) ≤ N.M - 6 := by
          linarith [N.M_eq, N.D_nn 0 1, N.D_nn 0 2, N.D_nn 1 0, N.D_nn 1 2,
            N.D_nn 2 0, N.D_nn 2 1]
        linarith [N.PIN_eq, N.L_nn 0, N.L_nn 1, N.L_nn 2]
      · exfalso
        obtain ⟨_, hK01, _, hF1⟩ := hhigh_bounds (i := 0) (j := 2) (k := 1)
          (by decide) (by decide) (by decide) h02
        have hD01 : N.D 0 1 ≤ (2 / 7) * (2 + N.L 0) := hD_lin hK01 (by norm_num) (by norm_num)
        have hS0 : 2 * (1 + N.L 0) ≤ N.M := by
          linarith [N.M_eq, N.L_nn 1, N.L_nn 2, N.D_nn 0 1, N.D_nn 0 2, N.D_nn 1 0, N.D_nn 1 2,
            N.D_nn 2 0, N.D_nn 2 1]
        have hW01 : 1 + N.L 0 + N.D 0 1 ≤ N.M / 2 + N.M / 7 + 1 := by linarith
        dsimp only [F, UniNorm.F_def] at hF1
        linarith [N.maj12]
      · exfalso
        obtain ⟨_, _, _, hF0⟩ := hhigh_bounds (i := 1) (j := 2) (k := 0)
          (by decide) (by decide) (by decide) h12
        dsimp only [F, UniNorm.F_def] at hF0
        linarith [N.maj01, N.maj02, N.M_eq, N.L_nn 1, N.L_nn 2, N.D_nn 1 2, N.D_nn 2 1]
    · push Not at hhigh
      obtain ⟨h01, h02, h12⟩ := hhigh
      have hK_lt : ∀ i j : Fin 3, i ≠ j → N.K i j ≤ 10000 := by
        intro i j hij
        match i, j with
        | 0, 1 => dsimp only [Q2] at h01; linarith [N.P_nn 0 1]
        | 0, 2 => dsimp only [Q2] at h02; linarith [N.P_nn 0 2]
        | 1, 0 => rw [N.K_comm]; dsimp only [Q2] at h01; linarith [N.P_nn 0 1]
        | 1, 2 => dsimp only [Q2] at h12; linarith [N.P_nn 1 2]
        | 2, 0 => rw [N.K_comm]; dsimp only [Q2] at h02; linarith [N.P_nn 0 2]
        | 2, 1 => rw [N.K_comm]; dsimp only [Q2] at h12; linarith [N.P_nn 1 2]
        | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
      have hsmall_F : ∀ i : Fin 3, N.L i ≤ 400 → F i ≤ 262144 := by
        intro i hLi
        have hD_bd : ∀ j : Fin 3, i ≠ j → N.D i j ≤ 200 * (2 + N.L i) := fun j hij =>
          hD_lin (hK_lt i j hij) (by norm_num) (by norm_num)
        match i with
        | 0 =>
          dsimp only [F, UniNorm.F_def]
          linarith [hD_bd 1 (by decide), hD_bd 2 (by decide)]
        | 1 =>
          dsimp only [F, UniNorm.F_def]
          linarith [hD_bd 0 (by decide), hD_bd 2 (by decide)]
        | 2 =>
          dsimp only [F, UniNorm.F_def]
          linarith [hD_bd 0 (by decide), hD_bd 1 (by decide)]
      have hnot_two_big : ∀ i j : Fin 3, i ≠ j → ¬ (400 < N.L i ∧ 400 < N.L j) := by
        rintro i j hij ⟨hi, hj⟩
        have hQi : 40000 < 1 + N.L i + N.A i := by nlinarith only [hi, hL2 i]
        have hQj : 40000 < 1 + N.L j + N.A j := by nlinarith only [hj, hL2 j]
        have h200 : (200 : ℝ) = Real.sqrt (200 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        have hqi : 200 < Real.sqrt (1 + N.L i + N.A i) := by
          rw [h200]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        have hqj : 200 < Real.sqrt (1 + N.L j + N.A j) := by
          rw [h200]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        have hQ2_lt : Q2 i j < 10000 := by
          match i, j with
          | 0, 1 => exact h01
          | 0, 2 => exact h02
          | 1, 0 => dsimp only [Q2]; rw [N.P_comm, N.K_comm]; exact h01
          | 1, 2 => exact h12
          | 2, 0 => dsimp only [Q2]; rw [N.P_comm, N.K_comm]; exact h02
          | 2, 1 => dsimp only [Q2]; rw [N.P_comm, N.K_comm]; exact h12
          | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
        have hq2_lt : Real.sqrt (Q2 i j) < 100 := by
          have h100 : (100 : ℝ) = Real.sqrt (100 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          rw [h100]
          exact Real.sqrt_lt_sqrt (by linarith [N.P_nn i j, N.K_nn i j]) (by linarith)
        have hhs := N.harm_star i j hij
        have h1 : 100 < Real.sqrt (1 + N.L i + N.A i) - Real.sqrt (Q2 i j) := by linarith
        have h2 : 100 < Real.sqrt (1 + N.L j + N.A j) - Real.sqrt (Q2 i j) := by linarith
        have h3 : 10000 < (Real.sqrt (1 + N.L i + N.A i) - Real.sqrt (Q2 i j)) *
            (Real.sqrt (1 + N.L j + N.A j) - Real.sqrt (Q2 i j)) := by nlinarith only [h1, h2]
        dsimp only [Q2] at h3 hQ2_lt; linarith
      have hL0_big : 400 < N.L 0 := by
        by_contra hle; push Not at hle
        have hF0 := hsmall_F 0 hle
        dsimp only [F, UniNorm.F_def] at hF0
        linarith [N.maj01, N.maj02, N.M_eq, N.L_nn 1, N.L_nn 2, N.D_nn 1 2, N.D_nn 2 1]
      have hL1_sm : N.L 1 ≤ 400 := by
        by_contra hgt; push Not at hgt; exact hnot_two_big 0 1 (by decide) ⟨hL0_big, hgt⟩
      have hL2_sm : N.L 2 ≤ 400 := by
        by_contra hgt; push Not at hgt; exact hnot_two_big 0 2 (by decide) ⟨hL0_big, hgt⟩
      have hF1 := hsmall_F 1 hL1_sm
      have hF2 := hsmall_F 2 hL2_sm
      let s := (1 + N.L 0) / N.M
      let x := N.D 0 1 / N.M
      let y := N.D 0 2 / N.M
      let δ := (F 1 + F 2) / N.M
      have hM_pos : 0 < N.M := by linarith
      have hs_pos : 0 < s := div_pos (by linarith [N.L_nn 0]) hM_pos
      have hy_nn : 0 ≤ y := div_nonneg (N.D_nn 0 2) hM_pos.le
      have hδ_nn : 0 ≤ δ := div_nonneg (by
        dsimp only [F, UniNorm.F_def]
        linarith [N.L_nn 1, N.L_nn 2, N.D_nn 1 0, N.D_nn 1 2, N.D_nn 2 0, N.D_nn 2 1]) hM_pos.le
      have hδ_le : δ ≤ 1 / 32 := by
        dsimp only [δ]; rw [div_le_iff₀ hM_pos]; linarith
      have htot : 1 = 2 * s + x + y + δ := by
        dsimp only [s, x, y, δ, F, UniNorm.F_def]; field_simp [hM_pos.ne']; linarith [N.M_eq]
      have hmaj_x : s + 2 * y - δ ≤ x := by
        have h1 : (1 + N.L 0) + 2 * N.D 0 2 - (F 1 + F 2) ≤ N.D 0 1 := by
          dsimp only [F, UniNorm.F_def]
          linarith [N.maj12, N.M_eq, N.L_nn 1, N.L_nn 2, N.D_nn 1 0, N.D_nn 1 2,
            N.D_nn 2 0, N.D_nn 2 1]
        have hd := div_le_div_of_nonneg_right h1 hM_pos.le
        dsimp only [s, x, y, δ]; field_simp [hM_pos.ne'] at hd ⊢; linarith
      have hrow_xy : x * y ≤ s ^ 2 := by
        have hd := div_le_div_of_nonneg_right (N.D_comp 0 1 2 (by decide) (by decide) (by decide))
          (sq_pos_of_pos hM_pos).le
        dsimp only [x, y, s]; field_simp [hM_pos.ne'] at hd ⊢; linarith
      have h2y : 2 * y ≤ s + δ := by
        by_contra! hn
        have hxs : 2 * s < x := by linarith
        have h1 : s ^ 2 < (2 * s) * y := by nlinarith [mul_pos hs_pos (by linarith : 0 < 2 * y - s)]
        have h2 := mul_le_mul_of_nonneg_right hxs.le hy_nn
        linarith
      have hyδ : y + δ ≤ 1 / 9 + 4 * δ / 3 := by linarith
      have hpin_le : N.PIN / N.M ≤ y + δ := by
        have h1 : N.PIN ≤ N.D 0 2 + (F 1 + F 2) := by
          dsimp only [F, UniNorm.F_def]
          linarith [N.PIN_eq, N.L_nn 1, N.D_nn 1 0]
        have hd := div_le_div_of_nonneg_right h1 hM_pos.le
        dsimp only [y, δ]; field_simp [hM_pos.ne'] at hd ⊢; linarith
      have hlt6 : N.PIN / N.M < 1 / 6 := by linarith
      exact (div_lt_iff₀ hM_pos).1 hlt6 |> fun h => by linarith
  rw [uni_pinProb_eq hU σ]
  have hrat : vDot vPIN (uniVec hU σ) / vDot vZ (uniVec hU σ) = N.PIN / N.M := by
    change vDot vPIN (uniVec hU σ) / vDot vZ (uniVec hU σ) =
      (vDot vPIN (uniVec hU σ) / uniC hU) / (vDot vZ (uniVec hU σ) / uniC hU)
    field_simp [hC.ne']
  rw [hrat, div_lt_iff₀ (by linarith : 0 < N.M)]
  linarith

end UnilateralPinTheorems

end DesignatedAntichainBalance
