import MathProofs.DesignatedAntichainBalance.Basic
import MathProofs.PosetSharedMiddle.ACPP.BrunnMinkowski
import MathProofs.PosetSharedMiddle.ACPP.ChainVolume
import MathProofs.PosetSharedMiddle.ACPP.OrderSlice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Order-Polytope Marked Gaps: Stanley Volume, Prékopa Log-Concavity, and FKG/Holley Association

Establishes the unconditional measure-theoretic core of Engine B for arbitrary finite posets
`[PartialOrder Q] [Fintype Q]`:
- `volume_orderPolytope`: Stanley's identity
  `volume (orderPolytope Q) = Nat.card (LinExt Q) / (Fintype.card Q).factorial`,
- `gap`: the marked gap `x m₀ - max_{d ∈ E} x d` (with `max_∅ = 0`) for `E ⊆ {d | d < m₀}`,
- `AddSlot1` / `AddSlot2` and their exact linear-extension count identities via Tonelli:
  * `card_linExt_addSlot1`: `|LinExt (AddSlot1 Q m₀ E)| = (|Q| + 1) * |LinExt Q| * E_Q[gap E]`,
  * `card_linExt_addSlot2`:
    `|LinExt (AddSlot2 Q m₀ E₁ E₂)|`
    `= (|Q| + 2)(|Q| + 1) * |LinExt Q| * E_Q[gap E₁ * gap E₂ - (gap E₂)^2 / 2]`,
- `gapSurvival_logConcave`: Prékopa log-concavity of `t ↦ P_Q[gap E ≥ t]` via
  `PosetSharedMiddle.brunnMinkowski_mul`,
- `prob_all_gap_ge_prod`: joint positive association
  `P_Q[∀ i, t i ≤ gap (E i)] ≥ ∏ i, P_Q[t i ≤ gap (E i)]`, proved via finite-grid FKG and
  shift-Holley (`Mathlib.Combinatorics.SetFamily.FourFunctions`) plus a closed-halfspace
  Riemann-sum squeeze limit,
- `expect_gap_mul_ge`: positive covariance `E_Q[gap E₁ * gap E₂] ≥ E_Q[gap E₁] * E_Q[gap E₂]`.
-/

namespace DesignatedAntichainBalance

open Finset MeasureTheory Set PosetSharedMiddle
open scoped ENNReal Pointwise

section StanleyVolume

variable {Q : Type*} [PartialOrder Q] [Fintype Q]

/-- Every point `v` in `orderPolytope Q` with injective coordinates belongs to the `chainSet` of a
unique linear extension `L : LinExt Q`. -/
theorem volume_orderPolytope :
    volume (orderPolytope Q) =
      (Nat.card (LinExt Q) : ℝ≥0∞) / ((Fintype.card Q).factorial : ℝ≥0∞) := by
  classical
  let _ : Fintype (LinExt Q) := Fintype.ofFinite (LinExt Q)
  let I : Set ℝ := Icc (0 : ℝ) 1
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_vol : volume I = 1 := by simp [I]
  let C (L : LinExt Q) : Set (Q → ℝ) := chainSet (fun x => (L.1 x : ℕ)) I
  have hC_meas : ∀ L : LinExt Q, MeasurableSet (C L) :=
    fun L => measurableSet_chainSet _ hI_meas
  have hC_sub : ∀ L : LinExt Q, C L ⊆ orderPolytope Q := by
    intro L v hv
    refine ⟨fun x y hxy => (hv.1 x y (L.2 hxy)).le, hv.2⟩
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro L₁ L₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro v hv₁ hv₂
    apply hne
    apply Subtype.ext; apply Equiv.ext; intro x
    apply Fin.ext
    rw [val_eq_lowerCount L₁.1 (fun a b h => hv₁.1 a b h) x,
        val_eq_lowerCount L₂.1 (fun a b h => hv₂.1 a b h) x]
  have hcover : orderPolytope Q ⊆ (⋃ L : LinExt Q, C L) ∪ {v : Q → ℝ | ¬ Function.Injective v} := by
    intro v hv
    by_cases hinj : Function.Injective v
    · left
      rw [Set.mem_iUnion]
      let e : Q ≃ Fin (Fintype.card Q) := lowerCountEquiv hinj
      have hmono : StrictMono e := by
        intro x y hxy
        have hle : v x ≤ v y := hv.1 x y hxy
        have hlt : v x < v y := lt_of_le_of_ne hle (hinj.ne hxy.ne)
        exact (lowerCountEquiv_lt_iff hinj).2 hlt
      refine ⟨⟨e, hmono⟩, fun a b hab => (lowerCountEquiv_lt_iff hinj).1 hab, hv.2⟩
    · exact Or.inr hinj
  have hvol_eq : volume (orderPolytope Q) = volume (⋃ L : LinExt Q, C L) := by
    apply le_antisymm
    · calc volume (orderPolytope Q)
          ≤ volume ((⋃ L : LinExt Q, C L) ∪ {v : Q → ℝ | ¬ Function.Injective v}) :=
            measure_mono hcover
        _ ≤ volume (⋃ L : LinExt Q, C L) + volume {v : Q → ℝ | ¬ Function.Injective v} :=
            measure_union_le _ _
        _ = volume (⋃ L : LinExt Q, C L) := by rw [volume_not_injective, add_zero]
    · exact measure_mono (Set.iUnion_subset hC_sub)
  have hU := measure_iUnion (μ := volume) hdisj hC_meas
  rw [tsum_fintype] at hU
  have hC_vol : ∀ L : LinExt Q, volume (C L) = 1 / ((Fintype.card Q).factorial : ℝ≥0∞) := by
    intro L
    have hinj : Function.Injective (fun x : Q => (L.1 x : ℕ)) :=
      fun a b h => L.1.injective (Fin.ext h)
    rw [volume_chainSet hinj hI_meas, hI_vol, one_pow]
  rw [hvol_eq, hU, Finset.sum_congr rfl fun L _ => hC_vol L, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one_div]

theorem volume_orderPolytope_pos : 0 < volume (orderPolytope Q) := by
  rw [volume_orderPolytope]
  have hpos : (0 : ℝ≥0∞) < (Nat.card (LinExt Q) : ℝ≥0∞) := by
    exact_mod_cast card_linExt_pos (α := Q)
  have hne_top : ((Fintype.card Q).factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  exact ENNReal.div_pos hpos.ne' hne_top

theorem volume_orderPolytope_ne_top : volume (orderPolytope Q) ≠ ∞ := by
  have hsub : orderPolytope Q ⊆ Set.pi Set.univ fun _ : Q => Icc (0 : ℝ) 1 :=
    fun _ hv x _ => hv.2 x
  have h1 : volume (Set.pi Set.univ fun _ : Q => Icc (0 : ℝ) 1) = 1 := by
    rw [volume_pi_pi]; simp
  exact ne_top_of_le_ne_top (by rw [h1]; exact ENNReal.one_ne_top) (measure_mono hsub)

theorem volume_orderPolytope_toReal :
    (volume (orderPolytope Q)).toReal =
      (Nat.card (LinExt Q) : ℝ) / ((Fintype.card Q).factorial : ℝ) := by
  rw [volume_orderPolytope, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem volume_orderPolytope_toReal_pos : 0 < (volume (orderPolytope Q)).toReal :=
  ENNReal.toReal_pos volume_orderPolytope_pos.ne' volume_orderPolytope_ne_top

omit [Fintype Q] in
theorem isCompact_orderPolytope : IsCompact (orderPolytope Q) := by
  have hsub : orderPolytope Q ⊆ Set.pi Set.univ fun _ : Q => Icc (0 : ℝ) 1 :=
    fun _ hv x _ => hv.2 x
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_orderPolytope hsub

theorem measurableSet_orderPolytope : MeasurableSet (orderPolytope Q) :=
  isClosed_orderPolytope.measurableSet

/-- Normalized probability of a set `A` on the uniform order polytope `orderPolytope Q`. -/
noncomputable def polyProb (A : Set (Q → ℝ)) : ℝ :=
  (volume (orderPolytope Q ∩ A)).toReal / (volume (orderPolytope Q)).toReal

/-- Expectation of `f : (Q → ℝ) → ℝ` on the uniform order polytope `orderPolytope Q`. -/
noncomputable def polyExpect (f : (Q → ℝ) → ℝ) : ℝ :=
  (∫ x in orderPolytope Q, f x) / (volume (orderPolytope Q)).toReal

theorem polyProb_nonneg (A : Set (Q → ℝ)) : 0 ≤ polyProb (Q := Q) A :=
  div_nonneg ENNReal.toReal_nonneg volume_orderPolytope_toReal_pos.le

theorem polyProb_le_one (A : Set (Q → ℝ)) : polyProb (Q := Q) A ≤ 1 := by
  unfold polyProb
  rw [div_le_one volume_orderPolytope_toReal_pos]
  exact ENNReal.toReal_mono volume_orderPolytope_ne_top (measure_mono Set.inter_subset_left)

theorem polyProb_univ : polyProb (Q := Q) Set.univ = 1 := by
  unfold polyProb
  rw [Set.inter_univ, div_self volume_orderPolytope_toReal_pos.ne']

theorem polyProb_mono {A B : Set (Q → ℝ)} (h : A ⊆ B) :
    polyProb (Q := Q) A ≤ polyProb (Q := Q) B := by
  unfold polyProb
  have hne : volume (orderPolytope Q ∩ B) ≠ ∞ :=
    ne_top_of_le_ne_top volume_orderPolytope_ne_top (measure_mono Set.inter_subset_left)
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hne
      (measure_mono (Set.inter_subset_inter_right _ h)))
    volume_orderPolytope_toReal_pos.le

end StanleyVolume

section MarkedGapDef

variable {Q : Type*} [PartialOrder Q] [Fintype Q]

/-- Lower-endpoint floor `max_{d ∈ E} x d` (and `0` when `E = ∅`). -/
noncomputable def gapFloor (E : Finset Q) (x : Q → ℝ) : ℝ :=
  if h : E.Nonempty then E.sup' h x else 0

/-- Marked gap `G_E(x) = x m₀ - max_{d ∈ E} x d` (with `max_∅ = 0`). -/
noncomputable def gap (m₀ : Q) (E : Finset Q) (x : Q → ℝ) : ℝ :=
  x m₀ - gapFloor E x

omit [PartialOrder Q] [Fintype Q] in
theorem continuous_gapFloor (E : Finset Q) : Continuous (gapFloor E) := by
  unfold gapFloor
  split_ifs with h
  · induction h using Finset.Nonempty.cons_induction with
    | singleton a => simpa using continuous_apply a
    | cons a s has hs ih =>
      have : (fun x : Q → ℝ => (Finset.cons a s has).sup' (Finset.cons_nonempty has) x) =
          fun x => max (x a) (s.sup' hs x) := by
        funext x; exact Finset.sup'_cons hs x
      rw [this]
      exact (continuous_apply a).max ih
  · exact continuous_const

omit [PartialOrder Q] [Fintype Q] in
theorem continuous_gap (m₀ : Q) (E : Finset Q) : Continuous (gap m₀ E) :=
  (continuous_apply m₀).sub (continuous_gapFloor E)

omit [PartialOrder Q] [Fintype Q] in
theorem gapFloor_le_iff {E : Finset Q} {x : Q → ℝ} {c : ℝ} :
    gapFloor E x ≤ c ↔ (∀ d ∈ E, x d ≤ c) ∧ (E = ∅ → 0 ≤ c) := by
  unfold gapFloor
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    exact ⟨fun h1 => ⟨h1, fun he => False.elim (h.ne_empty he)⟩, fun ⟨h1, _⟩ => h1⟩
  · have he : E = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
    subst he; simp

omit [PartialOrder Q] [Fintype Q] in
theorem le_gap_iff {m₀ : Q} {E : Finset Q} {x : Q → ℝ} {t : ℝ} :
    t ≤ gap m₀ E x ↔ (∀ d ∈ E, t ≤ x m₀ - x d) ∧ (E = ∅ → t ≤ x m₀) := by
  unfold gap
  have h1 : t ≤ x m₀ - gapFloor E x ↔ gapFloor E x ≤ x m₀ - t := by
    constructor <;> intro h <;> linarith
  rw [h1, gapFloor_le_iff]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨fun d hd => by linarith [h2 d hd], fun he => by linarith [h3 he]⟩
  · rintro ⟨h2, h3⟩
    exact ⟨fun d hd => by linarith [h2 d hd], fun he => by linarith [h3 he]⟩

omit [Fintype Q] in
theorem gap_nonneg {m₀ : Q} {E : Finset Q} (hE : ∀ d ∈ E, d ≤ m₀)
    {x : Q → ℝ} (hx : x ∈ orderPolytope Q) : 0 ≤ gap m₀ E x := by
  rw [le_gap_iff]
  refine ⟨fun d hd => ?_, fun _ => (hx.2 m₀).1⟩
  rcases eq_or_lt_of_le (hE d hd) with rfl | hlt
  · linarith
  · linarith [hx.1 d m₀ hlt]

omit [Fintype Q] in
theorem gap_le_one {m₀ : Q} {E : Finset Q} {x : Q → ℝ} (hx : x ∈ orderPolytope Q) :
    gap m₀ E x ≤ 1 := by
  unfold gap gapFloor
  split_ifs with h
  · obtain ⟨d, hd⟩ := h
    have h1 : 0 ≤ E.sup' ⟨d, hd⟩ x := (hx.2 d).1.trans (Finset.le_sup' x hd)
    linarith [(hx.2 m₀).2]
  · linarith [(hx.2 m₀).2]

omit [Fintype Q] in
theorem gap_antitone {m₀ : Q} {E₁ E₂ : Finset Q} (hsub : E₁ ⊆ E₂)
    {x : Q → ℝ} (hx : x ∈ orderPolytope Q) : gap m₀ E₂ x ≤ gap m₀ E₁ x := by
  unfold gap gapFloor
  by_cases h2 : E₂.Nonempty <;> by_cases h1 : E₁.Nonempty <;> simp only [h1, h2, ↓reduceDIte]
  · have hle : E₁.sup' h1 x ≤ E₂.sup' h2 x :=
      Finset.sup'_le h1 _ fun d hd => Finset.le_sup' x (hsub hd)
    linarith
  · obtain ⟨d, hd⟩ := h2
    have h0 : 0 ≤ E₂.sup' ⟨d, hd⟩ x := (hx.2 d).1.trans (Finset.le_sup' x hd)
    linarith
  · exfalso; exact h2 (Finset.Nonempty.mono hsub h1)
  · linarith

omit [Fintype Q] in
theorem gap_union {m₀ : Q} (E₁ E₂ : Finset Q) [DecidableEq Q]
    {x : Q → ℝ} (hx : x ∈ orderPolytope Q) :
    gap m₀ (E₁ ∪ E₂) x = min (gap m₀ E₁ x) (gap m₀ E₂ x) := by
  apply le_antisymm
  · exact le_min (gap_antitone Finset.subset_union_left hx)
      (gap_antitone Finset.subset_union_right hx)
  · rw [le_gap_iff]
    refine ⟨fun d hd => ?_, fun he => ?_⟩
    · rcases Finset.mem_union.1 hd with h1 | h2
      · exact (min_le_left _ _).trans ((le_gap_iff.1 le_rfl).1 d h1)
      · exact (min_le_right _ _).trans ((le_gap_iff.1 le_rfl).1 d h2)
    · have h1 : E₁ = ∅ := (Finset.union_eq_empty.1 he).1
      exact (min_le_left _ _).trans ((le_gap_iff.1 le_rfl).2 h1)

omit [Fintype Q] in
theorem gap_biUnion {ι : Type*} [DecidableEq Q] {s : Finset ι} (hs : s.Nonempty)
    {m₀ : Q} (E : ι → Finset Q) {x : Q → ℝ} (hx : x ∈ orderPolytope Q) :
    gap m₀ (s.biUnion E) x = s.inf' hs (fun i => gap m₀ (E i) x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    have hbu : (Finset.cons a t hat).biUnion E = E a ∪ t.biUnion E := by
      ext z; simp
    rw [hbu, Finset.inf'_cons ht, gap_union (E a) (t.biUnion E) hx, ih]

end MarkedGapDef

section SlotExtensions

variable {Q : Type*} [PartialOrder Q] [Fintype Q]

/-- One-slot extension `Q ∪ {s}` where `s` sits below `m₀` (and everything `≥ m₀`) and above every
element `≤ d` for some `d ∈ E`, assuming `hE : ∀ d ∈ E, d < m₀`. -/
@[ext]
structure AddSlot1 (Q : Type*) [PartialOrder Q] (m₀ : Q) (E : Finset Q)
    (hE : ∀ d ∈ E, d < m₀) where
  val : Option Q

instance [DecidableEq Q] (m₀ : Q) (E : Finset Q) (hE : ∀ d ∈ E, d < m₀) :
    DecidableEq (AddSlot1 Q m₀ E hE) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨AddSlot1.ext, congrArg AddSlot1.val⟩

instance (m₀ : Q) (E : Finset Q) (hE : ∀ d ∈ E, d < m₀) : Fintype (AddSlot1 Q m₀ E hE) :=
  Fintype.ofEquiv (Option Q)
    { toFun := AddSlot1.mk, invFun := AddSlot1.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Helper predicate for strict order on `AddSlot1`. -/
def addSlot1Lt {m₀ : Q} {E : Finset Q} {hE : ∀ d ∈ E, d < m₀}
    (a b : AddSlot1 Q m₀ E hE) : Prop :=
  match a.val, b.val with
  | some x, some y => x < y
  | some x, none => ∃ d ∈ E, x ≤ d
  | none, some y => m₀ ≤ y
  | none, none => False

instance (m₀ : Q) (E : Finset Q) (hE : ∀ d ∈ E, d < m₀) :
    PartialOrder (AddSlot1 Q m₀ E hE) where
  le a b := a = b ∨ addSlot1Lt a b
  lt a b := addSlot1Lt a b
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · right
        rcases a with ⟨xa⟩; rcases b with ⟨xb⟩; rcases c with ⟨xc⟩
        cases xa with
        | none =>
          cases xb with
          | none => exact False.elim h1
          | some xb =>
            cases xc with
            | none =>
              obtain ⟨d, hd, hbd⟩ := h2
              exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt hbd (hE d hd)))
            | some xc => exact h1.trans h2.le
        | some xa =>
          cases xb with
          | none =>
            cases xc with
            | none => exact False.elim h2
            | some xc =>
              obtain ⟨d, hd, had⟩ := h1
              exact lt_of_le_of_lt had (lt_of_lt_of_le (hE d hd) h2)
          | some xb =>
            cases xc with
            | none =>
              obtain ⟨d, hd, hbd⟩ := h2
              exact ⟨d, hd, h1.le.trans hbd⟩
            | some xc => exact h1.trans h2
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exfalso
        rcases a with ⟨xa⟩; rcases b with ⟨xb⟩
        cases xa with
        | none =>
          cases xb with
          | none => exact h1
          | some xb =>
            obtain ⟨d, hd, hbd⟩ := h2
            exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt hbd (hE d hd)))
        | some xa =>
          cases xb with
          | none =>
            obtain ⟨d, hd, had⟩ := h1
            exact lt_irrefl _ (lt_of_le_of_lt h2 (lt_of_le_of_lt had (hE d hd)))
          | some xb => exact lt_asymm h1 h2
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · rcases b with ⟨xb⟩
        cases xb with
        | none => exact h
        | some xb => exact lt_irrefl xb h
      · rcases a with ⟨xa⟩; rcases b with ⟨xb⟩
        cases xa with
        | none =>
          cases xb with
          | none => exact h
          | some xb =>
            obtain ⟨d, hd, hbd⟩ := h2
            exact lt_irrefl _ (lt_of_le_of_lt h (lt_of_le_of_lt hbd (hE d hd)))
        | some xa =>
          cases xb with
          | none =>
            obtain ⟨d, hd, had⟩ := h
            exact lt_irrefl _ (lt_of_le_of_lt h2 (lt_of_le_of_lt had (hE d hd)))
          | some xb => exact lt_asymm h h2
    · rintro ⟨rfl | h, hn⟩
      · exact False.elim (hn (Or.inl rfl))
      · exact h

private lemma measurePreserving_piOptionEquivProd (Q : Type*) [Fintype Q] :
    MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ : Option Q => ℝ))
      volume volume := by
  have hsymm : MeasurePreserving (MeasurableEquiv.piOptionEquivProd (fun _ : Option Q => ℝ)).symm
      volume volume :=
    ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable, by
      rw [Measure.volume_eq_prod]
      exact Measure.pi_map_piOptionEquivProd (fun _ : Option Q => (volume : Measure ℝ))⟩
  exact hsymm.symm

private lemma piOptionEquivProd_symm_eq {Q : Type*} (x : Q → ℝ) (t : ℝ) :
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option Q => ℝ)).symm (x, t) =
      fun o => o.elim t x := by
  rw [MeasurableEquiv.symm_apply_eq]
  rfl

private lemma piOptionEquivProd_symm_none {Q : Type*} (x : Q → ℝ) (t : ℝ) :
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option Q => ℝ)).symm (x, t) none = t := by
  rw [piOptionEquivProd_symm_eq]; rfl

private lemma piOptionEquivProd_symm_some {Q : Type*} (x : Q → ℝ) (t : ℝ) (q : Q) :
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option Q => ℝ)).symm (x, t) (some q) = x q := by
  rw [piOptionEquivProd_symm_eq]; rfl

/-- Volume of `orderPolytope (AddSlot1 Q m₀ E hE)` equals `∫ x in orderPolytope Q, gap m₀ E x`. -/
theorem volume_orderPolytope_addSlot1 (m₀ : Q) (E : Finset Q) (hE : ∀ d ∈ E, d < m₀) :
    (volume (orderPolytope (AddSlot1 Q m₀ E hE))).toReal =
      ∫ x in orderPolytope Q, gap m₀ E x := by
  classical
  let eOpt : AddSlot1 Q m₀ E hE ≃ Option Q :=
    { toFun := AddSlot1.val, invFun := AddSlot1.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e : (AddSlot1 Q m₀ E hE → ℝ) ≃ᵐ (Q → ℝ) × ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ : Option Q => ℝ) eOpt).trans
      (MeasurableEquiv.piOptionEquivProd (fun _ => ℝ))
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_piOptionEquivProd Q).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Option Q => ℝ) eOpt)
  have hpre : ∀ p : (Q → ℝ) × ℝ,
      e.symm p ∈ orderPolytope (AddSlot1 Q m₀ E hE) ↔
        p.1 ∈ orderPolytope Q ∧ p.2 ∈ Icc (gapFloor E p.1) (p.1 m₀) := by
    intro ⟨x, t⟩
    have hev_none : e.symm (x, t) ⟨none⟩ = t := piOptionEquivProd_symm_none x t
    have hev_some : ∀ q : Q, e.symm (x, t) ⟨some q⟩ = x q := piOptionEquivProd_symm_some x t
    constructor
    · rintro ⟨hord, h01⟩
      have hx_ord : x ∈ orderPolytope Q := by
        refine ⟨fun u v huv => ?_, fun u => ?_⟩
        · have := hord ⟨some u⟩ ⟨some v⟩ huv
          rwa [hev_some, hev_some] at this
        · have := h01 ⟨some u⟩; rwa [hev_some] at this
      have ht_lo : gapFloor E x ≤ t := by
        rw [gapFloor_le_iff]
        refine ⟨fun d hd => ?_, fun _ => ?_⟩
        · have := hord ⟨some d⟩ ⟨none⟩ ⟨d, hd, le_rfl⟩
          rwa [hev_some, hev_none] at this
        · have := (h01 ⟨none⟩).1; rwa [hev_none] at this
      have ht_hi : t ≤ x m₀ := by
        have := hord ⟨none⟩ ⟨some m₀⟩ le_rfl
        rwa [hev_none, hev_some] at this
      exact ⟨hx_ord, ht_lo, ht_hi⟩
    · rintro ⟨hx, ht_lo, ht_hi⟩
      have hfl := gapFloor_le_iff.1 ht_lo
      refine ⟨fun a b hab => ?_, fun a => ?_⟩
      · rcases a with ⟨xa⟩; rcases b with ⟨xb⟩
        cases xa with
        | none =>
          cases xb with
          | none => exact False.elim hab
          | some xb =>
            rw [hev_none, hev_some]
            have hle : m₀ ≤ xb := hab
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact ht_hi
            · exact ht_hi.trans (hx.1 _ _ hlt)
        | some xa =>
          cases xb with
          | none =>
            rw [hev_some, hev_none]
            obtain ⟨d, hd, hxd⟩ := hab
            rcases eq_or_lt_of_le hxd with rfl | hlt
            · exact hfl.1 xa hd
            · exact (hx.1 _ _ hlt).trans (hfl.1 d hd)
          | some xb => rw [hev_some, hev_some]; exact hx.1 _ _ hab
      · rcases a with ⟨xa⟩
        cases xa with
        | none =>
          rw [hev_none]
          refine ⟨?_, ht_hi.trans (hx.2 m₀).2⟩
          by_cases hne : E.Nonempty
          · obtain ⟨d, hd⟩ := hne
            exact (hx.2 d).1.trans (hfl.1 d hd)
          · exact hfl.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
        | some q => rw [hev_some]; exact hx.2 q
  have hS : MeasurableSet (e.symm ⁻¹' orderPolytope (AddSlot1 Q m₀ E hE)) :=
    e.symm.measurable measurableSet_orderPolytope
  have hvol_eq : volume (orderPolytope (AddSlot1 Q m₀ E hE)) =
      ∫⁻ x in orderPolytope Q, ENNReal.ofReal (gap m₀ E x) := by
    calc volume (orderPolytope (AddSlot1 Q m₀ E hE))
        = volume (e ⁻¹' (e.symm ⁻¹' orderPolytope (AddSlot1 Q m₀ E hE))) := by
          congr 1; ext v; simp
      _ = volume (e.symm ⁻¹' orderPolytope (AddSlot1 Q m₀ E hE)) := he.measure_preimage_equiv _
      _ = ∫⁻ x : Q → ℝ, volume {t : ℝ | e.symm (x, t) ∈ orderPolytope (AddSlot1 Q m₀ E hE)} := by
          rw [Measure.volume_eq_prod, Measure.prod_apply hS]
          rfl
      _ = ∫⁻ x : Q → ℝ,
            (orderPolytope Q).indicator (fun x => ENNReal.ofReal (gap m₀ E x)) x := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ orderPolytope Q
          · rw [Set.indicator_of_mem hx]
            have hset : {t : ℝ | e.symm (x, t) ∈ orderPolytope (AddSlot1 Q m₀ E hE)} =
                Icc (gapFloor E x) (x m₀) := by
              ext t; simp [hpre (x, t), hx]
            rw [hset, Real.volume_Icc]; rfl
          · rw [Set.indicator_of_notMem hx]
            have hset : {t : ℝ | e.symm (x, t) ∈ orderPolytope (AddSlot1 Q m₀ E hE)} = ∅ := by
              ext t; simp [hpre (x, t), hx]
            rw [hset, measure_empty]
      _ = ∫⁻ x in orderPolytope Q, ENNReal.ofReal (gap m₀ E x) :=
          lintegral_indicator measurableSet_orderPolytope _
  rw [hvol_eq]
  have hint : IntegrableOn (gap m₀ E) (orderPolytope Q) volume :=
    (continuous_gap m₀ E).continuousOn.integrableOn_compact isCompact_orderPolytope
  have hnn : ∀ x ∈ orderPolytope Q, 0 ≤ gap m₀ E x :=
    fun x hx => gap_nonneg (fun d hd => (hE d hd).le) hx
  rw [← integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_orderPolytope hnn)
    hint.aestronglyMeasurable]

/-- Exact linear-extension count formula for `AddSlot1 Q m₀ E hE`. -/
theorem card_linExt_addSlot1 (m₀ : Q) (E : Finset Q) (hE : ∀ d ∈ E, d < m₀) :
    (Nat.card (LinExt (AddSlot1 Q m₀ E hE)) : ℝ) =
      ((Fintype.card Q + 1 : ℕ) : ℝ) * (Nat.card (LinExt Q) : ℝ) * polyExpect (gap m₀ E) := by
  have h1 := volume_orderPolytope_addSlot1 m₀ E hE
  rw [volume_orderPolytope_toReal] at h1
  have hcard : Fintype.card (AddSlot1 Q m₀ E hE) = Fintype.card Q + 1 := by
    rw [Fintype.card_congr (Equiv.mk AddSlot1.val AddSlot1.mk (fun _ => rfl) (fun _ => rfl))]
    simp
  rw [hcard] at h1
  have hfac_pos : (0 : ℝ) < ((Fintype.card Q).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card Q)
  have hfac_rec : ((Fintype.card Q + 1).factorial : ℝ) =
      ((Fintype.card Q + 1 : ℕ) : ℝ) * ((Fintype.card Q).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (Fintype.card Q)
  unfold polyExpect
  rw [← h1, volume_orderPolytope_toReal]
  have hcard_ne : (Nat.card (LinExt Q) : ℝ) ≠ 0 :=
    (by exact_mod_cast card_linExt_pos (α := Q) : (0 : ℝ) < _).ne'
  rw [hfac_rec]
  field_simp [hfac_pos.ne', hcard_ne]

/-- Two-slot ordered extension `Q ∪ {s₁ < s₂}` where `s₁ < s₂ < m₀`, `E₁ < s₁`, and `E₂ < s₂`
(with `E₁ ⊆ E₂` and `∀ d ∈ E₂, d < m₀`). -/
@[ext]
structure AddSlot2 (Q : Type*) [PartialOrder Q] (m₀ : Q) (E₁ E₂ : Finset Q)
    (hsub : E₁ ⊆ E₂) (hE : ∀ d ∈ E₂, d < m₀) where
  val : Fin 2 ⊕ Q

instance [DecidableEq Q] (m₀ : Q) (E₁ E₂ : Finset Q) (hsub : E₁ ⊆ E₂) (hE : ∀ d ∈ E₂, d < m₀) :
    DecidableEq (AddSlot2 Q m₀ E₁ E₂ hsub hE) :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨AddSlot2.ext, congrArg AddSlot2.val⟩

instance (m₀ : Q) (E₁ E₂ : Finset Q) (hsub : E₁ ⊆ E₂) (hE : ∀ d ∈ E₂, d < m₀) :
    Fintype (AddSlot2 Q m₀ E₁ E₂ hsub hE) :=
  Fintype.ofEquiv (Fin 2 ⊕ Q)
    { toFun := AddSlot2.mk, invFun := AddSlot2.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

def addSlot2Lt {m₀ : Q} {E₁ E₂ : Finset Q} {hsub : E₁ ⊆ E₂} {hE : ∀ d ∈ E₂, d < m₀}
    (a b : AddSlot2 Q m₀ E₁ E₂ hsub hE) : Prop :=
  match a.val, b.val with
  | .inr x, .inr y => x < y
  | .inr x, .inl 0 => ∃ d ∈ E₁, x ≤ d
  | .inr x, .inl 1 => ∃ d ∈ E₂, x ≤ d
  | .inl 0, .inl 1 => True
  | .inl _, .inr y => m₀ ≤ y
  | _, _ => False

instance (m₀ : Q) (E₁ E₂ : Finset Q) (hsub : E₁ ⊆ E₂) (hE : ∀ d ∈ E₂, d < m₀) :
    PartialOrder (AddSlot2 Q m₀ E₁ E₂ hsub hE) where
  le a b := a = b ∨ addSlot2Lt a b
  lt a b := addSlot2Lt a b
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1
    · exact hbc
    · rcases hbc with rfl | h2
      · exact Or.inr h1
      · right
        rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
        rcases va with ia | xa <;> rcases vb with ib | xb <;> rcases vc with ic | xc
        · fin_cases ia <;> fin_cases ib <;> fin_cases ic <;> simp [addSlot2Lt] at h1 h2 ⊢
        · fin_cases ia <;> fin_cases ib <;> simp [addSlot2Lt] at h1 h2 ⊢; exact h2
        · fin_cases ia <;> fin_cases ic <;> simp [addSlot2Lt] at h1 h2 ⊢
          · obtain ⟨d, hd, hbd⟩ := h2
            exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt hbd (hE d (hsub hd))))
          · obtain ⟨d, hd, hbd⟩ := h2
            exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt hbd (hE d (hsub hd))))
          · obtain ⟨d, hd, hbd⟩ := h2
            exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt hbd (hE d hd)))
        · fin_cases ia <;> simp [addSlot2Lt] at h1 h2 ⊢ <;> exact h1.trans h2.le
        · fin_cases ib <;> fin_cases ic <;> simp [addSlot2Lt] at h1 h2 ⊢
          obtain ⟨d, hd, hxd⟩ := h1; exact ⟨d, hsub hd, hxd⟩
        · fin_cases ib <;> simp [addSlot2Lt] at h1 h2 ⊢
          · obtain ⟨d, hd, hxd⟩ := h1
            exact lt_of_le_of_lt hxd (lt_of_lt_of_le (hE d (hsub hd)) h2)
          · obtain ⟨d, hd, hxd⟩ := h1
            exact lt_of_le_of_lt hxd (lt_of_lt_of_le (hE d hd) h2)
        · fin_cases ic <;> simp [addSlot2Lt] at h1 h2 ⊢
          · obtain ⟨d, hd, hbd⟩ := h2; exact ⟨d, hd, h1.le.trans hbd⟩
          · obtain ⟨d, hd, hbd⟩ := h2; exact ⟨d, hd, h1.le.trans hbd⟩
        · exact h1.trans h2
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1
    · rfl
    · rcases hba with rfl | h2
      · rfl
      · exfalso
        rcases a with ⟨va⟩; rcases b with ⟨vb⟩
        rcases va with ia | xa <;> rcases vb with ib | xb
        · fin_cases ia <;> fin_cases ib <;> simp [addSlot2Lt] at h1 h2
        · fin_cases ia <;> simp [addSlot2Lt] at h1 h2
          · obtain ⟨d, hd, hbd⟩ := h2
            exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt hbd (hE d (hsub hd))))
          · obtain ⟨d, hd, hbd⟩ := h2
            exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt hbd (hE d hd)))
        · fin_cases ib <;> simp [addSlot2Lt] at h1 h2
          · obtain ⟨d, hd, hxd⟩ := h1
            exact lt_irrefl _ (lt_of_le_of_lt h2 (lt_of_le_of_lt hxd (hE d (hsub hd))))
          · obtain ⟨d, hd, hxd⟩ := h1
            exact lt_irrefl _ (lt_of_le_of_lt h2 (lt_of_le_of_lt hxd (hE d hd)))
        · exact lt_asymm h1 h2
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · rcases b with ⟨vb⟩
        rcases vb with ib | xb
        · fin_cases ib <;> simp [addSlot2Lt] at h
        · exact lt_irrefl _ h
      · rcases a with ⟨va⟩; rcases b with ⟨vb⟩
        rcases va with ia | xa <;> rcases vb with ib | xb
        · fin_cases ia <;> fin_cases ib <;> simp [addSlot2Lt] at h h2
        · fin_cases ia <;> simp [addSlot2Lt] at h h2
          · obtain ⟨d, hd, hbd⟩ := h2
            exact lt_irrefl _ (lt_of_le_of_lt h (lt_of_le_of_lt hbd (hE d (hsub hd))))
          · obtain ⟨d, hd, hbd⟩ := h2
            exact lt_irrefl _ (lt_of_le_of_lt h (lt_of_le_of_lt hbd (hE d hd)))
        · fin_cases ib <;> simp [addSlot2Lt] at h h2
          · obtain ⟨d, hd, hxd⟩ := h
            exact lt_irrefl _ (lt_of_le_of_lt h2 (lt_of_le_of_lt hxd (hE d (hsub hd))))
          · obtain ⟨d, hd, hxd⟩ := h
            exact lt_irrefl _ (lt_of_le_of_lt h2 (lt_of_le_of_lt hxd (hE d hd)))
        · exact lt_asymm h h2
    · rintro ⟨rfl | h, hn⟩
      · exact False.elim (hn (Or.inl rfl))
      · exact h

/-- Exact 2-slot order-polytope volume formula:
`vol(O_{AddSlot2 Q m₀ E₁ E₂ hsub hE}) = ∫_{O_Q} (G_{E₁} * G_{E₂} - G_{E₂}^2 / 2)`. -/
theorem volume_orderPolytope_addSlot2 (m₀ : Q) (E₁ E₂ : Finset Q) (hsub : E₁ ⊆ E₂)
    (hE : ∀ d ∈ E₂, d < m₀) :
    (volume (orderPolytope (AddSlot2 Q m₀ E₁ E₂ hsub hE))).toReal =
      ∫ x in orderPolytope Q, (gap m₀ E₁ x * gap m₀ E₂ x - gap m₀ E₂ x ^ 2 / 2) := by
  classical
  let Q₁ := AddSlot1 Q m₀ E₂ hE
  let E₁' : Finset Q₁ := E₁.image (fun d => ⟨some d⟩)
  have hE₁' : ∀ z ∈ E₁', z < (⟨none⟩ : Q₁) := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨d, hsub hd, le_rfl⟩
  let Q₂ := AddSlot1 Q₁ ⟨none⟩ E₁' hE₁'
  let toA : AddSlot2 Q m₀ E₁ E₂ hsub hE → Q₂ := fun a =>
    match a.val with
    | .inl 0 => ⟨none⟩
    | .inl 1 => ⟨some ⟨none⟩⟩
    | .inr q => ⟨some ⟨some q⟩⟩
  let fromA : Q₂ → AddSlot2 Q m₀ E₁ E₂ hsub hE := fun a =>
    match a.val with
    | none => ⟨.inl 0⟩
    | some ⟨none⟩ => ⟨.inl 1⟩
    | some ⟨some q⟩ => ⟨.inr q⟩
  let e : AddSlot2 Q m₀ E₁ E₂ hsub hE ≃ Q₂ :=
    { toFun := toA, invFun := fromA
      left_inv := fun ⟨v⟩ => by
        rcases v with i | q
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun ⟨v⟩ => by
        rcases v with _ | ⟨w⟩
        · rfl
        · rcases w with _ | q <;> rfl }
  have he_lt : ∀ a b : AddSlot2 Q m₀ E₁ E₂ hsub hE, a < b ↔ e a < e b := by
    intro ⟨va⟩ ⟨vb⟩
    rcases va with ia | xa <;> rcases vb with ib | xb
    · fin_cases ia <;> fin_cases ib
      · change addSlot2Lt _ _ ↔ addSlot1Lt _ _; simp [addSlot2Lt, addSlot1Lt, e, toA]
      · change addSlot2Lt _ _ ↔ addSlot1Lt _ _; simp [addSlot2Lt, addSlot1Lt, e, toA]
      · change addSlot2Lt _ _ ↔ addSlot1Lt _ _
        simp only [addSlot2Lt, addSlot1Lt, e, toA, Equiv.coe_fn_mk, false_iff, not_exists,
          not_and, E₁', Finset.mem_image]
        rintro z ⟨d, _, rfl⟩ hle
        rcases hle with h | h
        · cases h
        · exact lt_irrefl _ (lt_of_le_of_lt (show m₀ ≤ d from h) (hE d (hsub ‹_›)))
      · change addSlot2Lt _ _ ↔ addSlot1Lt _ _; simp [addSlot2Lt, addSlot1Lt, e, toA]
    · fin_cases ia
      · change (m₀ ≤ xb) ↔ ((⟨none⟩ : Q₁) ≤ ⟨some xb⟩)
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h); cases h; exact h
      · change (m₀ ≤ xb) ↔ ((⟨none⟩ : Q₁) < ⟨some xb⟩); rfl
    · fin_cases ib
      · change (∃ d ∈ E₁, xa ≤ d) ↔ (∃ z ∈ E₁', (⟨some xa⟩ : Q₁) ≤ z)
        constructor
        · rintro ⟨d, hd, hxd⟩
          refine ⟨⟨some d⟩, Finset.mem_image_of_mem _ hd, ?_⟩
          rcases eq_or_lt_of_le hxd with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr hlt
        · rintro ⟨z, hz, hle⟩
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
          rcases hle with h | h
          · cases h; exact ⟨xa, hd, le_rfl⟩
          · exact ⟨d, hd, (show xa < d from h).le⟩
      · change (∃ d ∈ E₂, xa ≤ d) ↔ ((⟨some xa⟩ : Q₁) < ⟨none⟩); rfl
    · change (xa < xb) ↔ ((⟨some xa⟩ : Q₁) < ⟨some xb⟩); rfl
  let me := MeasurableEquiv.piCongrLeft (fun _ : Q₂ => ℝ) e
  have hme : MeasurePreserving me volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Q₂ => ℝ) e
  have hme_app : ∀ (v : AddSlot2 Q m₀ E₁ E₂ hsub hE → ℝ) (a : AddSlot2 Q m₀ E₁ E₂ hsub hE),
      me v (e a) = v a := fun v a => by
    simp [me, MeasurableEquiv.coe_piCongrLeft]
  have hpre : me ⁻¹' orderPolytope Q₂ = orderPolytope (AddSlot2 Q m₀ E₁ E₂ hsub hE) := by
    ext v; simp only [Set.mem_preimage, orderPolytope, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun a b hab => ?_, fun a => ?_⟩
      · have := h1 (e a) (e b) ((he_lt a b).1 hab)
        rwa [hme_app, hme_app] at this
      · have := h2 (e a); rwa [hme_app] at this
    · rintro ⟨h1, h2⟩
      refine ⟨fun a b hab => ?_, fun a => ?_⟩
      · obtain ⟨a', rfl⟩ := e.surjective a
        obtain ⟨b', rfl⟩ := e.surjective b
        rw [hme_app, hme_app]
        exact h1 a' b' ((he_lt a' b').2 hab)
      · obtain ⟨a', rfl⟩ := e.surjective a
        rw [hme_app]; exact h2 a'
  have hvol_iso : (volume (orderPolytope (AddSlot2 Q m₀ E₁ E₂ hsub hE))).toReal =
      ∫ y in orderPolytope Q₁, gap ⟨none⟩ E₁' y := by
    rw [← hpre, hme.measure_preimage_equiv]
    exact volume_orderPolytope_addSlot1 ⟨none⟩ E₁' hE₁'
  rw [hvol_iso]
  let eOpt : Q₁ ≃ Option Q :=
    { toFun := AddSlot1.val, invFun := AddSlot1.mk,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let me1 : (Q₁ → ℝ) ≃ᵐ (Q → ℝ) × ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ : Option Q => ℝ) eOpt).trans
      (MeasurableEquiv.piOptionEquivProd (fun _ => ℝ))
  have hme1 : MeasurePreserving me1 volume volume :=
    (measurePreserving_piOptionEquivProd Q).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Option Q => ℝ) eOpt)
  have hgap_eq : ∀ p : (Q → ℝ) × ℝ, gap ⟨none⟩ E₁' (me1.symm p) = p.2 - gapFloor E₁ p.1 := by
    intro ⟨x, t⟩
    have hnone : me1.symm (x, t) ⟨none⟩ = t := piOptionEquivProd_symm_none x t
    have hsome : ∀ q : Q, me1.symm (x, t) ⟨some q⟩ = x q := piOptionEquivProd_symm_some x t
    unfold gap gapFloor
    rw [hnone]
    by_cases hne : E₁.Nonempty
    · have hne' : E₁'.Nonempty := hne.image _
      simp only [hne, hne', ↓reduceDIte]
      congr 1
      rw [Finset.sup'_image]
      refine Finset.sup'_congr hne rfl fun d _ => hsome d
    · have hne' : ¬ E₁'.Nonempty := fun h => hne (Finset.image_nonempty.1 h)
      simp only [hne, hne', ↓reduceDIte]
  have hpre1 : ∀ p : (Q → ℝ) × ℝ,
      me1.symm p ∈ orderPolytope Q₁ ↔
        p.1 ∈ orderPolytope Q ∧ p.2 ∈ Icc (gapFloor E₂ p.1) (p.1 m₀) := by
    intro ⟨x, t⟩
    have hnone : me1.symm (x, t) ⟨none⟩ = t := piOptionEquivProd_symm_none x t
    have hsome : ∀ q : Q, me1.symm (x, t) ⟨some q⟩ = x q := piOptionEquivProd_symm_some x t
    constructor
    · rintro ⟨hord, h01⟩
      have hx : x ∈ orderPolytope Q :=
        ⟨fun u v huv => by simpa [hsome] using hord ⟨some u⟩ ⟨some v⟩ huv,
         fun u => by simpa [hsome] using h01 ⟨some u⟩⟩
      have hlo : gapFloor E₂ x ≤ t := by
        rw [gapFloor_le_iff]
        exact ⟨fun d hd => by simpa [hsome, hnone] using hord ⟨some d⟩ ⟨none⟩ ⟨d, hd, le_rfl⟩,
               fun _ => by simpa [hnone] using (h01 ⟨none⟩).1⟩
      have hhi : t ≤ x m₀ := by simpa [hnone, hsome] using hord ⟨none⟩ ⟨some m₀⟩ le_rfl
      exact ⟨hx, hlo, hhi⟩
    · rintro ⟨hx, hlo, hhi⟩
      have hfl := gapFloor_le_iff.1 hlo
      refine ⟨fun a b hab => ?_, fun a => ?_⟩
      · rcases a with ⟨xa⟩; rcases b with ⟨xb⟩
        cases xa with
        | none =>
          cases xb with
          | none => exact False.elim hab
          | some xb =>
            rw [hnone, hsome]
            have hle : m₀ ≤ xb := hab
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact hhi
            · exact hhi.trans (hx.1 _ _ hlt)
        | some xa =>
          cases xb with
          | none =>
            rw [hsome, hnone]
            obtain ⟨d, hd, hxd⟩ := hab
            rcases eq_or_lt_of_le hxd with rfl | hlt
            · exact hfl.1 xa hd
            · exact (hx.1 _ _ hlt).trans (hfl.1 d hd)
          | some xb => rw [hsome, hsome]; exact hx.1 _ _ hab
      · rcases a with ⟨xa⟩
        cases xa with
        | none =>
          rw [hnone]
          refine ⟨?_, hhi.trans (hx.2 m₀).2⟩
          by_cases hne : E₂.Nonempty
          · obtain ⟨d, hd⟩ := hne; exact (hx.2 d).1.trans (hfl.1 d hd)
          · exact hfl.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
        | some q => rw [hsome]; exact hx.2 q
  let F : (Q → ℝ) × ℝ → ℝ :=
    (me1.symm ⁻¹' orderPolytope Q₁).indicator fun p => gap ⟨none⟩ E₁' (me1.symm p)
  have hchg : ∫ y in orderPolytope Q₁, gap ⟨none⟩ E₁' y = ∫ p : (Q → ℝ) × ℝ, F p := by
    rw [← integral_indicator measurableSet_orderPolytope, ← hme1.symm.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : me1.symm p ∈ orderPolytope Q₁ <;> simp [F, hp]
  rw [hchg]
  have hF_int : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have h1 : Integrable ((orderPolytope Q₁).indicator (gap ⟨none⟩ E₁')) volume :=
      ((continuous_gap ⟨none⟩ E₁').continuousOn.integrableOn_compact
        isCompact_orderPolytope).integrable_indicator measurableSet_orderPolytope
    have h2 := hme1.symm.integrable_comp_of_integrable h1
    refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : me1.symm p ∈ orderPolytope Q₁ <;> simp [F, hp]
  rw [Measure.volume_eq_prod, integral_prod _ hF_int]
  rw [← integral_indicator measurableSet_orderPolytope]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ orderPolytope Q
  · rw [Set.indicator_of_mem hx]
    have ha_le : gapFloor E₂ x ≤ x m₀ := by
      have h0 := gap_nonneg (fun d hd => (hE d hd).le) hx
      unfold gap at h0; linarith
    have hinner : (∫ t : ℝ, F (x, t)) =
        ∫ t in Icc (gapFloor E₂ x) (x m₀), (t - gapFloor E₁ x) := by
      rw [← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Icc (gapFloor E₂ x) (x m₀)
      · have hp : me1.symm (x, t) ∈ orderPolytope Q₁ := (hpre1 (x, t)).2 ⟨hx, ht⟩
        simp [F, hp, ht, hgap_eq]
      · have hp : me1.symm (x, t) ∉ orderPolytope Q₁ := fun h => ht ((hpre1 (x, t)).1 h).2
        simp [F, hp, ht]
    dsimp only
    rw [hinner, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha_le,
      intervalIntegral.integral_sub (f := fun t => t) (g := fun _ => gapFloor E₁ x)
        (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    unfold gap
    ring
  · rw [Set.indicator_of_notMem hx]
    have hzero : ∀ t : ℝ, F (x, t) = 0 := fun t => by
      have hp : me1.symm (x, t) ∉ orderPolytope Q₁ := fun h => hx ((hpre1 (x, t)).1 h).1
      simp [F, hp]
    simp [hzero]

/-- Exact linear-extension count formula for `AddSlot2 Q m₀ E₁ E₂ hsub hE`. -/
theorem card_linExt_addSlot2 (m₀ : Q) (E₁ E₂ : Finset Q) (hsub : E₁ ⊆ E₂)
    (hE : ∀ d ∈ E₂, d < m₀) :
    (Nat.card (LinExt (AddSlot2 Q m₀ E₁ E₂ hsub hE)) : ℝ) =
      ((Fintype.card Q + 2 : ℕ) : ℝ) * ((Fintype.card Q + 1 : ℕ) : ℝ) *
        (Nat.card (LinExt Q) : ℝ) *
        polyExpect (fun x => gap m₀ E₁ x * gap m₀ E₂ x - gap m₀ E₂ x ^ 2 / 2) := by
  have h1 := volume_orderPolytope_addSlot2 m₀ E₁ E₂ hsub hE
  rw [volume_orderPolytope_toReal] at h1
  have hcard : Fintype.card (AddSlot2 Q m₀ E₁ E₂ hsub hE) = Fintype.card Q + 2 := by
    rw [Fintype.card_congr (Equiv.mk AddSlot2.val AddSlot2.mk (fun _ => rfl) (fun _ => rfl))]
    simp [add_comm]
  rw [hcard] at h1
  have hfac_pos : (0 : ℝ) < ((Fintype.card Q).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card Q)
  have hfac_rec : ((Fintype.card Q + 2).factorial : ℝ) =
      ((Fintype.card Q + 2 : ℕ) : ℝ) * ((Fintype.card Q + 1 : ℕ) : ℝ) *
        ((Fintype.card Q).factorial : ℝ) := by
    have : (Fintype.card Q + 2).factorial =
        (Fintype.card Q + 2) * (Fintype.card Q + 1) * (Fintype.card Q).factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    exact_mod_cast this
  unfold polyExpect
  rw [← h1, volume_orderPolytope_toReal]
  have hcard_ne : (Nat.card (LinExt Q) : ℝ) ≠ 0 :=
    (by exact_mod_cast card_linExt_pos (α := Q) : (0 : ℝ) < _).ne'
  rw [hfac_rec]
  field_simp [hfac_pos.ne', hcard_ne]

end SlotExtensions

section PrekopaLogConcavity

variable {Q : Type*} [PartialOrder Q] [Fintype Q]

/-- Survival function `S_E(t) = P_Q[t ≤ gap m₀ E]`. -/
noncomputable def gapSurvival (m₀ : Q) (E : Finset Q) (t : ℝ) : ℝ :=
  polyProb (Q := Q) {x : Q → ℝ | t ≤ gap m₀ E x}

theorem gapSurvival_nonneg (m₀ : Q) (E : Finset Q) (t : ℝ) :
    0 ≤ gapSurvival m₀ E t := polyProb_nonneg _

theorem gapSurvival_le_one (m₀ : Q) (E : Finset Q) (t : ℝ) :
    gapSurvival m₀ E t ≤ 1 := polyProb_le_one _

theorem gapSurvival_antitone (m₀ : Q) (E : Finset Q) :
    Antitone (gapSurvival m₀ E) :=
  fun _ _ hab => polyProb_mono fun _ hx => hab.trans hx

theorem gapSurvival_zero (m₀ : Q) (E : Finset Q) (hE : ∀ d ∈ E, d ≤ m₀) :
    gapSurvival m₀ E 0 = 1 := by
  unfold gapSurvival polyProb
  have hsub : orderPolytope Q ∩ {x : Q → ℝ | (0 : ℝ) ≤ gap m₀ E x} = orderPolytope Q :=
    Set.inter_eq_left.2 fun x hx => gap_nonneg hE hx
  rw [hsub, div_self volume_orderPolytope_toReal_pos.ne']

theorem gapSurvival_eq_zero_of_one_lt (m₀ : Q) (E : Finset Q) {t : ℝ} (ht : 1 < t) :
    gapSurvival m₀ E t = 0 := by
  unfold gapSurvival polyProb
  have hemp : orderPolytope Q ∩ {x : Q → ℝ | t ≤ gap m₀ E x} = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_and, not_le]
    intro hx; exact lt_of_le_of_lt (gap_le_one hx) ht
  rw [hemp, measure_empty]; simp

/-- **Prékopa Log-Concavity of Marked-Gap Survival**: for every `t₁, t₂ : ℝ` and `θ ∈ (0, 1)`,
`S_E(t₁)^(1 - θ) * S_E(t₂)^θ ≤ S_E((1 - θ) t₁ + θ t₂)`. -/
theorem gapSurvival_logConcave (m₀ : Q) (E : Finset Q) {t₁ t₂ θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    gapSurvival m₀ E t₁ ^ (1 - θ) * gapSurvival m₀ E t₂ ^ θ ≤
      gapSurvival m₀ E ((1 - θ) * t₁ + θ * t₂) := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let me := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card Q) => ℝ) e
  have hme : MeasurePreserving me volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card Q) => ℝ) e
  have hme_cont : Continuous me := by
    have hme_eq : (me : (Q → ℝ) → (Fin (Fintype.card Q) → ℝ)) = fun a i => a (e.symm i) := by
      funext a i; simp [me, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hme_eq]; exact continuous_pi fun i => continuous_apply (e.symm i)
  let K (t : ℝ) : Set (Q → ℝ) := orderPolytope Q ∩ {x | t ≤ gap m₀ E x}
  let K' (t : ℝ) : Set (Fin (Fintype.card Q) → ℝ) := me '' K t
  have hK_cpt : ∀ t, IsCompact (K t) := fun t =>
    isCompact_orderPolytope.inter_right
      (isClosed_le continuous_const (continuous_gap m₀ E))
  have hK'_cpt : ∀ t, IsCompact (K' t) := fun t => (hK_cpt t).image hme_cont
  have hvol_K : ∀ t, volume (K' t) = volume (K t) := fun t => by
    have hpre : me ⁻¹' K' t = K t := me.preimage_image (K t)
    rw [← hpre, hme.measure_preimage_equiv]
  have hconv : ∀ x ∈ K' t₁, ∀ y ∈ K' t₂, (1 - θ) • x + θ • y ∈ K' ((1 - θ) * t₁ + θ * t₂) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    refine ⟨(1 - θ) • x + θ • y, ?_, ?_⟩
    · refine ⟨convex_orderPolytope hx.1 hy.1 (by linarith) hθ0.le (by ring), ?_⟩
      change (1 - θ) * t₁ + θ * t₂ ≤ gap m₀ E ((1 - θ) • x + θ • y)
      rw [le_gap_iff]
      have hx' := le_gap_iff.1 hx.2
      have hy' := le_gap_iff.1 hy.2
      refine ⟨fun d hd => ?_, fun he => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx'.1 d hd, hy'.1 d hd]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx'.2 he, hy'.2 he]
    · funext i
      simp [me, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hbm := brunnMinkowski_mul (hK'_cpt t₁) (hK'_cpt t₂)
    (hK'_cpt ((1 - θ) * t₁ + θ * t₂)).measurableSet hθ0 hθ1 hconv
  rw [hvol_K, hvol_K, hvol_K] at hbm
  have hK_ne_top : ∀ t, volume (K t) ≠ ∞ := fun t =>
    ne_top_of_le_ne_top volume_orderPolytope_ne_top (measure_mono Set.inter_subset_left)
  have hbm_real : (volume (K t₁)).toReal ^ (1 - θ) * (volume (K t₂)).toReal ^ θ ≤
      (volume (K ((1 - θ) * t₁ + θ * t₂))).toReal := by
    have h1 := ENNReal.toReal_mono (hK_ne_top _) hbm
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h1
  unfold gapSurvival polyProb
  have hVpos : 0 < (volume (orderPolytope Q)).toReal := volume_orderPolytope_toReal_pos
  have hV_pow : (volume (orderPolytope Q)).toReal ^ (1 - θ) *
      (volume (orderPolytope Q)).toReal ^ θ = (volume (orderPolytope Q)).toReal := by
    rw [← Real.rpow_add hVpos]; simp
  rw [Real.div_rpow ENNReal.toReal_nonneg hVpos.le,
    Real.div_rpow ENNReal.toReal_nonneg hVpos.le, div_mul_div_comm, hV_pow]
  exact div_le_div_of_nonneg_right hbm_real hVpos.le

end PrekopaLogConcavity

section GridFKGAndAssociation

variable {Q : Type*} [PartialOrder Q] [Fintype Q]

/-- Monotone grid points `x : Q → Fin (N + 1)` with `∀ u < v, x u ≤ x v`. -/
private def isGridMono (N : ℕ) (x : Q → Fin (N + 1)) : Prop :=
  ∀ u v : Q, u < v → x u ≤ x v

omit [Fintype Q] in
private lemma isGridMono_inf {N : ℕ} {x y : Q → Fin (N + 1)}
    (hx : isGridMono N x) (hy : isGridMono N y) : isGridMono N (x ⊓ y) :=
  fun u v huv => le_inf (inf_le_left.trans (hx u v huv)) (inf_le_right.trans (hy u v huv))

omit [Fintype Q] in
private lemma isGridMono_sup {N : ℕ} {x y : Q → Fin (N + 1)}
    (hx : isGridMono N x) (hy : isGridMono N y) : isGridMono N (x ⊔ y) :=
  fun u v huv => sup_le ((hx u v huv).trans le_sup_left) ((hy u v huv).trans le_sup_right)

/-- Discrete gap-threshold event: `∀ d ∈ E, (x d).val + c ≤ (x m₀).val` (and `c ≤ (x m₀).val` if
`E = ∅`). -/
private def gridGapGe {N : ℕ} (m₀ : Q) (E : Finset Q) (c : ℕ) (x : Q → Fin (N + 1)) : Prop :=
  (∀ d ∈ E, (x d).val + c ≤ (x m₀).val) ∧ (E = ∅ → c ≤ (x m₀).val)

/-- Scalar Chebyshev inequality for nonnegative nondecreasing functions (`k + 1` factors). -/
private lemma chebyshev_fin_prod {ι : Type*} [Fintype ι] [LinearOrder ι]
    (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∀ {k : ℕ} (f : Fin (k + 1) → ι → ℝ),
      (∀ i a, 0 ≤ f i a) → (∀ i, Monotone (f i)) →
      (∏ i : Fin (k + 1), ∑ a : ι, w a * f i a) ≤
        (∑ a : ι, w a) ^ k * ∑ a : ι, w a * ∏ i : Fin (k + 1), f i a := by
  intro k
  induction k with
  | zero =>
    intro f _ _
    simp
  | succ k' ih =>
    intro f hf_nn hf_mono
    let g (a : ι) : ℝ := ∏ i : Fin (k' + 1), f i.succ a
    have hg_nn : ∀ a, 0 ≤ g a := fun a => Finset.prod_nonneg fun i _ => hf_nn i.succ a
    have hg_mono : Monotone g := fun a b hab =>
      Finset.prod_le_prod₀ (fun i _ => hf_nn i.succ a) (fun i _ => hf_mono i.succ hab)
    have h2 : (∑ a : ι, w a * f 0 a) * (∑ a : ι, w a * g a) ≤
        (∑ a : ι, w a) * (∑ a : ι, w a * (f 0 a * g a)) := by
      have hdiff : 0 ≤ ∑ a : ι, ∑ b : ι,
          w a * w b * (f 0 a - f 0 b) * (g a - g b) := by
        refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
        have hww : 0 ≤ w a * w b := mul_nonneg (hw a) (hw b)
        rcases le_total a b with hab | hba
        · have h1 : f 0 a - f 0 b ≤ 0 := sub_nonpos.2 (hf_mono 0 hab)
          have h2 : g a - g b ≤ 0 := sub_nonpos.2 (hg_mono hab)
          have hmul : 0 ≤ (f 0 a - f 0 b) * (g a - g b) := mul_nonneg_of_nonpos_of_nonpos h1 h2
          rw [mul_assoc]; exact mul_nonneg hww hmul
        · have h1 : 0 ≤ f 0 a - f 0 b := sub_nonneg.2 (hf_mono 0 hba)
          have h2 : 0 ≤ g a - g b := sub_nonneg.2 (hg_mono hba)
          have hmul : 0 ≤ (f 0 a - f 0 b) * (g a - g b) := mul_nonneg h1 h2
          rw [mul_assoc]; exact mul_nonneg hww hmul
      have hexpand : (∑ a : ι, ∑ b : ι, w a * w b * (f 0 a - f 0 b) * (g a - g b)) =
          2 * ((∑ a : ι, w a) * (∑ a : ι, w a * (f 0 a * g a)) -
            (∑ a : ι, w a * f 0 a) * (∑ a : ι, w a * g a)) := by
        have hterm : ∀ a b : ι,
            w a * w b * (f 0 a - f 0 b) * (g a - g b) =
            (w a * (w b * (f 0 b * g b)) + (w a * (f 0 a * g a)) * w b) -
            ((w a * f 0 a) * (w b * g b) + (w a * g a) * (w b * f 0 b)) := fun a b => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    have hih := ih (fun i => f i.succ) (fun i => hf_nn i.succ) (fun i => hf_mono i.succ)
    rw [Fin.prod_univ_succ]
    have h0_nn : 0 ≤ ∑ a : ι, w a * f 0 a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (hf_nn 0 a)
    have hW_nn : 0 ≤ (∑ a : ι, w a) ^ k' := pow_nonneg (Finset.sum_nonneg fun a _ => hw a) _
    calc (∑ a : ι, w a * f 0 a) * ∏ i : Fin (k' + 1), ∑ a : ι, w a * f i.succ a
        ≤ (∑ a : ι, w a * f 0 a) * ((∑ a : ι, w a) ^ k' * ∑ a : ι, w a * g a) :=
          mul_le_mul_of_nonneg_left hih h0_nn
      _ = (∑ a : ι, w a) ^ k' * ((∑ a : ι, w a * f 0 a) * (∑ a : ι, w a * g a)) := by ring
      _ ≤ (∑ a : ι, w a) ^ k' * ((∑ a : ι, w a) * ∑ a : ι, w a * (f 0 a * g a)) :=
          mul_le_mul_of_nonneg_left h2 hW_nn
      _ = (∑ a : ι, w a) ^ (k' + 1) * ∑ a : ι, w a * ∏ i : Fin (k' + 2), f i a := by
          have hS : (∑ a : ι, w a * (f 0 a * g a)) =
              ∑ a : ι, w a * ∏ i : Fin (k' + 2), f i a :=
            Finset.sum_congr rfl fun a _ => by rw [Fin.prod_univ_succ]
          rw [hS]; ring

/-- **Discrete Grid Joint Tail Association** via `FourFunctions.fkg` (at fixed mark `x m₀ = a`),
shift-`FourFunctions.holley` (monotonicity of conditional survival in `a`), and scalar Chebyshev. -/
private theorem grid_joint_tail_assoc {N k : ℕ} (m₀ : Q)
    (E : Fin (k + 1) → Finset Q) (c : Fin (k + 1) → ℕ) :
    (∏ i : Fin (k + 1),
        (Nat.card {x : Q → Fin (N + 1) // isGridMono N x ∧ gridGapGe m₀ (E i) (c i) x} : ℝ)) ≤
      (Nat.card {x : Q → Fin (N + 1) // isGridMono N x} : ℝ) ^ k *
        (Nat.card {x : Q → Fin (N + 1) //
          isGridMono N x ∧ ∀ i, gridGapGe m₀ (E i) (c i) x} : ℝ) := by
  classical
  let Ω : Finset (Q → Fin (N + 1)) := Finset.univ.filter (isGridMono N)
  have hcard_Ω : Nat.card {x : Q → Fin (N + 1) // isGridMono N x} = Ω.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_i : ∀ i : Fin (k + 1),
      Nat.card {x : Q → Fin (N + 1) // isGridMono N x ∧ gridGapGe m₀ (E i) (c i) x} =
        (Ω.filter (gridGapGe m₀ (E i) (c i))).card := fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext x; simp [Ω, Finset.mem_filter]
  have hcard_all :
      Nat.card {x : Q → Fin (N + 1) // isGridMono N x ∧ ∀ i, gridGapGe m₀ (E i) (c i) x} =
        (Ω.filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext x; simp [Ω, Finset.mem_filter]
  simp only [hcard_Ω, hcard_i, hcard_all]
  let Ωa (a : Fin (N + 1)) : Finset (Q → Fin (N + 1)) := Ω.filter fun x => x m₀ = a
  let w (a : Fin (N + 1)) : ℝ := ((Ωa a).card : ℝ)
  let p (i : Fin (k + 1)) (a : Fin (N + 1)) : ℝ :=
    if (Ωa a).card = 0 then 0
    else (((Ωa a).filter (gridGapGe m₀ (E i) (c i))).card : ℝ) / ((Ωa a).card : ℝ)
  let pAll (a : Fin (N + 1)) : ℝ :=
    if (Ωa a).card = 0 then 0
    else (((Ωa a).filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x).card : ℝ) / ((Ωa a).card : ℝ)
  have hw_nn : ∀ a, 0 ≤ w a := fun a => Nat.cast_nonneg _
  have hw_sum : (∑ a : Fin (N + 1), w a) = (Ω.card : ℝ) := by
    have hnat : (∑ a : Fin (N + 1), (Ωa a).card) = Ω.card := by
      have := Finset.sum_card_fiberwise_eq_card_filter (s := Ω)
        (t := (Finset.univ : Finset (Fin (N + 1)))) (g := fun x => x m₀)
      simpa [Ωa] using this
    dsimp only [w]; exact_mod_cast hnat
  have hcond_fkg : ∀ a : Fin (N + 1), (∏ i : Fin (k + 1), p i a) ≤ pAll a := by
    intro a
    by_cases h0 : (Ωa a).card = 0
    · rw [Fin.prod_univ_succ]; simp [p, pAll, h0]
    · have hcard_pos : (0 : ℝ) < ((Ωa a).card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      let μ : (Q → Fin (N + 1))ᵒᵈ → ℝ := fun x =>
        if OrderDual.ofDual x ∈ Ωa a then 1 else 0
      have hμ_nn : 0 ≤ μ := fun x => by dsimp only [μ]; split_ifs <;> norm_num
      have hμ_log : ∀ x y : (Q → Fin (N + 1))ᵒᵈ, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y) := by
        intro x y; dsimp only [μ]
        by_cases hx : OrderDual.ofDual x ∈ Ωa a
        · by_cases hy : OrderDual.ofDual y ∈ Ωa a
          · have hx' : isGridMono N (OrderDual.ofDual x) ∧ OrderDual.ofDual x m₀ = a := by
              simpa only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and] using hx
            have hy' : isGridMono N (OrderDual.ofDual y) ∧ OrderDual.ofDual y m₀ = a := by
              simpa only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and] using hy
            have hinf : OrderDual.ofDual x ⊔ OrderDual.ofDual y ∈ Ωa a := by
              simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨isGridMono_sup hx'.1 hy'.1, by
                change max (OrderDual.ofDual x m₀) (OrderDual.ofDual y m₀) = a
                rw [hx'.2, hy'.2, max_self]⟩
            have hsup : OrderDual.ofDual x ⊓ OrderDual.ofDual y ∈ Ωa a := by
              simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨isGridMono_inf hx'.1 hy'.1, by
                change min (OrderDual.ofDual x m₀) (OrderDual.ofDual y m₀) = a
                rw [hx'.2, hy'.2, min_self]⟩
            simp [hx, hy, hinf, hsup]
          · simp only [hx, hy, ↓reduceIte, mul_zero]
            split_ifs <;> norm_num
        · simp only [hx, ↓reduceIte, zero_mul]
          split_ifs <;> norm_num
      let ind (i : Fin (k + 1)) : (Q → Fin (N + 1))ᵒᵈ → ℝ := fun x =>
        if (∀ d ∈ E i, (OrderDual.ofDual x d).val + c i ≤ a.val) ∧
           (E i = ∅ → c i ≤ a.val) then 1 else 0
      have hind_nn : ∀ i, 0 ≤ ind i := fun i x => by dsimp only [ind]; split_ifs <;> norm_num
      have hind_mono : ∀ i, Monotone (ind i) := by
        intro i x y hxy
        have hle : OrderDual.ofDual y ≤ OrderDual.ofDual x := hxy
        dsimp only [ind]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          refine ⟨fun d hd => ?_, h1.2⟩
          have hdl : (OrderDual.ofDual y d).val ≤ (OrderDual.ofDual x d).val := hle d
          have := h1.1 d hd; omega
        · norm_num
        · exact le_rfl
      have hμ_sum : (∑ x : (Q → Fin (N + 1))ᵒᵈ, μ x) = ((Ωa a).card : ℝ) := by
        have heq : (∑ x : (Q → Fin (N + 1))ᵒᵈ, μ x) =
            ∑ x : Q → Fin (N + 1), if x ∈ Ωa a then (1 : ℝ) else 0 :=
          Fintype.sum_equiv OrderDual.ofDual _ _ fun _ => rfl
        rw [heq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hind_sum : ∀ i, (∑ x : (Q → Fin (N + 1))ᵒᵈ, μ x * ind i x) =
          (((Ωa a).filter (gridGapGe m₀ (E i) (c i))).card : ℝ) := by
        intro i
        have heq : (∑ x : (Q → Fin (N + 1))ᵒᵈ, μ x * ind i x) =
            ∑ x : Q → Fin (N + 1),
              if x ∈ (Ωa a).filter (gridGapGe m₀ (E i) (c i)) then (1 : ℝ) else 0 := by
          refine Fintype.sum_equiv OrderDual.ofDual _ _ fun x => ?_
          dsimp only [μ, ind]
          by_cases hx : OrderDual.ofDual x ∈ Ωa a
          · have hxm : OrderDual.ofDual x m₀ = a := (Finset.mem_filter.1 hx).2
            simp only [hx, Finset.mem_filter, gridGapGe, hxm, true_and, ↓reduceIte, one_mul]
          · simp [hx]
        rw [heq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      -- Induct on `k` using `fkg`!
      have hprod_fkg : ∀ (r : ℕ) (g : Fin r → (Q → Fin (N + 1))ᵒᵈ → ℝ),
          (∀ j, 0 ≤ g j) → (∀ j, Monotone (g j)) →
          (∏ j : Fin r, (∑ x, μ x * g j x) / (∑ x, μ x)) ≤
            (∑ x, μ x * ∏ j : Fin r, g j x) / (∑ x, μ x) := by
        intro r
        induction r with
        | zero =>
          intro g _ _
          simp [div_self (hμ_sum.symm ▸ hcard_pos.ne')]
        | succ r ih =>
          intro g hg_nn hg_mono
          rw [Fin.prod_univ_succ]
          let prodTail : (Q → Fin (N + 1))ᵒᵈ → ℝ := fun x => ∏ j : Fin r, g j.succ x
          have hpt_nn : 0 ≤ prodTail := fun x =>
            Finset.prod_nonneg fun j _ => hg_nn j.succ x
          have hpt_mono : Monotone prodTail := fun x y hxy =>
            Finset.prod_le_prod₀ (fun j _ => hg_nn j.succ x) (fun j _ => hg_mono j.succ hxy)
          have hih := ih (fun j => g j.succ) (fun j => hg_nn j.succ) (fun j => hg_mono j.succ)
          have hZpos : 0 < ∑ x : (Q → Fin (N + 1))ᵒᵈ, μ x := hμ_sum.symm ▸ hcard_pos
          have hf0_nn : 0 ≤ (∑ x, μ x * g 0 x) / (∑ x, μ x) :=
            div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hμ_nn x) (hg_nn 0 x)) hZpos.le
          have h2 := fkg (g 0) prodTail μ hμ_nn (hg_nn 0) hpt_nn (hg_mono 0) hpt_mono hμ_log
          have h2div : ((∑ x, μ x * g 0 x) / (∑ x, μ x)) *
              ((∑ x, μ x * prodTail x) / (∑ x, μ x)) ≤
              (∑ x, μ x * (g 0 x * prodTail x)) / (∑ x, μ x) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZpos hZpos) hZpos]
            nlinarith
          calc ((∑ x, μ x * g 0 x) / (∑ x, μ x)) *
                ∏ j : Fin r, (∑ x, μ x * g j.succ x) / (∑ x, μ x)
              ≤ ((∑ x, μ x * g 0 x) / (∑ x, μ x)) *
                ((∑ x, μ x * prodTail x) / (∑ x, μ x)) :=
                mul_le_mul_of_nonneg_left hih hf0_nn
            _ ≤ (∑ x, μ x * (g 0 x * prodTail x)) / (∑ x, μ x) := h2div
            _ = (∑ x, μ x * ∏ j : Fin (r + 1), g j x) / (∑ x, μ x) := by
                congr 1; refine Finset.sum_congr rfl fun x _ => ?_
                rw [Fin.prod_univ_succ]
      have hres := hprod_fkg (k + 1) ind hind_nn hind_mono
      have hprod_ind : (∑ x : (Q → Fin (N + 1))ᵒᵈ, μ x * ∏ i : Fin (k + 1), ind i x) =
          (((Ωa a).filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x).card : ℝ) := by
        have heq : (∑ x : (Q → Fin (N + 1))ᵒᵈ, μ x * ∏ i : Fin (k + 1), ind i x) =
            ∑ x : Q → Fin (N + 1),
              if x ∈ (Ωa a).filter (fun x => ∀ i, gridGapGe m₀ (E i) (c i) x)
              then (1 : ℝ) else 0 := by
          refine Fintype.sum_equiv OrderDual.ofDual _ _ fun x => ?_
          dsimp only [μ, ind]
          by_cases hx : OrderDual.ofDual x ∈ Ωa a
          · have hxm : OrderDual.ofDual x m₀ = a := (Finset.mem_filter.1 hx).2
            simp only [hx, ↓reduceIte, one_mul]
            have hiff : (OrderDual.ofDual x ∈ (Ωa a).filter fun x =>
                  ∀ i, gridGapGe m₀ (E i) (c i) x) ↔
                ∀ i : Fin (k + 1),
                  (∀ d ∈ E i, (OrderDual.ofDual x d).val + c i ≤ a.val) ∧
                    (E i = ∅ → c i ≤ a.val) := by
              rw [Finset.mem_filter]
              exact ⟨fun h i => by simpa only [gridGapGe, hxm] using h.2 i,
                     fun h => ⟨hx, fun i => by simpa only [gridGapGe, hxm] using h i⟩⟩
            by_cases hall : ∀ i : Fin (k + 1),
                (∀ d ∈ E i, (OrderDual.ofDual x d).val + c i ≤ a.val) ∧
                  (E i = ∅ → c i ≤ a.val)
            · have hm : OrderDual.ofDual x ∈ (Ωa a).filter fun x =>
                  ∀ i, gridGapGe m₀ (E i) (c i) x := hiff.2 hall
              simp only [hm, ↓reduceIte]
              refine Finset.prod_eq_one fun i _ => ?_
              rw [ite_eq_left_iff]; exact fun hn => False.elim (hn (hall i))
            · have hm : OrderDual.ofDual x ∉ (Ωa a).filter fun x =>
                  ∀ i, gridGapGe m₀ (E i) (c i) x := fun h => hall (hiff.1 h)
              simp only [hm, ↓reduceIte]
              push Not at hall
              obtain ⟨i₀, hi₀⟩ := hall
              refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
              split_ifs with h
              · exact absurd (h.2 (hi₀ h.1).1) (not_le.2 (hi₀ h.1).2)
              · rfl
          · simp [hx]
        rw [heq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp only [p, pAll, h0, ↓reduceIte]
      rw [← hμ_sum, ← hprod_ind]
      simpa only [hind_sum] using hres
  -- Step 2: Shift-Holley monotonicity: `a ↦ p i a` is MONOTONE on `{a | Ωa a ≠ ∅}` (and actually
  -- EVERY `a : Fin (N + 1)` has `Ωa a` nonempty, because constant `fun _ => a` is in `Ωa a`!)
  have hΩa_pos : ∀ a : Fin (N + 1), 0 < (Ωa a).card := by
    intro a
    refine Finset.card_pos.2 ⟨fun _ => a, ?_⟩
    simp [Ωa, Ω, isGridMono]
  have hp_mono : ∀ i : Fin (k + 1), Monotone (p i) := by
    intro i a b hab
    by_cases hE_empty : E i = ∅
    · have hp_empty : ∀ x : Fin (N + 1), p i x = if c i ≤ x.val then 1 else 0 := by
        intro x
        have hne : (Ωa x).card ≠ 0 := (hΩa_pos x).ne'
        have hpos : (0 : ℝ) < ((Ωa x).card : ℝ) := by exact_mod_cast hΩa_pos x
        simp only [p, hne, ↓reduceIte]
        by_cases hcx : c i ≤ x.val
        · have heq : (Ωa x).filter (gridGapGe m₀ (E i) (c i)) = Ωa x := by
            ext z; simp only [Finset.mem_filter, gridGapGe, hE_empty, Finset.notMem_empty,
              IsEmpty.forall_iff, true_implies, and_iff_left_iff_imp]
            intro hz
            dsimp only [Ωa] at hz
            have hzm : z m₀ = x := (Finset.mem_filter.1 hz).2
            rw [hzm]; exact ⟨fun _ => trivial, hcx⟩
          rw [heq, div_self hpos.ne']; simp [hcx]
        · have heq : (Ωa x).filter (gridGapGe m₀ (E i) (c i)) = ∅ := by
            ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hz hgg
            dsimp only [Ωa] at hz
            have hzm : z m₀ = x := (Finset.mem_filter.1 hz).2
            exact hcx (hzm ▸ hgg.2 hE_empty)
          rw [heq, Finset.card_empty, Nat.cast_zero, zero_div]; simp [hcx]
      rw [hp_empty a, hp_empty b]
      have hle : a.val ≤ b.val := hab
      split_ifs <;> first | (norm_num; done) | omega
    have hΔ : a.val ≤ b.val := hab
    let Δ : ℕ := b.val - a.val
    let M : ℕ := N + Δ
    let lowSet (z : Q → Fin (M + 1)) : Prop :=
      isGridMono M z ∧ (z m₀).val = b.val ∧ ∀ u, (z u).val ≤ N
    let highSet (z : Q → Fin (M + 1)) : Prop :=
      isGridMono M z ∧ (z m₀).val = b.val ∧ ∀ u, Δ ≤ (z u).val
    let Za : ℝ := ((Ωa a).card : ℝ)
    let Zb : ℝ := ((Ωa b).card : ℝ)
    have hZa_pos : 0 < Za := by dsimp only [Za]; exact_mod_cast hΩa_pos a
    have hZb_pos : 0 < Zb := by dsimp only [Zb]; exact_mod_cast hΩa_pos b
    let f : (Q → Fin (M + 1)) → ℝ := fun z => if lowSet z then Za else 0
    let g : (Q → Fin (M + 1)) → ℝ := fun z => if highSet z then Zb else 0
    have hf_nn : 0 ≤ f := fun z => by dsimp only [f]; split_ifs; exact hZa_pos.le; exact le_rfl
    have hg_nn : 0 ≤ g := fun z => by dsimp only [g]; split_ifs; exact hZb_pos.le; exact le_rfl
    let embLow (x : Q → Fin (N + 1)) : Q → Fin (M + 1) :=
      fun u => ⟨(x u).val, by have := (x u).isLt; dsimp only [M]; omega⟩
    let embHigh (x : Q → Fin (N + 1)) : Q → Fin (M + 1) :=
      fun u => ⟨(x u).val + Δ, by have := (x u).isLt; dsimp only [M]; omega⟩
    have hsum_f : (∑ z : Q → Fin (M + 1), f z) = Zb * Za := by
      have hcard : (Finset.univ.filter lowSet).card = (Ωa b).card := by
        symm
        refine Finset.card_bij (fun x _ => embLow x) ?_ ?_ ?_
        · intro x hx
          simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro u v huv; exact Fin.le_def.2 (hx.1 u v huv)
          · simp [embLow, hx.2]
          · intro u; have := (x u).isLt; dsimp only [embLow]; omega
        · intro x _ y _ h; funext u; exact Fin.ext (congrArg (fun z => (z u).val) h)
        · intro z hz
          obtain ⟨hzm, hzb, hzn⟩ := (Finset.mem_filter.1 hz).2
          let x : Q → Fin (N + 1) := fun u => ⟨(z u).val, by have := hzn u; omega⟩
          refine ⟨x, ?_, ?_⟩
          · simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun u v huv => Fin.le_def.2 (hzm u v huv), Fin.ext hzb⟩
          · funext u; exact Fin.ext rfl
      calc (∑ z : Q → Fin (M + 1), f z)
          = ((Finset.univ.filter lowSet).card : ℝ) * Za := by
            dsimp only [f]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ = Zb * Za := by rw [hcard]
    have hsum_g : (∑ z : Q → Fin (M + 1), g z) = Zb * Za := by
      have hcard : (Finset.univ.filter highSet).card = (Ωa a).card := by
        symm
        refine Finset.card_bij (fun x _ => embHigh x) ?_ ?_ ?_
        · intro x hx
          simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · intro u v huv
            have : (x u).val ≤ (x v).val := hx.1 u v huv
            exact Fin.le_def.2 (by dsimp only [embHigh]; omega)
          · dsimp only [embHigh, Δ]; rw [hx.2]; omega
          · intro u; dsimp only [embHigh]; omega
        · intro x _ y _ h; funext u
          have := congrArg (fun z => (z u).val) h; dsimp only [embHigh] at this
          exact Fin.ext (by omega)
        · intro z hz
          obtain ⟨hzm, hzb, hzd⟩ := (Finset.mem_filter.1 hz).2
          let x : Q → Fin (N + 1) := fun u =>
            ⟨(z u).val - Δ, by have := (z u).isLt; dsimp only [M] at *; omega⟩
          refine ⟨x, ?_, ?_⟩
          · simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun u v huv => ?_, ?_⟩
            · have : (z u).val ≤ (z v).val := hzm u v huv
              exact Fin.le_def.2 (by dsimp only [x]; omega)
            · exact Fin.ext (by dsimp only [x, Δ]; omega)
          · funext u; exact Fin.ext (by dsimp only [embHigh, x]; have := hzd u; omega)
      calc (∑ z : Q → Fin (M + 1), g z)
          = ((Finset.univ.filter highSet).card : ℝ) * Zb := by
            dsimp only [g]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ = Zb * Za := by rw [hcard]; ring
    have hhol_cond : ∀ x y : Q → Fin (M + 1), f x * g y ≤ f (x ⊓ y) * g (x ⊔ y) := by
      intro x y; dsimp only [f, g]
      by_cases hx : lowSet x
      · by_cases hy : highSet y
        · have hinf : lowSet (x ⊓ y) := by
            refine ⟨isGridMono_inf hx.1 hy.1, ?_, fun u => ?_⟩
            · change min (x m₀).val (y m₀).val = b.val; rw [hx.2.1, hy.2.1, min_self]
            · change min (x u).val (y u).val ≤ N; exact (min_le_left _ _).trans (hx.2.2 u)
          have hsup : highSet (x ⊔ y) := by
            refine ⟨isGridMono_sup hx.1 hy.1, ?_, fun u => ?_⟩
            · change max (x m₀).val (y m₀).val = b.val; rw [hx.2.1, hy.2.1, max_self]
            · change Δ ≤ max (x u).val (y u).val; exact (hy.2.2 u).trans (le_max_right _ _)
          simp [hx, hy, hinf, hsup]
        · simp only [hx, hy, ↓reduceIte, mul_zero]; split_ifs <;> positivity
      · simp only [hx, ↓reduceIte, zero_mul]; split_ifs <;> positivity
    let bad : (Q → Fin (M + 1)) → ℝ := fun z =>
      if ∀ d ∈ E i, (z d).val + c i ≤ b.val then 0 else 1
    have hbad_nn : 0 ≤ bad := fun z => by dsimp only [bad]; split_ifs <;> norm_num
    have hbad_mono : Monotone bad := by
      intro x y hxy; dsimp only [bad]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
      · rename_i h1 h2
        exfalso; apply h1; intro d hd
        have hdl : (x d).val ≤ (y d).val := hxy d
        have := h2 d hd; omega
      · exact le_rfl
    have hhol := holley f g bad hbad_nn hf_nn hg_nn hbad_mono (hsum_f.trans hsum_g.symm) hhol_cond
    have hsum_bad_f : (∑ z, bad z * f z) =
        Za * (Zb - (((Ωa b).filter (gridGapGe m₀ (E i) (c i))).card : ℝ)) := by
      have hcard : (Finset.univ.filter fun z => lowSet z ∧ bad z = 1).card =
          ((Ωa b).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x).card := by
        symm
        refine Finset.card_bij (fun x _ => embLow x) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxΩ, hnot⟩ := Finset.mem_filter.1 hx
          simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and] at hxΩ
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨fun u v huv => Fin.le_def.2 (hxΩ.1 u v huv), by simp [embLow, hxΩ.2],
             fun u => by have := (x u).isLt; dsimp only [embLow]; omega⟩, ?_⟩
          dsimp only [bad, embLow]
          have hnot' : ¬ ∀ d ∈ E i, (x d).val + c i ≤ b.val := fun hall =>
            hnot ⟨by simpa [hxΩ.2] using hall, fun h => False.elim (hE_empty h)⟩
          simp [hnot']
        · intro x _ y _ h; funext u; exact Fin.ext (congrArg (fun z => (z u).val) h)
        · intro z hz
          obtain ⟨⟨hzm, hzb, hzn⟩, hbad1⟩ := (Finset.mem_filter.1 hz).2
          let x : Q → Fin (N + 1) := fun u => ⟨(z u).val, by have := hzn u; omega⟩
          have hxΩ : x ∈ Ωa b := by
            simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun u v huv => Fin.le_def.2 (hzm u v huv), Fin.ext hzb⟩
          refine ⟨x, Finset.mem_filter.2 ⟨hxΩ, ?_⟩, by funext u; exact Fin.ext rfl⟩
          intro hgood; dsimp only [bad] at hbad1
          have hgood' : ∀ d ∈ E i, (z d).val + c i ≤ b.val := by
            simpa [gridGapGe, x, hzb] using hgood.1
          split_ifs at hbad1
          norm_num at hbad1
      have hcompl : ((Ωa b).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x).card +
          ((Ωa b).filter (gridGapGe m₀ (E i) (c i))).card = (Ωa b).card := by
        have hunion : ((Ωa b).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x) ∪
            ((Ωa b).filter (gridGapGe m₀ (E i) (c i))) = Ωa b := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hd : Disjoint ((Ωa b).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x)
            ((Ωa b).filter (gridGapGe m₀ (E i) (c i))) :=
          Finset.disjoint_filter.2 fun _ _ h1 h2 => h1 h2
        rw [← Finset.card_union_of_disjoint hd, hunion]
      have hterm : ∀ z, bad z * f z = if lowSet z ∧ bad z = 1 then Za else 0 := by
        intro z; dsimp only [bad, f]
        by_cases h1 : ∀ d ∈ E i, (z d).val + c i ≤ b.val
        · have hnot : ¬ ∃ d ∈ E i, b.val < (z d).val + c i := by push Not; exact h1
          simp [hnot]
        · by_cases h2 : lowSet z <;> simp [h1, h2]
      have hsum_eq : (∑ z, bad z * f z) =
          (((Ωa b).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x).card : ℝ) * Za := by
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hcard]
      have hcompl_r : (((Ωa b).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x).card : ℝ) +
          (((Ωa b).filter (gridGapGe m₀ (E i) (c i))).card : ℝ) = Zb := by
        dsimp only [Zb]; exact_mod_cast hcompl
      rw [hsum_eq]; nlinarith
    have hsum_bad_g : (∑ z, bad z * g z) =
        Zb * (Za - (((Ωa a).filter (gridGapGe m₀ (E i) (c i))).card : ℝ)) := by
      have hcard : (Finset.univ.filter fun z => highSet z ∧ bad z = 1).card =
          ((Ωa a).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x).card := by
        symm
        refine Finset.card_bij (fun x _ => embHigh x) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxΩ, hnot⟩ := Finset.mem_filter.1 hx
          simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and] at hxΩ
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨fun u v huv => Fin.le_def.2 (by have : (x u).val ≤ (x v).val := hxΩ.1 u v huv
                                             dsimp only [embHigh]; omega),
             by dsimp only [embHigh, Δ]; rw [hxΩ.2]; omega,
             fun u => by dsimp only [embHigh]; omega⟩, ?_⟩
          dsimp only [bad, embHigh]
          have hnot' : ¬ ∀ d ∈ E i, (x d).val + Δ + c i ≤ b.val := fun hall => by
            apply hnot
            refine ⟨fun d hd => ?_, fun h => False.elim (hE_empty h)⟩
            have := hall d hd; rw [hxΩ.2]; dsimp only [Δ] at this; omega
          simp [hnot']
        · intro x _ y _ h; funext u
          have := congrArg (fun z => (z u).val) h; dsimp only [embHigh] at this
          exact Fin.ext (by omega)
        · intro z hz
          obtain ⟨⟨hzm, hzb, hzd⟩, hbad1⟩ := (Finset.mem_filter.1 hz).2
          let x : Q → Fin (N + 1) := fun u =>
            ⟨(z u).val - Δ, by have := (z u).isLt; dsimp only [M] at *; omega⟩
          have hxΩ : x ∈ Ωa a := by
            simp only [Ωa, Ω, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun u v huv => Fin.le_def.2 (by
              have : (z u).val ≤ (z v).val := hzm u v huv
              dsimp only [x]; omega),
              Fin.ext (by dsimp only [x, Δ]; omega)⟩
          refine ⟨x, Finset.mem_filter.2 ⟨hxΩ, ?_⟩,
            by funext u; exact Fin.ext (by dsimp only [embHigh, x]; have := hzd u; omega)⟩
          intro hgood; dsimp only [bad] at hbad1
          have hgood' : ∀ d ∈ E i, (z d).val + c i ≤ b.val := by
            intro d hd
            have h1 := hgood.1 d hd
            have h2 := hzd d
            dsimp only [x, Δ] at h1 h2; omega
          split_ifs at hbad1
          norm_num at hbad1
      have hcompl : ((Ωa a).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x).card +
          ((Ωa a).filter (gridGapGe m₀ (E i) (c i))).card = (Ωa a).card := by
        have hunion : ((Ωa a).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x) ∪
            ((Ωa a).filter (gridGapGe m₀ (E i) (c i))) = Ωa a := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have hd : Disjoint ((Ωa a).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x)
            ((Ωa a).filter (gridGapGe m₀ (E i) (c i))) :=
          Finset.disjoint_filter.2 fun _ _ h1 h2 => h1 h2
        rw [← Finset.card_union_of_disjoint hd, hunion]
      have hterm : ∀ z, bad z * g z = if highSet z ∧ bad z = 1 then Zb else 0 := by
        intro z; dsimp only [bad, g]
        by_cases h1 : ∀ d ∈ E i, (z d).val + c i ≤ b.val
        · have hnot : ¬ ∃ d ∈ E i, b.val < (z d).val + c i := by push Not; exact h1
          simp [hnot]
        · by_cases h2 : highSet z <;> simp [h1, h2]
      have hsum_eq : (∑ z, bad z * g z) =
          (((Ωa a).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x).card : ℝ) * Zb := by
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hcard]
      have hcompl_r : (((Ωa a).filter fun x => ¬ gridGapGe m₀ (E i) (c i) x).card : ℝ) +
          (((Ωa a).filter (gridGapGe m₀ (E i) (c i))).card : ℝ) = Za := by
        dsimp only [Za]; exact_mod_cast hcompl
      rw [hsum_eq]; nlinarith
    rw [hsum_bad_f, hsum_bad_g] at hhol
    have hna : (Ωa a).card ≠ 0 := (hΩa_pos a).ne'
    have hnb : (Ωa b).card ≠ 0 := (hΩa_pos b).ne'
    simp only [p, hna, hnb, ↓reduceIte]
    rw [div_le_div_iff₀ hZa_pos hZb_pos]
    dsimp only [Za, Zb] at hhol; linarith
  -- Step 3: Combine conditional FKG + shift-Holley monotonicity via scalar Chebyshev in `a`!
  have hp_nn : ∀ i a, 0 ≤ p i a := fun i a => by
    dsimp only [p]; split_ifs <;> positivity
  have hcheb := chebyshev_fin_prod w hw_nn p hp_nn hp_mono
  have hlhs : ∀ i : Fin (k + 1), (∑ a : Fin (N + 1), w a * p i a) =
      ((Ω.filter (gridGapGe m₀ (E i) (c i))).card : ℝ) := by
    intro i
    have hterm : ∀ a : Fin (N + 1), w a * p i a =
        (((Ωa a).filter (gridGapGe m₀ (E i) (c i))).card : ℝ) := by
      intro a
      have hne : (Ωa a).card ≠ 0 := (hΩa_pos a).ne'
      have hpos : (0 : ℝ) < ((Ωa a).card : ℝ) := by exact_mod_cast hΩa_pos a
      simp only [w, p, hne, ↓reduceIte]
      exact mul_div_cancel₀ _ hpos.ne'
    simp_rw [hterm]
    have hnat : (∑ a : Fin (N + 1), ((Ωa a).filter (gridGapGe m₀ (E i) (c i))).card) =
        (Ω.filter (gridGapGe m₀ (E i) (c i))).card := by
      have := Finset.sum_card_fiberwise_eq_card_filter
        (s := Ω.filter (gridGapGe m₀ (E i) (c i)))
        (t := (Finset.univ : Finset (Fin (N + 1)))) (g := fun x => x m₀)
      have hcongr : ∀ a : Fin (N + 1),
          ((Ω.filter (gridGapGe m₀ (E i) (c i))).filter fun x => x m₀ = a) =
            (Ωa a).filter (gridGapGe m₀ (E i) (c i)) := fun a => by
        ext x; simp only [Ωa, Finset.mem_filter]; tauto
      simpa only [hcongr, Finset.mem_univ, Finset.filter_true] using this
    exact_mod_cast hnat
  have hrhs : (∑ a : Fin (N + 1), w a * ∏ i : Fin (k + 1), p i a) ≤
      ((Ω.filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x).card : ℝ) := by
    calc (∑ a : Fin (N + 1), w a * ∏ i : Fin (k + 1), p i a)
        ≤ ∑ a : Fin (N + 1), w a * pAll a :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcond_fkg a) (hw_nn a)
      _ = ((Ω.filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x).card : ℝ) := by
          have hterm : ∀ a : Fin (N + 1), w a * pAll a =
              (((Ωa a).filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x).card : ℝ) := by
            intro a
            have hne : (Ωa a).card ≠ 0 := (hΩa_pos a).ne'
            have hpos : (0 : ℝ) < ((Ωa a).card : ℝ) := by exact_mod_cast hΩa_pos a
            simp only [w, pAll, hne, ↓reduceIte]
            exact mul_div_cancel₀ _ hpos.ne'
          simp_rw [hterm]
          have hnat : (∑ a : Fin (N + 1),
              ((Ωa a).filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x).card) =
              (Ω.filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x).card := by
            have := Finset.sum_card_fiberwise_eq_card_filter
              (s := Ω.filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x)
              (t := (Finset.univ : Finset (Fin (N + 1)))) (g := fun x => x m₀)
            have hcongr : ∀ a : Fin (N + 1),
                ((Ω.filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x).filter fun x => x m₀ = a) =
                  (Ωa a).filter fun x => ∀ i, gridGapGe m₀ (E i) (c i) x := fun a => by
              ext x; simp only [Ωa, Finset.mem_filter]; tauto
            simpa only [hcongr, Finset.mem_univ, Finset.filter_true] using this
          exact_mod_cast hnat
  simp only [hlhs, hw_sum] at hcheb
  exact hcheb.trans (mul_le_mul_of_nonneg_left hrhs (pow_nonneg (Nat.cast_nonneg _) _))

omit [PartialOrder Q] in
/-- Single-coordinate hyperplane `{v : Q → ℝ | v u = c}` has Lebesgue measure `0`. -/
private lemma volume_coord_eq_zero [DecidableEq Q] (u : Q) (c : ℝ) :
    volume {v : Q → ℝ | v u = c} = 0 := by
  let f : (Q → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Q => ℝ) u
  let A : AffineSubspace ℝ (Q → ℝ) := AffineSubspace.mk' (Pi.single u c) (LinearMap.ker f)
  have hmem : ∀ v : Q → ℝ, v ∈ A ↔ v u - c = 0 := by
    intro v; rw [AffineSubspace.mem_mk', LinearMap.mem_ker]; simp [f]
  have hsub : {v : Q → ℝ | v u = c} ⊆ A := by
    intro v hv; rw [Set.mem_ofPred_eq] at hv; show v ∈ A; rw [hmem]; linarith
  have hA : A ≠ ⊤ := by
    intro htop
    have h1 : (Pi.single u (c + 1) : Q → ℝ) ∈ A := htop ▸ AffineSubspace.mem_top ℝ (Q → ℝ) _
    rw [hmem] at h1; simp at h1
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume A hA)

/-- **Grid-to-Lebesgue Riemann-sum convergence** for finite gap-threshold intersections in
`orderPolytope Q`: as `N → ∞`, the normalized grid count converges to the Lebesgue volume. -/
private theorem tendsto_gridEvent_volume {k : ℕ} (m₀ : Q)
    (E : Fin k → Finset Q) (hE : ∀ i, ∀ d ∈ E i, d < m₀) (t : Fin k → ℝ) :
    Filter.Tendsto
      (fun N : ℕ =>
        ((Nat.card {x : Q → Fin (N + 1) //
            isGridMono N x ∧ ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x} : ℝ) /
          ((N : ℝ) ^ Fintype.card Q)))
      Filter.atTop
      (nhds (volume (orderPolytope Q ∩ {v : Q → ℝ | ∀ i, t i ≤ gap m₀ (E i) v})).toReal) := by
  classical
  let d := Fintype.card Q
  let P : Set (Q → ℝ) := orderPolytope Q ∩ {v : Q → ℝ | ∀ i, t i ≤ gap m₀ (E i) v}
  let Thick (δ : ℝ) : Set (Q → ℝ) :=
    {v : Q → ℝ | (∀ u, v u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u w, u < w → v u ≤ v w + δ) ∧
      (∀ i, ∀ a ∈ E i, t i - δ ≤ v m₀ - v a) ∧
      (∀ i, E i = ∅ → t i - δ ≤ v m₀)}
  let Inner (δ : ℝ) : Set (Q → ℝ) :=
    {v : Q → ℝ | (∀ u, v u ∈ Ioo (0 : ℝ) 1) ∧
      (∀ u w, u < w → v u + δ ≤ v w) ∧
      (∀ i, ∀ a ∈ E i, t i + δ ≤ v m₀ - v a) ∧
      (∀ i, E i = ∅ → t i + δ ≤ v m₀)}
  let StrictP : Set (Q → ℝ) :=
    {v : Q → ℝ | (∀ u, v u ∈ Ioo (0 : ℝ) 1) ∧
      (∀ u w, u < w → v u < v w) ∧
      (∀ i, ∀ a ∈ E i, t i < v m₀ - v a) ∧
      (∀ i, E i = ∅ → t i < v m₀)}
  -- 1. `⋂_{N ≥ 1} Thick (1 / N) = P`:
  have hThick_inter : (⋂ N : ℕ, Thick (1 / ((N + 1 : ℕ) : ℝ))) = P := by
    ext v; simp only [Set.mem_iInter, Thick, P, Set.mem_inter_iff, orderPolytope, Set.mem_ofPred_eq,
      le_gap_iff]
    constructor
    · intro h
      have h01 : ∀ u, v u ∈ Icc (0 : ℝ) 1 := (h 0).1
      refine ⟨⟨fun u w huw => ?_, h01⟩, fun i => ⟨fun a ha => ?_, fun he => ?_⟩⟩
      · exact le_of_forall_pos_le_add fun ε hε => by
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          have h1 := (h N).2.1 u w huw
          push_cast at h1; linarith
      · exact le_of_forall_pos_le_add fun ε hε => by
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          have h1 := (h N).2.2.1 i a ha
          push_cast at h1; linarith
      · exact le_of_forall_pos_le_add fun ε hε => by
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          have h1 := (h N).2.2.2 i he
          push_cast at h1; linarith
    · rintro ⟨⟨hord, h01⟩, hgap⟩ N
      have hpos : (0 : ℝ) < 1 / ((N + 1 : ℕ) : ℝ) := by positivity
      exact ⟨h01, fun u w huw => by linarith [hord u w huw],
        fun i a ha => by linarith [(hgap i).1 a ha],
        fun i he => by linarith [(hgap i).2 he]⟩
  -- 2. `⋃_{N ≥ 1} Inner (2 / N) = StrictP`:
  have hInner_union : (⋃ N : ℕ, Inner (2 / ((N + 1 : ℕ) : ℝ))) = StrictP := by
    ext v; simp only [Set.mem_iUnion, Inner, StrictP, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨N, h01, hord, hg1, hg2⟩
      have hpos : (0 : ℝ) < 2 / ((N + 1 : ℕ) : ℝ) := by positivity
      exact ⟨h01, fun u w huw => by linarith [hord u w huw],
        fun i a ha => by linarith [hg1 i a ha],
        fun i he => by linarith [hg2 i he]⟩
    · rintro ⟨h01, hord, hg1, hg2⟩
      -- Finite positive minimum slack!
      let S1 : Finset ℝ :=
        (Finset.univ.filter fun p : Q × Q => p.1 < p.2).image fun p => v p.2 - v p.1
      let S2 : Finset ℝ :=
        (Finset.univ.biUnion fun i : Fin k => (E i).image fun a => (v m₀ - v a) - t i)
      let S3 : Finset ℝ :=
        (Finset.univ.filter fun i : Fin k => E i = ∅).image fun i => v m₀ - t i
      let Sall : Finset ℝ := insert 1 (S1 ∪ S2 ∪ S3)
      have hSall_ne : Sall.Nonempty := Finset.insert_nonempty _ _
      let δ := Sall.min' hSall_ne
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_min'_iff]
        intro r hr
        simp only [Sall, Finset.mem_insert, Finset.mem_union] at hr
        rcases hr with rfl | ((h1 | h2) | h3)
        · norm_num
        · obtain ⟨⟨u, w⟩, hp, rfl⟩ := Finset.mem_image.1 h1
          linarith [hord u w (Finset.mem_filter.1 hp).2]
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h2
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
          linarith [hg1 i a ha]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h3
          linarith [hg2 i (Finset.mem_filter.1 hi).2]
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by linarith)
      have h2lt : 2 / ((N + 1 : ℕ) : ℝ) < δ := by
        push_cast
        have h2eq : 2 / ((N : ℝ) + 1) = 2 * (1 / ((N : ℝ) + 1)) := by ring
        linarith
      refine ⟨N, h01, fun u w huw => ?_, fun i a ha => ?_, fun i he => ?_⟩
      · have hmem : v w - v u ∈ Sall := Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨(u, w), Finset.mem_filter.2 ⟨Finset.mem_univ _, huw⟩, rfl⟩)))
        have hle : δ ≤ v w - v u := Finset.min'_le _ _ hmem
        linarith
      · have hmem : (v m₀ - v a) - t i ∈ Sall := Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨a, ha, rfl⟩⟩)))
        have hle : δ ≤ (v m₀ - v a) - t i := Finset.min'_le _ _ hmem
        linarith
      · have hmem : v m₀ - t i ∈ Sall := Finset.mem_insert_of_mem
          (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩))
        have hle : δ ≤ v m₀ - t i := Finset.min'_le _ _ hmem
        linarith
  -- 3. `volume StrictP = volume P` (boundary lies in finitely many proper affine hyperplanes!):
  have hStrict_vol : volume StrictP = volume P := by
    have hsub : StrictP ⊆ P := by
      intro v hv
      refine ⟨⟨fun u w huw => (hv.2.1 u w huw).le,
               fun u => ⟨(hv.1 u).1.le, (hv.1 u).2.le⟩⟩,
              fun i => le_gap_iff.2 ⟨fun a ha => (hv.2.2.1 i a ha).le,
                                     fun he => (hv.2.2.2 i he).le⟩⟩
    have hdiff_null : volume (P \ StrictP) = 0 := by
      let B : Set (Q → ℝ) :=
        (⋃ u : Q, {v | v u = 0}) ∪ (⋃ u : Q, {v | v u = 1}) ∪
        (⋃ u : Q, ⋃ w : Q, ⋃ (_ : u < w), {v | v u = v w + 0}) ∪
        (⋃ i : Fin k, ⋃ a ∈ E i, {v | v m₀ = v a + t i}) ∪
        (⋃ i : Fin k, {v | v m₀ = t i})
      have hsubB : P \ StrictP ⊆ B := by
        rintro v ⟨⟨⟨hord, h01⟩, hgap⟩, hnot⟩
        dsimp only [StrictP, Set.mem_ofPred_eq] at hnot
        by_cases h1 : ∀ u, v u ∈ Ioo (0 : ℝ) 1
        · by_cases h2 : ∀ u w, u < w → v u < v w
          · by_cases h3 : ∀ i, ∀ a ∈ E i, t i < v m₀ - v a
            · have h4 : ¬ ∀ i, E i = ∅ → t i < v m₀ := fun h4 => hnot ⟨h1, h2, h3, h4⟩
              push Not at h4
              obtain ⟨i, he, hle⟩ := h4
              have hge := (le_gap_iff.1 (hgap i)).2 he
              exact Or.inr (Set.mem_iUnion.2 ⟨i, show v m₀ = t i by linarith⟩)
            · push Not at h3
              obtain ⟨i, a, ha, hle⟩ := h3
              have hge := (le_gap_iff.1 (hgap i)).1 a ha
              exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2
                ⟨a, ha, show v m₀ = v a + t i by linarith⟩⟩))
          · push Not at h2
            obtain ⟨u, w, huw, hle⟩ := h2
            have hge := hord u w huw
            exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2
              ⟨w, Set.mem_iUnion.2 ⟨huw, show v u = v w + 0 by linarith⟩⟩⟩)))
        · push Not at h1
          obtain ⟨u, hu⟩ := h1
          have ⟨hlo, hhi⟩ := h01 u
          rcases eq_or_lt_of_le hlo with h0 | h0
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨u, h0.symm⟩))))
          · rcases eq_or_lt_of_le hhi with h1' | h1'
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨u, h1'⟩))))
            · exact False.elim (hu ⟨h0, h1'⟩)
      have hB_null : volume B = 0 := by
        refine measure_mono_null Set.Subset.rfl ?_
        simp only [B]
        refine measure_union_null (measure_union_null (measure_union_null
          (measure_union_null ?_ ?_) ?_) ?_) ?_
        · exact measure_iUnion_null fun u => volume_coord_eq_zero u 0
        · exact measure_iUnion_null fun u => volume_coord_eq_zero u 1
        · exact measure_iUnion_null fun u => measure_iUnion_null fun w =>
            measure_iUnion_null fun huw => volume_eq_add_eq_zero huw.ne 0
        · exact measure_iUnion_null fun i => measure_iUnion_null fun a =>
            measure_iUnion_null fun ha => volume_eq_add_eq_zero (hE i a ha).ne' (t i)
        · exact measure_iUnion_null fun i => volume_coord_eq_zero m₀ (t i)
      exact measure_mono_null hsubB hB_null
    apply le_antisymm (measure_mono hsub)
    calc volume P ≤ volume (StrictP ∪ (P \ StrictP)) := measure_mono (fun v hv => by
            by_cases hs : v ∈ StrictP; exact Or.inl hs; exact Or.inr ⟨hv, hs⟩)
      _ ≤ volume StrictP + volume (P \ StrictP) := measure_union_le _ _
      _ = volume StrictP := by rw [hdiff_null, add_zero]
  -- 4. Compare normalized grid counts with `volume (Inner (2/N))` and `volume (Thick (1/N))`:
  let G (N : ℕ) : Finset (Q → Fin (N + 1)) :=
    Finset.univ.filter fun x => isGridMono N x ∧ ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x
  let Gint (N : ℕ) : Finset (Q → Fin N) :=
    Finset.univ.filter fun x =>
      (fun u => (⟨(x u).val, Nat.lt_succ_of_lt (x u).isLt⟩ : Fin (N + 1))) ∈ G N
  let cube (N : ℕ) (x : Q → Fin N) : Set (Q → ℝ) :=
    Set.pi Set.univ fun u => Ico (((x u).val : ℝ) / N) ((((x u).val : ℝ) + 1) / N)
  have hcube_vol : ∀ {N : ℕ}, 0 < N → ∀ x : Q → Fin N,
      volume (cube N x) = ENNReal.ofReal ((1 : ℝ) / (N : ℝ) ^ d) := by
    intro N hN x
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [volume_pi_pi]
    have h1 : ∀ u : Q, volume (Ico (((x u).val : ℝ) / N) ((((x u).val : ℝ) + 1) / N)) =
        ENNReal.ofReal (1 / (N : ℝ)) := by
      intro u; rw [Real.volume_Ico]; congr 1; field_simp [hNpos.ne']; ring
    rw [Finset.prod_congr rfl fun u _ => h1 u, Finset.prod_const, Finset.card_univ,
      ← ENNReal.ofReal_pow (by positivity), one_div_pow]
  have hcube_disj : ∀ {N : ℕ}, 0 < N →
      Pairwise (Function.onFun Disjoint (cube N)) := by
    intro N hN x y hne
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [Function.onFun, Set.disjoint_left]
    intro v hx hy
    apply hne; funext u
    have hxu := hx u (Set.mem_univ u); have hyu := hy u (Set.mem_univ u)
    have h1 : ((x u).val : ℝ) < ((y u).val : ℝ) + 1 := by
      have : ((x u).val : ℝ) / N < (((y u).val : ℝ) + 1) / N := lt_of_le_of_lt hxu.1 hyu.2
      exact (div_lt_div_iff_of_pos_right hNpos).1 this
    have h2 : ((y u).val : ℝ) < ((x u).val : ℝ) + 1 := by
      have : ((y u).val : ℝ) / N < (((x u).val : ℝ) + 1) / N := lt_of_le_of_lt hyu.1 hxu.2
      exact (div_lt_div_iff_of_pos_right hNpos).1 this
    have h1n : (x u).val < (y u).val + 1 := by exact_mod_cast h1
    have h2n : (y u).val < (x u).val + 1 := by exact_mod_cast h2
    exact Fin.ext (by omega)
  have hGint_vol : ∀ {N : ℕ}, 0 < N →
      (volume (⋃ x ∈ Gint N, cube N x)).toReal = ((Gint N).card : ℝ) / (N : ℝ) ^ d := by
    intro N hN
    have hmeas : ∀ x : Q → Fin N, MeasurableSet (cube N x) := fun x =>
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    rw [measure_biUnion_finset (fun x _ y _ hxy => hcube_disj hN hxy) (fun x _ => hmeas x)]
    rw [Finset.sum_congr rfl fun x _ => hcube_vol hN x, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
      mul_one_div]
  -- Lower bound for `N ≥ 1`: `volume (Inner (2 / N)) ≤ (Gint N).card / N^d ≤ (G N).card / N^d`:
  have hlow_bound : ∀ N : ℕ, 0 < N →
      (volume (Inner (2 / (N : ℝ)))).toReal ≤ ((G N).card : ℝ) / (N : ℝ) ^ d := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hsub : Inner (2 / (N : ℝ)) ⊆ ⋃ x ∈ Gint N, cube N x := by
      intro v ⟨h01, hord, hg1, hg2⟩
      let x : Q → Fin N := fun u =>
        ⟨Nat.floor (N * v u), by
          have h1 : N * v u < (N : ℝ) := by nlinarith [(h01 u).2]
          exact (Nat.floor_lt (mul_nonneg hNpos.le (h01 u).1.le)).2 h1⟩
      have hv_cube : v ∈ cube N x := by
        intro u _
        have hnn : 0 ≤ (N : ℝ) * v u := mul_nonneg hNpos.le (h01 u).1.le
        have hlo : ((x u).val : ℝ) ≤ (N : ℝ) * v u := Nat.floor_le hnn
        have hhi : (N : ℝ) * v u < ((x u).val : ℝ) + 1 := Nat.lt_floor_add_one _
        exact ⟨(div_le_iff₀ hNpos).2 (by linarith), (lt_div_iff₀ hNpos).2 (by linarith)⟩
      have hx_mem : x ∈ Gint N := by
        simp only [Gint, G, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun u w huw => Fin.le_def.2 ?_, fun i => ⟨fun a ha => ?_, fun he => ?_⟩⟩
        · have hle : (N : ℝ) * v u ≤ (N : ℝ) * v w := by
            have := hord u w huw
            have h2 : (0 : ℝ) < 2 / (N : ℝ) := by positivity
            nlinarith
          exact Nat.floor_mono hle
        · have h1 := hg1 i a ha
          have hmul : t i * N + 2 ≤ (N : ℝ) * v m₀ - (N : ℝ) * v a := by
            have hmul' := mul_le_mul_of_nonneg_left h1 hNpos.le
            have : (N : ℝ) * (t i + 2 / (N : ℝ)) = t i * N + 2 := by field_simp [hNpos.ne']
            linarith
          have hxm : (N : ℝ) * v m₀ < ((x m₀).val : ℝ) + 1 := Nat.lt_floor_add_one _
          have hxa : ((x a).val : ℝ) ≤ (N : ℝ) * v a :=
            Nat.floor_le (mul_nonneg hNpos.le (h01 a).1.le)
          have hceil : (Nat.ceil (t i * N) : ℝ) < t i * N + 1 ∨ Nat.ceil (t i * N) = 0 := by
            by_cases h0 : t i * N ≤ 0
            · right; exact Nat.ceil_eq_zero.2 h0
            · left; exact Nat.ceil_lt_add_one (le_of_not_ge h0)
          dsimp only
          rcases hceil with hc | hc
          · have hreal : ((x a).val : ℝ) + (Nat.ceil (t i * N) : ℝ) < ((x m₀).val : ℝ) + 1 := by
              linarith
            have hnat : (x a).val + Nat.ceil (t i * N) < (x m₀).val + 1 := by exact_mod_cast hreal
            omega
          · rw [hc, add_zero]
            have hreal : ((x a).val : ℝ) ≤ ((x m₀).val : ℝ) := by
              exact_mod_cast Nat.floor_mono (show (N : ℝ) * v a ≤ (N : ℝ) * v m₀ by
                have := hord a m₀ (hE i a ha)
                have h2 : (0 : ℝ) < 2 / (N : ℝ) := by positivity
                nlinarith)
            exact_mod_cast hreal
        · have h1 := hg2 i he
          have hmul : t i * N + 2 ≤ (N : ℝ) * v m₀ := by
            have hmul' := mul_le_mul_of_nonneg_left h1 hNpos.le
            have : (N : ℝ) * (t i + 2 / (N : ℝ)) = t i * N + 2 := by field_simp [hNpos.ne']
            linarith
          have hxm : (N : ℝ) * v m₀ < ((x m₀).val : ℝ) + 1 := Nat.lt_floor_add_one _
          dsimp only
          by_cases h0 : t i * N ≤ 0
          · rw [Nat.ceil_eq_zero.2 h0]; exact Nat.zero_le _
          · have hc : (Nat.ceil (t i * N) : ℝ) < t i * N + 1 :=
              Nat.ceil_lt_add_one (le_of_not_ge h0)
            have hreal : (Nat.ceil (t i * N) : ℝ) < ((x m₀).val : ℝ) + 1 := by linarith
            have hnat : Nat.ceil (t i * N) < (x m₀).val + 1 := by exact_mod_cast hreal
            omega
      exact Set.mem_biUnion hx_mem hv_cube
    have hvol_le : (volume (Inner (2 / (N : ℝ)))).toReal ≤ ((Gint N).card : ℝ) / (N : ℝ) ^ d := by
      rw [← hGint_vol hN]
      have hne_top : volume (⋃ x ∈ Gint N, cube N x) ≠ ∞ := by
        have hsub1 : (⋃ x ∈ Gint N, cube N x) ⊆ Set.pi Set.univ fun _ : Q => Icc (0 : ℝ) 1 := by
          intro v hv; obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.1 hv
          intro u _
          have hxu := hx u (Set.mem_univ u)
          have hx_lt : ((x u).val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (x u).isLt
          exact ⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans hxu.1,
                 hxu.2.le.trans ((div_le_one hNpos).2 hx_lt)⟩
        have h1 : volume (Set.pi Set.univ fun _ : Q => Icc (0 : ℝ) 1) = 1 := by
          rw [volume_pi_pi]; simp
        exact ne_top_of_le_ne_top (by rw [h1]; exact ENNReal.one_ne_top) (measure_mono hsub1)
      exact ENNReal.toReal_mono hne_top (measure_mono hsub)
    have hcard_le : (Gint N).card ≤ (G N).card := by
      let emb : (Q → Fin N) → (Q → Fin (N + 1)) :=
        fun x u => ⟨(x u).val, Nat.lt_succ_of_lt (x u).isLt⟩
      have hinj : Function.Injective emb := fun x y h => by
        funext u; exact Fin.ext (congrArg (fun z => (z u).val) h)
      have hsubG : (Gint N).image emb ⊆ G N := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact (Finset.mem_filter.1 hx).2
      calc (Gint N).card = ((Gint N).image emb).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (G N).card := Finset.card_le_card hsubG
    exact hvol_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity))
  -- Upper bound for `N ≥ 1`:
  -- `(G N).card / N^d ≤ volume (Thick (1 / N)) + ((N+1)^d - N^d) / N^d`:
  have hup_bound : ∀ N : ℕ, 0 < N →
      ((G N).card : ℝ) / (N : ℝ) ^ d ≤
        (volume (Thick (1 / (N : ℝ)))).toReal +
          (((N + 1 : ℝ) ^ d - (N : ℝ) ^ d) / (N : ℝ) ^ d) := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hsub : (⋃ x ∈ Gint N, cube N x) ⊆ Thick (1 / (N : ℝ)) := by
      intro v hv
      obtain ⟨x, hx, hvc⟩ := Set.mem_iUnion₂.1 hv
      have hxG : (fun u => (⟨(x u).val, Nat.lt_succ_of_lt (x u).isLt⟩ : Fin (N + 1))) ∈ G N :=
        (Finset.mem_filter.1 hx).2
      obtain ⟨hxm, hxg⟩ := (Finset.mem_filter.1 hxG).2
      have hbd : ∀ u : Q, ((x u).val : ℝ) / N ≤ v u ∧ v u < (((x u).val : ℝ) + 1) / N :=
        fun u => hvc u (Set.mem_univ u)
      refine ⟨fun u => ?_, fun u w huw => ?_, fun i a ha => ?_, fun i he => ?_⟩
      · have hx_lt : ((x u).val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (x u).isLt
        exact ⟨(div_nonneg (Nat.cast_nonneg _) hNpos.le).trans (hbd u).1,
               (hbd u).2.le.trans ((div_le_one hNpos).2 hx_lt)⟩
      · have hle_nat : (x u).val ≤ (x w).val := hxm u w huw
        have hle_r : ((x u).val : ℝ) ≤ ((x w).val : ℝ) := by exact_mod_cast hle_nat
        have h1 := (hbd u).2; have h2 := (hbd w).1
        have hdiv : (((x u).val : ℝ) + 1) / N ≤ ((x w).val : ℝ) / N + 1 / N := by
          rw [add_div]; linarith [div_le_div_of_nonneg_right hle_r hNpos.le]
        linarith
      · have hle_nat : (x a).val + Nat.ceil (t i * N) ≤ (x m₀).val := (hxg i).1 a ha
        have hle_r : ((x a).val : ℝ) + (Nat.ceil (t i * N) : ℝ) ≤ ((x m₀).val : ℝ) := by
          exact_mod_cast hle_nat
        have hceil_ge : t i * N ≤ (Nat.ceil (t i * N) : ℝ) := Nat.le_ceil _
        have h1 := (hbd m₀).1; have h2 := (hbd a).2
        have h3 : t i - 1 / (N : ℝ) ≤
            ((x m₀).val : ℝ) / N - (((x a).val : ℝ) + 1) / N := by
          rw [← sub_div, le_div_iff₀ hNpos]
          have : (t i - 1 / (N : ℝ)) * N = t i * N - 1 := by field_simp [hNpos.ne']
          linarith
        linarith
      · have hle_nat : Nat.ceil (t i * N) ≤ (x m₀).val := (hxg i).2 he
        have hle_r : (Nat.ceil (t i * N) : ℝ) ≤ ((x m₀).val : ℝ) := by exact_mod_cast hle_nat
        have hceil_ge : t i * N ≤ (Nat.ceil (t i * N) : ℝ) := Nat.le_ceil _
        have h1 := (hbd m₀).1
        have h2 : t i ≤ ((x m₀).val : ℝ) / N := (le_div_iff₀ hNpos).2 (by linarith)
        have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
        linarith
    have hvol_le : ((Gint N).card : ℝ) / (N : ℝ) ^ d ≤ (volume (Thick (1 / (N : ℝ)))).toReal := by
      rw [← hGint_vol hN]
      have hThick_ne_top : volume (Thick (1 / (N : ℝ))) ≠ ∞ := by
        have hsub1 : Thick (1 / (N : ℝ)) ⊆ Set.pi Set.univ fun _ : Q => Icc (0 : ℝ) 1 :=
          fun v hv u _ => hv.1 u
        have h1 : volume (Set.pi Set.univ fun _ : Q => Icc (0 : ℝ) 1) = 1 := by
          rw [volume_pi_pi]; simp
        exact ne_top_of_le_ne_top (by rw [h1]; exact ENNReal.one_ne_top) (measure_mono hsub1)
      exact ENNReal.toReal_mono hThick_ne_top (measure_mono hsub)
    -- Bound `(G N).card - (Gint N).card ≤ (N + 1)^d - N^d`:
    have hdiff_card : (G N).card ≤ (Gint N).card + ((N + 1) ^ d - N ^ d) := by
      let emb : (Q → Fin N) → (Q → Fin (N + 1)) :=
        fun x u => ⟨(x u).val, Nat.lt_succ_of_lt (x u).isLt⟩
      have hinj : Function.Injective emb := fun x y h => by
        funext u; exact Fin.ext (congrArg (fun z => (z u).val) h)
      let allInt : Finset (Q → Fin (N + 1)) := Finset.univ.image emb
      have hGint_eq : (G N) ∩ allInt = (Gint N).image emb := by
        ext y; simp only [Finset.mem_inter, Finset.mem_image, allInt, Finset.mem_univ, true_and,
          Gint, Finset.mem_filter]
        constructor
        · rintro ⟨hyG, x, rfl⟩; exact ⟨x, hyG, rfl⟩
        · rintro ⟨x, hxG, rfl⟩; exact ⟨hxG, x, rfl⟩
      have hsplit : (G N).card = ((G N) ∩ allInt).card + ((G N) \ allInt).card :=
        (Finset.card_inter_add_card_sdiff (G N) allInt).symm
      have hsdiff_le : ((G N) \ allInt).card ≤ (Finset.univ \ allInt).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)
      have hall_card : allInt.card = N ^ d := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin]
      have huniv_card : (Finset.univ : Finset (Q → Fin (N + 1))).card = (N + 1) ^ d := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hcompl_card : (Finset.univ \ allInt).card = (N + 1) ^ d - N ^ d := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv_card, hall_card]
      have hinter_card : ((G N) ∩ allInt).card = (Gint N).card := by
        rw [hGint_eq, Finset.card_image_of_injective _ hinj]
      omega
    have hdiff_r : ((G N).card : ℝ) ≤
        ((Gint N).card : ℝ) + ((N + 1 : ℝ) ^ d - (N : ℝ) ^ d) := by
      have hpow_le : N ^ d ≤ (N + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ N) d
      have hcast : (((N + 1) ^ d - N ^ d : ℕ) : ℝ) = (N + 1 : ℝ) ^ d - (N : ℝ) ^ d := by
        rw [Nat.cast_sub hpow_le]; push_cast; rfl
      have h1 : ((G N).card : ℝ) ≤ ((Gint N).card : ℝ) + (((N + 1) ^ d - N ^ d : ℕ) : ℝ) := by
        exact_mod_cast hdiff_card
      linarith
    calc ((G N).card : ℝ) / (N : ℝ) ^ d
        ≤ (((Gint N).card : ℝ) + ((N + 1 : ℝ) ^ d - (N : ℝ) ^ d)) / (N : ℝ) ^ d :=
          div_le_div_of_nonneg_right hdiff_r (by positivity)
      _ = ((Gint N).card : ℝ) / (N : ℝ) ^ d +
            ((N + 1 : ℝ) ^ d - (N : ℝ) ^ d) / (N : ℝ) ^ d := add_div _ _ _
      _ ≤ (volume (Thick (1 / (N : ℝ)))).toReal +
            ((N + 1 : ℝ) ^ d - (N : ℝ) ^ d) / (N : ℝ) ^ d :=
          add_le_add hvol_le le_rfl
  -- 5. Both bounds tend to `(volume P).toReal` as `N → ∞`:
  have hP_ne_top : volume P ≠ ∞ :=
    ne_top_of_le_ne_top volume_orderPolytope_ne_top (measure_mono Set.inter_subset_left)
  have htend_inner : Filter.Tendsto (fun N : ℕ => (volume (Inner (2 / (N : ℝ)))).toReal)
      Filter.atTop (nhds (volume P).toReal) := by
    have ht1 : Filter.Tendsto (fun N : ℕ => volume (Inner (2 / ((N + 1 : ℕ) : ℝ))))
        Filter.atTop (nhds (volume (⋃ N : ℕ, Inner (2 / ((N + 1 : ℕ) : ℝ))))) := by
      refine tendsto_measure_iUnion_atTop ?_
      intro a b hab v ⟨h01, hord, hg1, hg2⟩
      have hle : 2 / ((b + 1 : ℕ) : ℝ) ≤ 2 / ((a + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hab)
      exact ⟨h01, fun u w huw => by linarith [hord u w huw],
        fun i x hx => by linarith [hg1 i x hx], fun i he => by linarith [hg2 i he]⟩
    rw [hInner_union, hStrict_vol] at ht1
    have ht2 := (ENNReal.continuousAt_toReal hP_ne_top).tendsto.comp ht1
    exact (Filter.tendsto_add_atTop_iff_nat 1).1 (by simpa [Function.comp_def] using ht2)
  have htend_thick : Filter.Tendsto (fun N : ℕ => (volume (Thick (1 / (N : ℝ)))).toReal)
      Filter.atTop (nhds (volume P).toReal) := by
    have hmeas_thick : ∀ δ : ℝ, MeasurableSet (Thick δ) := fun δ => by
      have h1 : MeasurableSet {v : Q → ℝ | ∀ u, v u ∈ Icc (0 : ℝ) 1} := by
        simpa [Set.pi] using MeasurableSet.univ_pi fun _ : Q => measurableSet_Icc
      have h2 : MeasurableSet {v : Q → ℝ | ∀ u w, u < w → v u ≤ v w + δ} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun w =>
          MeasurableSet.iInter fun _ =>
            measurableSet_le (measurable_pi_apply u) ((measurable_pi_apply w).add measurable_const)
      have h3 : MeasurableSet {v : Q → ℝ | ∀ i, ∀ a ∈ E i, t i - δ ≤ v m₀ - v a} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun a =>
          MeasurableSet.iInter fun _ =>
            measurableSet_le measurable_const
              ((measurable_pi_apply m₀).sub (measurable_pi_apply a))
      have h4 : MeasurableSet {v : Q → ℝ | ∀ i, E i = ∅ → t i - δ ≤ v m₀} := by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
          measurableSet_le measurable_const (measurable_pi_apply m₀)
      exact h1.inter (h2.inter (h3.inter h4))
    have hThick_ne_top : volume (Thick (1 / ((0 + 1 : ℕ) : ℝ))) ≠ ∞ := by
      have hsub1 : Thick (1 / ((0 + 1 : ℕ) : ℝ)) ⊆ Set.pi Set.univ fun _ : Q => Icc (0 : ℝ) 1 :=
        fun v hv u _ => hv.1 u
      have h1 : volume (Set.pi Set.univ fun _ : Q => Icc (0 : ℝ) 1) = 1 := by
        rw [volume_pi_pi]; simp
      exact ne_top_of_le_ne_top (by rw [h1]; exact ENNReal.one_ne_top) (measure_mono hsub1)
    have ht1 : Filter.Tendsto (fun N : ℕ => volume (Thick (1 / ((N + 1 : ℕ) : ℝ))))
        Filter.atTop (nhds (volume (⋂ N : ℕ, Thick (1 / ((N + 1 : ℕ) : ℝ))))) := by
      refine tendsto_measure_iInter_atTop (fun N => (hmeas_thick _).nullMeasurableSet) ?_
        ⟨0, hThick_ne_top⟩
      intro a b hab v ⟨h01, hord, hg1, hg2⟩
      have hle : 1 / ((b + 1 : ℕ) : ℝ) ≤ 1 / ((a + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hab)
      exact ⟨h01, fun u w huw => by linarith [hord u w huw],
        fun i x hx => by linarith [hg1 i x hx], fun i he => by linarith [hg2 i he]⟩
    rw [hThick_inter] at ht1
    have ht2 := (ENNReal.continuousAt_toReal hP_ne_top).tendsto.comp ht1
    exact (Filter.tendsto_add_atTop_iff_nat 1).1 (by simpa [Function.comp_def] using ht2)
  have htend_err : Filter.Tendsto
      (fun N : ℕ => ((N + 1 : ℝ) ^ d - (N : ℝ) ^ d) / (N : ℝ) ^ d) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => (1 + 1 / (N : ℝ)) ^ d - 1) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat)
      simpa using (hinv.pow d).sub (tendsto_const_nhds (x := (1 : ℝ)))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [sub_div, div_self (pow_ne_zero d hNpos.ne'), ← div_pow, add_div, div_self hNpos.ne']
  have htend_up : Filter.Tendsto
      (fun N : ℕ => (volume (Thick (1 / (N : ℝ)))).toReal +
        ((N + 1 : ℝ) ^ d - (N : ℝ) ^ d) / (N : ℝ) ^ d)
      Filter.atTop (nhds (volume P).toReal) := by
    simpa using htend_thick.add htend_err
  have hcard_G : ∀ N : ℕ,
      Nat.card {x : Q → Fin (N + 1) //
        isGridMono N x ∧ ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x} = (G N).card := fun N => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hcard_G]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_inner htend_up
    (Filter.eventually_atTop.2 ⟨1, fun N hN => hlow_bound N hN⟩)
    (Filter.eventually_atTop.2 ⟨1, fun N hN => hup_bound N hN⟩)

/-- **Continuous Joint Positive Association on the Order Polytope**:
for any finite family of lower-marked subsets `E i ⊆ {d | d < m₀}` and thresholds `t i : ℝ`,
`P_Q[∀ i, t i ≤ gap m₀ (E i)] ≥ ∏ i, P_Q[t i ≤ gap m₀ (E i)]`. -/
theorem prob_all_gap_ge_prod {k : ℕ} (m₀ : Q) (E : Fin k → Finset Q)
    (hE : ∀ i, ∀ d ∈ E i, d < m₀) (t : Fin k → ℝ) :
    (∏ i : Fin k, gapSurvival m₀ (E i) (t i)) ≤
      polyProb (Q := Q) {v : Q → ℝ | ∀ i, t i ≤ gap m₀ (E i) v} := by
  classical
  let d := Fintype.card Q
  let Ω (N : ℕ) : Finset (Q → Fin (N + 1)) := Finset.univ.filter (isGridMono N)
  have htend_Ω : Filter.Tendsto (fun N : ℕ => ((Ω N).card : ℝ) / (N : ℝ) ^ d)
      Filter.atTop (nhds (volume (orderPolytope Q)).toReal) := by
    have h0 := tendsto_gridEvent_volume (k := 0) m₀ Fin.elim0 (fun i => i.elim0) Fin.elim0
    have heq_set : orderPolytope Q ∩
        {v : Q → ℝ | ∀ i : Fin 0, Fin.elim0 i ≤ gap m₀ (Fin.elim0 i) v} =
        orderPolytope Q := by ext v; simp
    rw [heq_set] at h0
    refine h0.congr fun N => ?_
    have hc : Nat.card {x : Q → Fin (N + 1) //
        isGridMono N x ∧ ∀ i : Fin 0,
          gridGapGe m₀ (Fin.elim0 i) (Nat.ceil ((Fin.elim0 i : ℝ) * (N : ℝ))) x} =
        (Ω N).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x; simp [Ω]
    rw [hc]
  have htend_i : ∀ i : Fin k, Filter.Tendsto
      (fun N : ℕ =>
        (((Ω N).filter (gridGapGe m₀ (E i) (Nat.ceil (t i * N)))).card : ℝ) / (N : ℝ) ^ d)
      Filter.atTop
        (nhds (volume (orderPolytope Q ∩ {v : Q → ℝ | t i ≤ gap m₀ (E i) v})).toReal) := by
    intro i
    have h1 := tendsto_gridEvent_volume (k := 1) m₀ (fun _ => E i) (fun _ => hE i) (fun _ => t i)
    have heq_set : orderPolytope Q ∩ {v : Q → ℝ | ∀ _ : Fin 1, t i ≤ gap m₀ (E i) v} =
        orderPolytope Q ∩ {v : Q → ℝ | t i ≤ gap m₀ (E i) v} := by ext v; simp
    rw [heq_set] at h1
    refine h1.congr fun N => ?_
    have hc : Nat.card {x : Q → Fin (N + 1) //
        isGridMono N x ∧ ∀ _ : Fin 1, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x} =
        ((Ω N).filter (gridGapGe m₀ (E i) (Nat.ceil (t i * N)))).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x; simp [Ω, Finset.mem_filter]
    rw [hc]
  have htend_all : Filter.Tendsto
      (fun N : ℕ =>
        (((Ω N).filter fun x => ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x).card : ℝ) /
          (N : ℝ) ^ d)
      Filter.atTop
        (nhds (volume (orderPolytope Q ∩ {v : Q → ℝ | ∀ i, t i ≤ gap m₀ (E i) v})).toReal) := by
    have h1 := tendsto_gridEvent_volume (k := k) m₀ E hE t
    refine h1.congr fun N => ?_
    have hc : Nat.card {x : Q → Fin (N + 1) //
        isGridMono N x ∧ ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x} =
        ((Ω N).filter fun x => ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x; simp [Ω, Finset.mem_filter]
    rw [hc]
  -- Pass the discrete `grid_joint_tail_assoc` inequality to the limit `N → ∞`:
  rcases k with _ | k'
  · simp [polyProb_univ]
  have hlhs_tend : Filter.Tendsto
      (fun N : ℕ => ∏ i : Fin (k' + 1),
        (((Ω N).filter (gridGapGe m₀ (E i) (Nat.ceil (t i * N)))).card : ℝ) / (N : ℝ) ^ d)
      Filter.atTop
      (nhds (∏ i : Fin (k' + 1),
        (volume (orderPolytope Q ∩ {v : Q → ℝ | t i ≤ gap m₀ (E i) v})).toReal)) :=
    tendsto_finsetProd Finset.univ fun i _ => htend_i i
  have hrhs_tend : Filter.Tendsto
      (fun N : ℕ => (((Ω N).card : ℝ) / (N : ℝ) ^ d) ^ k' *
        ((((Ω N).filter fun x => ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x).card : ℝ) /
          (N : ℝ) ^ d))
      Filter.atTop
      (nhds ((volume (orderPolytope Q)).toReal ^ k' *
        (volume (orderPolytope Q ∩ {v : Q → ℝ | ∀ i, t i ≤ gap m₀ (E i) v})).toReal)) :=
    (htend_Ω.pow k').mul htend_all
  have hineq_ev : ∀ᶠ N : ℕ in Filter.atTop,
      (∏ i : Fin (k' + 1),
        (((Ω N).filter (gridGapGe m₀ (E i) (Nat.ceil (t i * N)))).card : ℝ) / (N : ℝ) ^ d) ≤
      (((Ω N).card : ℝ) / (N : ℝ) ^ d) ^ k' *
        ((((Ω N).filter fun x => ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x).card : ℝ) /
          (N : ℝ) ^ d) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 hN) d
    have hgrid := grid_joint_tail_assoc (N := N) (k := k') m₀ E (fun i => Nat.ceil (t i * N))
    have hcard_Ω : Nat.card {x : Q → Fin (N + 1) // isGridMono N x} = (Ω N).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_i : ∀ i : Fin (k' + 1),
        Nat.card {x : Q → Fin (N + 1) //
          isGridMono N x ∧ gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x} =
          ((Ω N).filter (gridGapGe m₀ (E i) (Nat.ceil (t i * N)))).card := fun i => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x; simp [Ω, Finset.mem_filter]
    have hcard_all :
        Nat.card {x : Q → Fin (N + 1) //
          isGridMono N x ∧ ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x} =
          ((Ω N).filter fun x => ∀ i, gridGapGe m₀ (E i) (Nat.ceil (t i * N)) x).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x; simp [Ω, Finset.mem_filter]
    simp only [hcard_Ω, hcard_i, hcard_all] at hgrid
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_pow, div_mul_div_comm, ← pow_succ]
    exact div_le_div_of_nonneg_right hgrid (pow_nonneg hNpos.le _)
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend hineq_ev
  unfold gapSurvival polyProb
  have hVpos : 0 < (volume (orderPolytope Q)).toReal := volume_orderPolytope_toReal_pos
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_le_div_iff₀ (pow_pos hVpos (k' + 1)) hVpos]
  calc (∏ i : Fin (k' + 1),
          (volume (orderPolytope Q ∩ {v : Q → ℝ | t i ≤ gap m₀ (E i) v})).toReal) *
        (volume (orderPolytope Q)).toReal
      ≤ ((volume (orderPolytope Q)).toReal ^ k' *
          (volume (orderPolytope Q ∩ {v : Q → ℝ | ∀ i, t i ≤ gap m₀ (E i) v})).toReal) *
        (volume (orderPolytope Q)).toReal := mul_le_mul_of_nonneg_right hlim hVpos.le
    _ = (volume (orderPolytope Q ∩ {v : Q → ℝ | ∀ i, t i ≤ gap m₀ (E i) v})).toReal *
        (volume (orderPolytope Q)).toReal ^ (k' + 1) := by rw [pow_succ]; ring

/-- Layer-cake expectation identity on `orderPolytope Q`: `E_Q[gap m₀ E] = ∫_0^1 S_E(t) dt`. -/
theorem polyExpect_gap_eq_integral_survival (m₀ : Q) (E : Finset Q) (hE : ∀ d ∈ E, d ≤ m₀) :
    polyExpect (gap m₀ E) = ∫ t in Ioo (0 : ℝ) 1, gapSurvival m₀ E t := by
  classical
  have hF_int : Integrable (Function.uncurry fun (x : Q → ℝ) (t : ℝ) =>
      if x ∈ orderPolytope Q ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t ≤ gap m₀ E x then (1 : ℝ) else 0)
      (volume.prod volume) := by
    let S : Set ((Q → ℝ) × ℝ) :=
      (orderPolytope Q ×ˢ Ioo (0 : ℝ) 1) ∩ {p | p.2 ≤ gap m₀ E p.1}
    have hS_meas : MeasurableSet S :=
      (measurableSet_orderPolytope.prod measurableSet_Ioo).inter
        (measurableSet_le measurable_snd ((continuous_gap m₀ E).measurable.comp measurable_fst))
    have hS_fin : (volume.prod volume) S < ∞ := by
      calc (volume.prod volume) S
          ≤ (volume.prod volume) (orderPolytope Q ×ˢ Ioo (0 : ℝ) 1) :=
            measure_mono Set.inter_subset_left
        _ = volume (orderPolytope Q) * volume (Ioo (0 : ℝ) 1) := Measure.prod_prod _ _
        _ < ∞ := ENNReal.mul_lt_top volume_orderPolytope_ne_top.lt_top (by simp)
    have h1 : Integrable (S.indicator (fun _ => (1 : ℝ))) (volume.prod volume) :=
      (integrable_indicator_iff hS_meas).2 (integrableOn_const hS_fin.ne)
    refine h1.congr (Filter.Eventually.of_forall fun ⟨x, t⟩ => ?_)
    simp [S, Set.indicator, and_assoc]
  have hswap := integral_integral_swap hF_int
  have hlhs : (∫ x : Q → ℝ, ∫ t : ℝ,
      if x ∈ orderPolytope Q ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t ≤ gap m₀ E x then (1 : ℝ) else 0) =
      ∫ x in orderPolytope Q, gap m₀ E x := by
    rw [← integral_indicator measurableSet_orderPolytope]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ orderPolytope Q
    · rw [Set.indicator_of_mem hx]
      have h0 : 0 ≤ gap m₀ E x := gap_nonneg hE hx
      have h1 : gap m₀ E x ≤ 1 := gap_le_one hx
      have heq : (fun t : ℝ =>
          if x ∈ orderPolytope Q ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t ≤ gap m₀ E x then (1 : ℝ) else 0) =
          (Ioc (0 : ℝ) (gap m₀ E x) \ {1}).indicator (fun _ => (1 : ℝ)) := by
        funext t
        by_cases ht : t ∈ Ioc (0 : ℝ) (gap m₀ E x) \ {1}
        · have ht1 : t < 1 := lt_of_le_of_ne (ht.1.2.trans h1) ht.2
          rw [Set.indicator_of_mem ht]
          simp [hx, Set.mem_Ioo, ht.1.1, ht1, ht.1.2]
        · rw [Set.indicator_of_notMem ht]
          simp only [ite_eq_right_iff]
          rintro ⟨_, ⟨hlo, hhi⟩, hle⟩
          exact False.elim (ht ⟨⟨hlo, hle⟩, hhi.ne⟩)
      dsimp only
      rw [heq, integral_indicator (measurableSet_Ioc.diff (measurableSet_singleton 1)),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        measure_sdiff_null (measure_singleton 1), Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), sub_zero]
    · simp [hx]
  have hrhs : (∫ t : ℝ, ∫ x : Q → ℝ,
      if x ∈ orderPolytope Q ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t ≤ gap m₀ E x then (1 : ℝ) else 0) =
      ∫ t in Ioo (0 : ℝ) 1, (volume (orderPolytope Q ∩ {x | t ≤ gap m₀ E x})).toReal := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hmeas : MeasurableSet (orderPolytope Q ∩ {x : Q → ℝ | t ≤ gap m₀ E x}) :=
        measurableSet_orderPolytope.inter
          (measurableSet_le measurable_const (continuous_gap m₀ E).measurable)
      have heq : (fun x : Q → ℝ =>
          if x ∈ orderPolytope Q ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t ≤ gap m₀ E x then (1 : ℝ) else 0) =
          (orderPolytope Q ∩ {x | t ≤ gap m₀ E x}).indicator (fun _ => (1 : ℝ)) := by
        funext x; by_cases h : x ∈ orderPolytope Q ∧ t ≤ gap m₀ E x <;> simp [h, ht]
      dsimp only
      rw [heq, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    · simp [ht]
  unfold polyExpect gapSurvival polyProb
  rw [← hlhs, hswap, hrhs, ← integral_div]

/-- **Positive Covariance of Marked Gaps**:
`E_Q[gap m₀ E₁ * gap m₀ E₂] ≥ E_Q[gap m₀ E₁] * E_Q[gap m₀ E₂]` whenever `E₁, E₂ ⊆ {d | d < m₀}`. -/
theorem expect_gap_mul_ge (m₀ : Q) (E₁ E₂ : Finset Q)
    (hE₁ : ∀ d ∈ E₁, d < m₀) (hE₂ : ∀ d ∈ E₂, d < m₀) :
    polyExpect (gap m₀ E₁) * polyExpect (gap m₀ E₂) ≤
      polyExpect (fun x => gap m₀ E₁ x * gap m₀ E₂ x) := by
  classical
  have h1 := polyExpect_gap_eq_integral_survival m₀ E₁ (fun d hd => (hE₁ d hd).le)
  have h2 := polyExpect_gap_eq_integral_survival m₀ E₂ (fun d hd => (hE₂ d hd).le)
  rw [h1, h2]
  -- Write `E[G₁ * G₂] = ∫∫_{(0,1)^2} P(G₁ ≥ t₁ ∧ G₂ ≥ t₂) dt₁ dt₂` via Tonelli!
  let S : Set ((Q → ℝ) × (ℝ × ℝ)) :=
    (orderPolytope Q ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) ∩
      {p | p.2.1 ≤ gap m₀ E₁ p.1 ∧ p.2.2 ≤ gap m₀ E₂ p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_orderPolytope.prod (measurableSet_Ioo.prod measurableSet_Ioo)).inter
      ((measurableSet_le (measurable_fst.comp measurable_snd)
          ((continuous_gap m₀ E₁).measurable.comp measurable_fst)).inter
       (measurableSet_le (measurable_snd.comp measurable_snd)
          ((continuous_gap m₀ E₂).measurable.comp measurable_fst)))
  have hS_fin : (volume.prod (volume.prod volume)) S < ∞ := by
    calc (volume.prod (volume.prod volume)) S
        ≤ (volume.prod (volume.prod volume))
            (orderPolytope Q ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) :=
          measure_mono Set.inter_subset_left
      _ = volume (orderPolytope Q) * (volume (Ioo (0 : ℝ) 1) * volume (Ioo (0 : ℝ) 1)) := by
          rw [Measure.prod_prod, Measure.prod_prod]
      _ < ∞ := ENNReal.mul_lt_top volume_orderPolytope_ne_top.lt_top (by simp)
  have hF_int : Integrable (Function.uncurry fun (x : Q → ℝ) (q : ℝ × ℝ) =>
      if x ∈ orderPolytope Q ∧ q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
        q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x then (1 : ℝ) else 0)
      (volume.prod (volume.prod volume)) := by
    have h1' : Integrable (S.indicator (fun _ => (1 : ℝ))) (volume.prod (volume.prod volume)) :=
      (integrable_indicator_iff hS_meas).2 (integrableOn_const hS_fin.ne)
    refine h1'.congr (Filter.Eventually.of_forall fun ⟨x, t₁, t₂⟩ => ?_)
    simp [S, Set.indicator, and_assoc]
  have hswap := integral_integral_swap hF_int
  have hlhs : (∫ x : Q → ℝ, ∫ q : ℝ × ℝ,
      if x ∈ orderPolytope Q ∧ q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
        q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x then (1 : ℝ) else 0) =
      ∫ x in orderPolytope Q, (gap m₀ E₁ x * gap m₀ E₂ x) := by
    rw [← integral_indicator measurableSet_orderPolytope]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ orderPolytope Q
    · rw [Set.indicator_of_mem hx]
      have h01 : 0 ≤ gap m₀ E₁ x := gap_nonneg (fun d hd => (hE₁ d hd).le) hx
      have h11 : gap m₀ E₁ x ≤ 1 := gap_le_one hx
      have h02 : 0 ≤ gap m₀ E₂ x := gap_nonneg (fun d hd => (hE₂ d hd).le) hx
      have h12 : gap m₀ E₂ x ≤ 1 := gap_le_one hx
      let A1 : Set ℝ := Ioc (0 : ℝ) (gap m₀ E₁ x) \ {1}
      let A2 : Set ℝ := Ioc (0 : ℝ) (gap m₀ E₂ x) \ {1}
      have heq : (fun q : ℝ × ℝ =>
          if x ∈ orderPolytope Q ∧ q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
            q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x then (1 : ℝ) else 0) =
          (A1 ×ˢ A2).indicator (fun _ => (1 : ℝ)) := by
        funext ⟨t₁, t₂⟩
        by_cases hq : (t₁, t₂) ∈ A1 ×ˢ A2
        · have ht1 : t₁ < 1 := lt_of_le_of_ne (hq.1.1.2.trans h11) hq.1.2
          have ht2 : t₂ < 1 := lt_of_le_of_ne (hq.2.1.2.trans h12) hq.2.2
          rw [Set.indicator_of_mem hq]
          simp [hx, Set.mem_Ioo, hq.1.1.1, ht1, hq.2.1.1, ht2, hq.1.1.2, hq.2.1.2]
        · rw [Set.indicator_of_notMem hq]
          simp only [ite_eq_right_iff]
          rintro ⟨_, ⟨a1, b1⟩, ⟨a2, b2⟩, c1, c2⟩
          exact False.elim (hq ⟨⟨⟨a1, c1⟩, b1.ne⟩, ⟨⟨a2, c2⟩, b2.ne⟩⟩)
      dsimp only
      rw [heq, integral_indicator ((measurableSet_Ioc.diff (measurableSet_singleton 1)).prod
            (measurableSet_Ioc.diff (measurableSet_singleton 1))),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Measure.volume_eq_prod,
        Measure.prod_prod, ENNReal.toReal_mul, measure_sdiff_null (measure_singleton 1),
        measure_sdiff_null (measure_singleton 1), Real.volume_Ioc, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
        sub_zero, sub_zero]
    · simp [hx]
  have hrhs : (∫ q : ℝ × ℝ, ∫ x : Q → ℝ,
      if x ∈ orderPolytope Q ∧ q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
        q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x then (1 : ℝ) else 0) =
      ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        (volume (orderPolytope Q ∩ {x | q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x})).toReal := by
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨t₁, t₂⟩ => ?_)
    by_cases hq : (t₁, t₂) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hq]
      have hmeas : MeasurableSet
          (orderPolytope Q ∩ {x : Q → ℝ | t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x}) :=
        measurableSet_orderPolytope.inter
          ((measurableSet_le measurable_const (continuous_gap m₀ E₁).measurable).inter
           (measurableSet_le measurable_const (continuous_gap m₀ E₂).measurable))
      have heq : (fun x : Q → ℝ =>
          if x ∈ orderPolytope Q ∧ t₁ ∈ Ioo (0 : ℝ) 1 ∧ t₂ ∈ Ioo (0 : ℝ) 1 ∧
            t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x then (1 : ℝ) else 0) =
          (orderPolytope Q ∩ {x | t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x}).indicator
            (fun _ => (1 : ℝ)) := by
        funext x
        by_cases h : x ∈ orderPolytope Q ∧ t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x <;>
          simp [h, hq.1, hq.2]
      dsimp only
      rw [heq, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    · rw [Set.indicator_of_notMem hq]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      change (if x ∈ orderPolytope Q ∧ t₁ ∈ Ioo (0 : ℝ) 1 ∧ t₂ ∈ Ioo (0 : ℝ) 1 ∧
        t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x then (1 : ℝ) else 0) = 0
      simp only [ite_eq_right_iff]; rintro ⟨_, h1, h2, _⟩; exact False.elim (hq ⟨h1, h2⟩)
  have hexp_eq : polyExpect (fun x => gap m₀ E₁ x * gap m₀ E₂ x) =
      ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        polyProb (Q := Q) {x | q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x} := by
    unfold polyExpect polyProb
    rw [← hlhs]
    rw [show (∫ x : Q → ℝ, ∫ q : ℝ × ℝ,
          if x ∈ orderPolytope Q ∧ q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
            q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x then (1 : ℝ) else 0) =
        ∫ q : ℝ × ℝ, ∫ x : Q → ℝ,
          if x ∈ orderPolytope Q ∧ q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
            q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x then (1 : ℝ) else 0 by
      simpa only [Measure.volume_eq_prod] using hswap]
    rw [hrhs, ← integral_div]
  rw [hexp_eq]
  have hprod_eq : (∫ t₁ in Ioo (0 : ℝ) 1, gapSurvival m₀ E₁ t₁) *
      (∫ t₂ in Ioo (0 : ℝ) 1, gapSurvival m₀ E₂ t₂) =
      ∫ q in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, gapSurvival m₀ E₁ q.1 * gapSurvival m₀ E₂ q.2 := by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul]
  rw [hprod_eq]
  have hint_l : IntegrableOn (fun q : ℝ × ℝ => gapSurvival m₀ E₁ q.1 * gapSurvival m₀ E₂ q.2)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume := by
    have h1' : IntegrableOn (gapSurvival m₀ E₁) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.of_bound (by simp)
        ((gapSurvival_antitone m₀ E₁).measurable.aestronglyMeasurable) 1
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ => by
          rw [Real.norm_of_nonneg (gapSurvival_nonneg _ _ _)]; exact gapSurvival_le_one _ _ _)
    have h2' : IntegrableOn (gapSurvival m₀ E₂) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.of_bound (by simp)
        ((gapSurvival_antitone m₀ E₂).measurable.aestronglyMeasurable) 1
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ => by
          rw [Real.norm_of_nonneg (gapSurvival_nonneg _ _ _)]; exact gapSurvival_le_one _ _ _)
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict]
    exact h1'.mul_prod h2'
  have hint_r : IntegrableOn
      (fun q : ℝ × ℝ => polyProb (Q := Q) {x | q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x})
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume := by
    have h1' : IntegrableOn
        (fun q : ℝ × ℝ =>
          (volume (orderPolytope Q ∩ {x | q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x})).toReal)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume := by
      have hswap2 := hF_int.integral_prod_right
      have hsame : (fun q : ℝ × ℝ => ∫ x : Q → ℝ,
          Function.uncurry (fun (x : Q → ℝ) (q : ℝ × ℝ) =>
            if x ∈ orderPolytope Q ∧ q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 ∧
              q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x then (1 : ℝ) else 0) (x, q)) =
          (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator (fun q =>
            (volume (orderPolytope Q ∩ {x | q.1 ≤ gap m₀ E₁ x ∧ q.2 ≤ gap m₀ E₂ x})).toReal) := by
        funext ⟨t₁, t₂⟩
        by_cases hq : (t₁, t₂) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hq]
          have hmeas : MeasurableSet
              (orderPolytope Q ∩ {x : Q → ℝ | t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x}) :=
            measurableSet_orderPolytope.inter
              ((measurableSet_le measurable_const (continuous_gap m₀ E₁).measurable).inter
               (measurableSet_le measurable_const (continuous_gap m₀ E₂).measurable))
          have heq : (fun x : Q → ℝ =>
              if x ∈ orderPolytope Q ∧ t₁ ∈ Ioo (0 : ℝ) 1 ∧ t₂ ∈ Ioo (0 : ℝ) 1 ∧
                t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x then (1 : ℝ) else 0) =
              (orderPolytope Q ∩ {x | t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x}).indicator
                (fun _ => (1 : ℝ)) := by
            funext x
            by_cases h : x ∈ orderPolytope Q ∧ t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x <;>
              simp [h, hq.1, hq.2]
          dsimp only [Function.uncurry]
          rw [heq, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def]
        · rw [Set.indicator_of_notMem hq]
          refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
          change (if x ∈ orderPolytope Q ∧ t₁ ∈ Ioo (0 : ℝ) 1 ∧ t₂ ∈ Ioo (0 : ℝ) 1 ∧
            t₁ ≤ gap m₀ E₁ x ∧ t₂ ≤ gap m₀ E₂ x then (1 : ℝ) else 0) = 0
          simp only [ite_eq_right_iff]; rintro ⟨_, h1, h2, _⟩; exact False.elim (hq ⟨h1, h2⟩)
      rw [Measure.volume_eq_prod]
      exact (integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).1 (hsame ▸ hswap2)
    exact h1'.div_const _
  refine setIntegral_mono_on hint_l hint_r (measurableSet_Ioo.prod measurableSet_Ioo) fun q _ => ?_
  have hassoc := prob_all_gap_ge_prod (k := 2) m₀
    (fun i : Fin 2 => if i = 0 then E₁ else E₂)
    (fun i => by fin_cases i; exact hE₁; exact hE₂)
    (fun i : Fin 2 => if i = 0 then q.1 else q.2)
  rw [Fin.prod_univ_two] at hassoc
  simpa only [Fin.forall_fin_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] using hassoc

end GridFKGAndAssociation

end DesignatedAntichainBalance
