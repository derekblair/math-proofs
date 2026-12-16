import MathProofs.PosetSharedMiddle.Balance
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Core Definitions and Tournament Reduction for Designated Antichain Balance

Builds on `PosetSharedMiddle.LinExt` and `PosetSharedMiddle.prob` to define designated antichains,
their outsider partition (`lowerDist`, `upperDist`, `neutral`), omission types, side caps, disjoint
omissions, signed orientation bias, `OrderDual` symmetry, twin fairness, and the general
majority-tournament reduction (`exists_canonical_order_or_margin`).
-/

namespace DesignatedAntichainBalance

open Finset PosetSharedMiddle

section AntichainDefs

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- A finite subset `T` of a poset is a designated antichain if its distinct elements are pairwise
incomparable. -/
def IsDesignatedAntichain (T : Finset α) : Prop :=
  (T : Set α).Pairwise Incomp

omit [Fintype α] in
theorem IsDesignatedAntichain.subset {S T : Finset α} (hT : IsDesignatedAntichain T)
    (hST : S ⊆ T) : IsDesignatedAntichain S :=
  hT.mono (Finset.coe_subset.2 hST)

omit [Fintype α] in
theorem IsDesignatedAntichain.incomp {T : Finset α} (hT : IsDesignatedAntichain T)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) : Incomp x y :=
  hT hx hy hne

omit [Fintype α] in
theorem IsDesignatedAntichain.not_le {T : Finset α} (hT : IsDesignatedAntichain T)
    {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) : ¬ x ≤ y :=
  (hT.incomp hx hy hne).1

/-- Lower distinguishing outsiders: elements outside `T` strictly below at least one element of
`T`. -/
noncomputable def lowerDist (T : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter fun x => x ∉ T ∧ ∃ t ∈ T, x < t

/-- Upper distinguishing outsiders: elements outside `T` strictly above at least one element of
`T`. -/
noncomputable def upperDist (T : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter fun x => x ∉ T ∧ ∃ t ∈ T, t < x

/-- Neutral outsiders: elements outside `T` incomparable with every element of `T`. -/
noncomputable def neutral (T : Finset α) : Finset α := by
  classical
  exact Finset.univ.filter fun x => x ∉ T ∧ ∀ t ∈ T, Incomp x t

/-- The omission type of `x` with respect to `T`: all elements of `T` incomparable with `x`. -/
noncomputable def omissionSet (T : Finset α) (x : α) : Finset α := by
  classical
  exact T.filter fun t => Incomp x t

theorem mem_lowerDist {T : Finset α} {x : α} :
    x ∈ lowerDist T ↔ x ∉ T ∧ ∃ t ∈ T, x < t := by
  classical simp [lowerDist]

theorem mem_upperDist {T : Finset α} {x : α} :
    x ∈ upperDist T ↔ x ∉ T ∧ ∃ t ∈ T, t < x := by
  classical simp [upperDist]

theorem mem_neutral {T : Finset α} {x : α} :
    x ∈ neutral T ↔ x ∉ T ∧ ∀ t ∈ T, Incomp x t := by
  classical simp [neutral]

omit [Fintype α] in
theorem mem_omissionSet {T : Finset α} {x t : α} :
    t ∈ omissionSet T x ↔ t ∈ T ∧ Incomp x t := by
  classical simp [omissionSet]

theorem disjoint_lowerDist_upperDist {T : Finset α} (hT : IsDesignatedAntichain T) :
    Disjoint (lowerDist T) (upperDist T) := by
  rw [Finset.disjoint_left]
  intro x hd hu
  obtain ⟨_, t₁, ht₁, hxt₁⟩ := mem_lowerDist.1 hd
  obtain ⟨_, t₂, ht₂, ht₂x⟩ := mem_upperDist.1 hu
  have hlt : t₂ < t₁ := lt_trans ht₂x hxt₁
  exact hT.not_le ht₂ ht₁ hlt.ne hlt.le

theorem mem_outsider_cases {T : Finset α} {x : α} (hx : x ∉ T) :
    x ∈ lowerDist T ∨ x ∈ upperDist T ∨ x ∈ neutral T := by
  by_cases hd : ∃ t ∈ T, x < t
  · exact Or.inl (mem_lowerDist.2 ⟨hx, hd⟩)
  · by_cases hu : ∃ t ∈ T, t < x
    · exact Or.inr (Or.inl (mem_upperDist.2 ⟨hx, hu⟩))
    · refine Or.inr (Or.inr (mem_neutral.2 ⟨hx, fun t ht => ⟨?_, ?_⟩⟩))
      · intro hle
        rcases hle.lt_or_eq with hlt | rfl
        · exact hd ⟨t, ht, hlt⟩
        · exact hx ht
      · intro hle
        rcases hle.lt_or_eq with hlt | rfl
        · exact hu ⟨t, ht, hlt⟩
        · exact hx ht

theorem not_le_of_mem_neutral_lowerDist {T : Finset α} {n d : α}
    (hn : n ∈ neutral T) (hd : d ∈ lowerDist T) : ¬ n ≤ d := by
  intro hle
  obtain ⟨_, t, ht, hdt⟩ := mem_lowerDist.1 hd
  exact (mem_neutral.1 hn).2 t ht |>.1 (le_trans hle hdt.le)

theorem not_le_of_mem_upperDist_neutral {T : Finset α} {u n : α}
    (hu : u ∈ upperDist T) (hn : n ∈ neutral T) : ¬ u ≤ n := by
  intro hle
  obtain ⟨_, t, ht, htu⟩ := mem_upperDist.1 hu
  exact (mem_neutral.1 hn).2 t ht |>.2 (le_trans htu.le hle)

theorem not_le_of_mem_upperDist_lowerDist {T : Finset α} (hT : IsDesignatedAntichain T)
    {u d : α} (hu : u ∈ upperDist T) (hd : d ∈ lowerDist T) : ¬ u ≤ d := by
  intro hle
  obtain ⟨_, t₁, ht₁, hdt₁⟩ := mem_lowerDist.1 hd
  obtain ⟨_, t₂, ht₂, ht₂u⟩ := mem_upperDist.1 hu
  have hlt : t₂ < t₁ := lt_of_lt_of_le ht₂u (le_trans hle hdt₁.le)
  exact hT.not_le ht₂ ht₁ hlt.ne hlt.le

theorem lt_of_mem_lowerDist_not_mem_omission {T : Finset α} (hT : IsDesignatedAntichain T)
    {d t : α} (hd : d ∈ lowerDist T) (ht : t ∈ T) (hno : t ∉ omissionSet T d) : d < t := by
  have hcomp : ¬ Incomp d t := fun hi => hno (mem_omissionSet.2 ⟨ht, hi⟩)
  unfold Incomp at hcomp
  push Not at hcomp
  by_cases hle : d ≤ t
  · exact lt_of_le_of_ne hle (fun heq => (mem_lowerDist.1 hd).1 (heq ▸ ht))
  · have htd : t ≤ d := hcomp hle
    obtain ⟨_, t', ht', hdt'⟩ := mem_lowerDist.1 hd
    have hlt : t < t' := lt_of_le_of_lt htd hdt'
    exact False.elim (hT.not_le ht ht' hlt.ne hlt.le)

theorem lt_of_mem_upperDist_not_mem_omission {T : Finset α} (hT : IsDesignatedAntichain T)
    {u t : α} (hu : u ∈ upperDist T) (ht : t ∈ T) (hno : t ∉ omissionSet T u) : t < u := by
  have hcomp : ¬ Incomp u t := fun hi => hno (mem_omissionSet.2 ⟨ht, hi⟩)
  unfold Incomp at hcomp
  push Not at hcomp
  by_cases hle : t ≤ u
  · exact lt_of_le_of_ne hle (fun heq => (mem_upperDist.1 hu).1 (heq ▸ ht))
  · have hud : u ≤ t := by
      by_contra hnu
      exact hle (hcomp hnu)
    obtain ⟨_, t', ht', ht'u⟩ := mem_upperDist.1 hu
    have hlt : t' < t := lt_of_lt_of_le ht'u hud
    exact False.elim (hT.not_le ht' ht hlt.ne hlt.le)

/-- Side omission caps: every lower distinguisher omits at most `ℓ` elements of `T`, and every
upper distinguisher omits at most `r` elements of `T`. -/
def HasSideCaps (T : Finset α) (ℓ r : ℕ) : Prop :=
  (∀ d ∈ lowerDist T, (omissionSet T d).card ≤ ℓ) ∧
  (∀ u ∈ upperDist T, (omissionSet T u).card ≤ r)

/-- Pairwise disjoint nonempty omission types on each side separately. -/
def HasDisjointOmissions (T : Finset α) : Prop :=
  (∀ d₁ ∈ lowerDist T, ∀ d₂ ∈ lowerDist T,
    omissionSet T d₁ ≠ omissionSet T d₂ → Disjoint (omissionSet T d₁) (omissionSet T d₂)) ∧
  (∀ u₁ ∈ upperDist T, ∀ u₂ ∈ upperDist T,
    omissionSet T u₁ ≠ omissionSet T u₂ → Disjoint (omissionSet T u₁) (omissionSet T u₂))

theorem lt_of_lowerDist_upperDist_of_caps {T : Finset α} (hT : IsDesignatedAntichain T)
    {ℓ r : ℕ} (hcaps : HasSideCaps T ℓ r) (hcard : ℓ + r < T.card)
    {d u : α} (hd : d ∈ lowerDist T) (hu : u ∈ upperDist T) : d < u := by
  classical
  have hunion : (omissionSet T d ∪ omissionSet T u).card < T.card :=
    lt_of_le_of_lt (card_union_le _ _) (by
      have h1 := hcaps.1 d hd
      have h2 := hcaps.2 u hu
      omega)
  have hsub : omissionSet T d ∪ omissionSet T u ⊆ T := by
    intro t ht
    rcases mem_union.1 ht with h | h <;> exact (mem_omissionSet.1 h).1
  obtain ⟨t, htT, htnot⟩ : ∃ t ∈ T, t ∉ omissionSet T d ∪ omissionSet T u := by
    by_contra hall
    push Not at hall
    have hle := card_le_card (show T ⊆ omissionSet T d ∪ omissionSet T u from hall)
    omega
  have hdt := lt_of_mem_lowerDist_not_mem_omission hT hd htT (fun h => htnot (mem_union_left _ h))
  have htu := lt_of_mem_upperDist_not_mem_omission hT hu htT (fun h => htnot (mem_union_right _ h))
  exact lt_trans hdt htu

theorem lowerDist_subset_of_subset {S T : Finset α} (hT : IsDesignatedAntichain T)
    (hST : S ⊆ T) : lowerDist S ⊆ lowerDist T := by
  intro x hx
  obtain ⟨hxS, s, hsS, hxs⟩ := mem_lowerDist.1 hx
  refine mem_lowerDist.2 ⟨fun hxT => hT.not_le hxT (hST hsS) hxs.ne hxs.le, s, hST hsS, hxs⟩

theorem upperDist_subset_of_subset {S T : Finset α} (hT : IsDesignatedAntichain T)
    (hST : S ⊆ T) : upperDist S ⊆ upperDist T := by
  intro x hx
  obtain ⟨hxS, s, hsS, hsx⟩ := mem_upperDist.1 hx
  refine mem_upperDist.2 ⟨fun hxT => hT.not_le (hST hsS) hxT hsx.ne hsx.le, s, hST hsS, hsx⟩

omit [Fintype α] in
theorem omissionSet_subset_eq_inter [DecidableEq α] {S T : Finset α} (hST : S ⊆ T) (x : α) :
    omissionSet S x = omissionSet T x ∩ S := by
  ext t
  simp only [mem_omissionSet, mem_inter]
  exact ⟨fun ⟨htS, hi⟩ => ⟨⟨hST htS, hi⟩, htS⟩, fun ⟨⟨_, hi⟩, htS⟩ => ⟨htS, hi⟩⟩

theorem HasSideCaps.subset {S T : Finset α} (hT : IsDesignatedAntichain T) {ℓ r : ℕ}
    (hcaps : HasSideCaps T ℓ r) (hST : S ⊆ T) : HasSideCaps S ℓ r := by
  classical
  refine ⟨fun d hd => ?_, fun u hu => ?_⟩
  · rw [omissionSet_subset_eq_inter hST]
    exact (card_le_card inter_subset_left).trans (hcaps.1 d (lowerDist_subset_of_subset hT hST hd))
  · rw [omissionSet_subset_eq_inter hST]
    exact (card_le_card inter_subset_left).trans (hcaps.2 u (upperDist_subset_of_subset hT hST hu))

end AntichainDefs

section SignedBiasAndBalance

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- Signed orientation indicator `+1` if `x` precedes `y` in `L`, else `-1`. -/
noncomputable def signOf (L : LinExt α) (x y : α) : ℝ := by
  classical
  exact if L.Before x y then 1 else -1

/-- Signed orientation bias `P[x ≺ y] - P[y ≺ x] = 2 P[x ≺ y] - 1`. -/
noncomputable def signedBias (x y : α) : ℝ :=
  prob (fun L : LinExt α => L.Before x y) - prob (fun L : LinExt α => L.Before y x)

/-- `T` has a pair whose worse orientation probability is at least `m`. -/
def HasBalanceMargin (T : Finset α) (m : ℝ) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧
    m ≤ prob (fun L : LinExt α => L.Before x y) ∧
    m ≤ prob (fun L : LinExt α => L.Before y x)

/-- `T` has a strictly balanced pair (both orientation probabilities strictly exceed `1/3`). -/
def HasStrictBalance (T : Finset α) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧
    (1 : ℝ) / 3 < prob (fun L : LinExt α => L.Before x y) ∧
    (1 : ℝ) / 3 < prob (fun L : LinExt α => L.Before y x)

theorem hasStrictBalance_of_margin {T : Finset α} {m : ℝ} (hm : (1 : ℝ) / 3 < m)
    (h : HasBalanceMargin T m) : HasStrictBalance T := by
  obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := h
  exact ⟨x, hx, y, hy, hne, lt_of_lt_of_le hm h1, lt_of_lt_of_le hm h2⟩

theorem HasBalanceMargin.mono {S T : Finset α} {m : ℝ} (hST : S ⊆ T)
    (h : HasBalanceMargin S m) : HasBalanceMargin T m := by
  obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := h
  exact ⟨x, hST hx, y, hST hy, hne, h1, h2⟩

theorem HasStrictBalance.mono {S T : Finset α} (hST : S ⊆ T)
    (h : HasStrictBalance S) : HasStrictBalance T := by
  obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := h
  exact ⟨x, hST hx, y, hST hy, hne, h1, h2⟩

theorem signedBias_skew (x y : α) : signedBias y x = -signedBias x y := by
  unfold signedBias; ring

theorem signedBias_eq_two_mul_sub_one {x y : α} (hne : x ≠ y) :
    signedBias x y = 2 * prob (fun L : LinExt α => L.Before x y) - 1 := by
  have hsum := prob_before_add (α := α) hne
  unfold signedBias
  linarith

theorem prob_before_of_signedBias {x y : α} (hne : x ≠ y) :
    prob (fun L : LinExt α => L.Before x y) = (1 + signedBias x y) / 2 ∧
    prob (fun L : LinExt α => L.Before y x) = (1 - signedBias x y) / 2 := by
  have h1 := signedBias_eq_two_mul_sub_one hne
  have hsum := prob_before_add (α := α) hne
  constructor <;> linarith

theorem margin_of_abs_signedBias_le {T : Finset α} {x y : α} (hx : x ∈ T) (hy : y ∈ T)
    (hne : x ≠ y) {θ : ℝ} (h : |signedBias x y| ≤ θ) :
    HasBalanceMargin T ((1 - θ) / 2) := by
  obtain ⟨h1, h2⟩ := prob_before_of_signedBias hne
  have habs := abs_le.1 h
  refine ⟨x, hx, y, hy, hne, ?_, ?_⟩ <;> linarith

theorem prob_eq_sum_indicator [Fintype (LinExt α)] (E : LinExt α → Prop) [DecidablePred E] :
    prob E = (∑ L : LinExt α, if E L then (1 : ℝ) else 0) / (Fintype.card (LinExt α) : ℝ) := by
  unfold prob
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.sum_boole]

theorem signedBias_eq_avg_sign [Fintype (LinExt α)] {x y : α} (hne : x ≠ y) :
    signedBias x y = (∑ L : LinExt α, signOf L x y) / (Fintype.card (LinExt α) : ℝ) := by
  classical
  have h1 := prob_eq_sum_indicator (α := α) (fun L => L.Before x y)
  have h2 := prob_eq_sum_indicator (α := α) (fun L => L.Before y x)
  unfold signedBias
  rw [h1, h2, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun L _ => ?_
  unfold signOf
  by_cases hxy : L.Before x y
  · have hyx : ¬ L.Before y x := L.before_asymm hxy
    simp [hxy, hyx]
  · have hyx : L.Before y x := (L.before_or_before hne).resolve_left hxy
    simp [hxy, hyx]

theorem signOf_triangle_le_one (L : LinExt α) (a b c : α) :
    signOf L a b + signOf L b c + signOf L c a ≤ 1 := by
  unfold signOf
  by_cases h1 : L.Before a b
  · by_cases h2 : L.Before b c
    · have h3 : ¬ L.Before c a := L.before_asymm (L.before_trans h1 h2)
      simp [h1, h2, h3]
    · simp only [h1, h2, ↓reduceIte]
      split_ifs <;> norm_num
  · simp only [h1, ↓reduceIte]
    split_ifs <;> norm_num

/-- Event `E` is unbiased (uniform in pairwise order) on `T` if every distinct pair in `T`
appears in both orientations equally often inside `E`. -/
def UnbiasedOn (T : Finset α) (E : LinExt α → Prop) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
    Nat.card {L : LinExt α // E L ∧ L.Before x y} =
      Nat.card {L : LinExt α // E L ∧ L.Before y x}

/-- Directed triangle bound: if `E` is unbiased on `T` with `β = prob E`, then the sum of signed
biases around any 3-cycle in `T` is at most `1 - β`. -/
theorem signedBias_triangle_le {T : Finset α} {E : LinExt α → Prop}
    (hunb : UnbiasedOn T E) {a b c : α} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    signedBias a b + signedBias b c + signedBias c a ≤ 1 - prob E := by
  classical
  let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
  have hpos : (0 : ℝ) < Fintype.card (LinExt α) := by
    rw [← Nat.card_eq_fintype_card]; exact_mod_cast card_linExt_pos (α := α)
  have hunb_sum : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∑ L : LinExt α, (if E L then signOf L x y else 0) = 0 := by
    intro x hx y hy hne
    have hcard := hunb x hx y hy hne
    have h1 : (∑ L : LinExt α, if E L ∧ L.Before x y then (1 : ℝ) else 0) =
        (Nat.card {L : LinExt α // E L ∧ L.Before x y} : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [Finset.sum_boole]
    have h2 : (∑ L : LinExt α, if E L ∧ L.Before y x then (1 : ℝ) else 0) =
        (Nat.card {L : LinExt α // E L ∧ L.Before y x} : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [Finset.sum_boole]
    have hdiff : ∑ L : LinExt α, (if E L then signOf L x y else 0) =
        (∑ L : LinExt α, if E L ∧ L.Before x y then (1 : ℝ) else 0) -
        (∑ L : LinExt α, if E L ∧ L.Before y x then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L _ => ?_
      unfold signOf
      by_cases hE : E L
      · by_cases hxy : L.Before x y
        · have hyx : ¬ L.Before y x := L.before_asymm hxy
          simp [hE, hxy, hyx]
        · have hyx : L.Before y x := (L.before_or_before hne).resolve_left hxy
          simp [hE, hxy, hyx]
      · simp [hE]
    rw [hdiff, h1, h2, hcard, sub_self]
  rw [signedBias_eq_avg_sign hab, signedBias_eq_avg_sign hbc, signedBias_eq_avg_sign hca,
    prob_eq_sum_indicator E]
  have hone : (1 : ℝ) = (∑ _L : LinExt α, (1 : ℝ)) / Fintype.card (LinExt α) := by
    simp [div_self hpos.ne']
  rw [← add_div, ← add_div]
  conv_rhs => arg 1; rw [hone]
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  have hsplit : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∑ L : LinExt α, signOf L x y = ∑ L : LinExt α, if E L then 0 else signOf L x y := by
    intro x hx y hy hne
    have h0 := hunb_sum x hx y hy hne
    have hadd : ∑ L : LinExt α, signOf L x y =
        (∑ L : LinExt α, if E L then signOf L x y else 0) +
        (∑ L : LinExt α, if E L then 0 else signOf L x y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun L _ => ?_
      split_ifs <;> ring
    linarith
  rw [hsplit a ha b hb hab, hsplit b hb c hc hbc, hsplit c hc a ha hca,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun L _ => ?_
  by_cases hE : E L
  · simp [hE]
  · simp only [hE, ↓reduceIte, sub_zero]
    exact signOf_triangle_le_one L a b c

/-- **Majority-Tournament Reduction**: given an event `E` unbiased on `T` and any threshold `θ`
with `1 - prob E ≤ 3 * θ`, either `T` has a pair with balance margin `(1 - θ) / 2` or there is a
canonical transitive ordering `σ : Fin T.card ≃ T` with `θ < signedBias (σ i) (σ j)` for all
`i < j`. -/
theorem exists_canonical_order_or_margin {T : Finset α} {E : LinExt α → Prop}
    (hunb : UnbiasedOn T E) {θ : ℝ} (hθ : 1 - prob E ≤ 3 * θ) :
    HasBalanceMargin T ((1 - θ) / 2) ∨
      ∃ σ : Fin T.card ≃ T, ∀ i j : Fin T.card, i < j → θ < signedBias (σ i).1 (σ j).1 := by
  classical
  by_cases hbal : HasBalanceMargin T ((1 - θ) / 2)
  · exact Or.inl hbal
  · right
    have hall : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → θ < |signedBias x y| := by
      intro x hx y hy hne
      by_contra hle
      push Not at hle
      exact hbal (margin_of_abs_signedBias_le hx hy hne hle)
    let maj (x y : T) : Prop := θ < signedBias x.1 y.1
    have hθ_nonneg : 0 ≤ θ := by
      have hp := prob_le_one E; linarith
    have htour : ∀ x y : T, x ≠ y → maj x y ∨ maj y x := by
      intro x y hne
      have hgt := hall x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
      rcases le_or_gt 0 (signedBias x.1 y.1) with h0 | h0
      · left; rwa [abs_of_nonneg h0] at hgt
      · right
        have hskew : signedBias y.1 x.1 = -signedBias x.1 y.1 := signedBias_skew x.1 y.1
        dsimp only [maj]; rw [hskew]; rwa [abs_of_neg h0] at hgt
    have hasymm : ∀ x y : T, maj x y → ¬ maj y x := by
      intro x y h1 h2
      have hskew := signedBias_skew x.1 y.1
      dsimp only [maj] at h1 h2
      linarith
    have htrans : ∀ x y z : T, maj x y → maj y z → maj x z := by
      intro x y z hxy hyz
      have hxz_ne : x ≠ z := by
        rintro rfl; exact hasymm x y hxy hyz
      rcases htour x z hxz_ne with hxz | hzx
      · exact hxz
      · have hxy_ne : x.1 ≠ y.1 := by
          intro h; apply hasymm x y hxy; dsimp only [maj] at hxy ⊢; rw [h] at hxy ⊢; exact hxy
        have hyz_ne : y.1 ≠ z.1 := by
          intro h; apply hasymm y z hyz; dsimp only [maj] at hyz ⊢; rw [h] at hyz ⊢; exact hyz
        have hzx_ne : z.1 ≠ x.1 := fun h => hxz_ne (Subtype.ext h.symm)
        have htri := signedBias_triangle_le hunb x.2 y.2 z.2 hxy_ne hyz_ne hzx_ne
        dsimp only [maj] at hxy hyz hzx
        linarith
    let indeg (x : T) : ℕ := (Finset.univ.filter fun y : T => maj y x).card
    have hindeg_lt : ∀ x y : T, maj x y → indeg x < indeg y := by
      intro x y hxy
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩, ?_⟩
        intro hx
        exact hasymm x x (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx).2
      · intro z hz
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, htrans z x y (Finset.mem_filter.1 hz).2 hxy⟩
    have hindeg_bound : ∀ x : T, indeg x < T.card := by
      intro x
      have hsub : Finset.univ.filter (fun y : T => maj y x) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨x, Finset.mem_univ _, ?_⟩
        intro hx
        exact hasymm x x (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx).2
      have hlt := Finset.card_lt_card hsub
      simpa only [Finset.card_univ, Fintype.card_coe] using hlt
    let f : T → Fin T.card := fun x => ⟨indeg x, hindeg_bound x⟩
    have hfinj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      rcases htour x y hne with h | h
      · have hlt := hindeg_lt x y h
        have heq : indeg x = indeg y := congrArg Fin.val hxy
        omega
      · have hlt := hindeg_lt y x h
        have heq : indeg x = indeg y := congrArg Fin.val hxy
        omega
    have hcard_eq : Fintype.card T = Fintype.card (Fin T.card) := by simp
    let e : T ≃ Fin T.card := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
      ⟨hfinj, hcard_eq⟩)
    refine ⟨e.symm, fun i j hij => ?_⟩
    have hne : e.symm i ≠ e.symm j := fun h => hij.ne (e.symm.injective h)
    rcases htour (e.symm i) (e.symm j) hne with h | h
    · exact h
    · have hlt := hindeg_lt (e.symm j) (e.symm i) h
      have hi : indeg (e.symm i) = i.val := congrArg Fin.val (e.apply_symm_apply i)
      have hj : indeg (e.symm j) = j.val := congrArg Fin.val (e.apply_symm_apply j)
      omega

end SignedBiasAndBalance

section TwinAndDual

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- **Twin Fairness**: if two distinct elements `a, b ∈ T` of a designated antichain have
identical outside comparability profiles, swapping them is an involution on `LinExt α`, so
`P[a ≺ b] = 1/2`. -/
theorem twin_prob_before_eq_half {T : Finset α} (hT : IsDesignatedAntichain T)
    {a b : α} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b)
    (htwin : ∀ x ∉ T, (x < a ↔ x < b) ∧ (a < x ↔ b < x)) :
    prob (fun L : LinExt α => L.Before a b) = 1 / 2 := by
  classical
  let sw : α ≃ α := Equiv.swap a b
  have hsw_mono : ∀ x y : α, x < y → sw x < sw y := by
    intro x y hxy
    by_cases hxa : x = a
    · rw [hxa] at hxy ⊢
      have hyT : y ∉ T := fun hyT => hT.not_le ha hyT hxy.ne hxy.le
      have hyb : y ≠ b := fun h => hyT (h ▸ hb)
      have hya : y ≠ a := hxy.ne'
      simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact (htwin y hyT).2.1 hxy
    · by_cases hxb : x = b
      · rw [hxb] at hxy ⊢
        have hyT : y ∉ T := fun hyT => hT.not_le hb hyT hxy.ne hxy.le
        have hya : y ≠ a := fun h => hyT (h ▸ ha)
        have hyb : y ≠ b := hxy.ne'
        simp only [sw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact (htwin y hyT).2.2 hxy
      · by_cases hya : y = a
        · rw [hya] at hxy ⊢
          have hxT : x ∉ T := fun hxT => hT.not_le hxT ha hxy.ne hxy.le
          simp only [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_left]
          exact (htwin x hxT).1.1 hxy
        · by_cases hyb : y = b
          · rw [hyb] at hxy ⊢
            have hxT : x ∉ T := fun hxT => hT.not_le hxT hb hxy.ne hxy.le
            simp only [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_right]
            exact (htwin x hxT).1.2 hxy
          · simp only [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb,
              Equiv.swap_apply_of_ne_of_ne hya hyb]
            exact hxy
  let flipL (L : LinExt α) : LinExt α :=
    ⟨sw.trans L.1, fun x y hxy => L.2 (hsw_mono x y hxy)⟩
  have hflip_invol : ∀ L : LinExt α, flipL (flipL L) = L := by
    intro L; apply Subtype.ext; apply Equiv.ext; intro x
    simp [flipL, sw]
  have hflip_before : ∀ L : LinExt α, (flipL L).Before a b ↔ L.Before b a := by
    intro L; simp [flipL, LinExt.Before, sw]
  let e : {L : LinExt α // L.Before a b} ≃ {L : LinExt α // L.Before b a} :=
    { toFun := fun L => ⟨flipL L.1, (hflip_before (flipL L.1)).1 (by rw [hflip_invol]; exact L.2)⟩
      invFun := fun L => ⟨flipL L.1, (hflip_before L.1).2 L.2⟩
      left_inv := fun L => Subtype.ext (hflip_invol L.1)
      right_inv := fun L => Subtype.ext (hflip_invol L.1) }
  have heq : prob (fun L : LinExt α => L.Before a b) = prob (fun L : LinExt α => L.Before b a) := by
    unfold prob; rw [Nat.card_congr e]
  have hsum := prob_before_add (α := α) hne
  linarith

/-- Reversing a linear extension maps `LinExt α` bijectively to `LinExt αᵒᵈ`. -/
def linExtDualEquiv : LinExt α ≃ LinExt αᵒᵈ where
  toFun L :=
    ⟨(OrderDual.ofDual.trans L.1).trans Fin.revPerm, fun x y hxy => by
      have hlt : OrderDual.ofDual y < OrderDual.ofDual x := hxy
      exact Fin.rev_lt_rev.2 (L.2 hlt)⟩
  invFun L :=
    ⟨(OrderDual.toDual.trans L.1).trans Fin.revPerm, fun x y hxy => by
      have hlt : OrderDual.toDual y < OrderDual.toDual x := hxy
      exact Fin.rev_lt_rev.2 (L.2 hlt)⟩
  left_inv L := by
    apply Subtype.ext; apply Equiv.ext; intro x
    change Fin.rev (Fin.rev (L.1 x)) = L.1 x
    exact Fin.rev_rev _
  right_inv L := by
    apply Subtype.ext; apply Equiv.ext; intro x
    change Fin.rev (Fin.rev (L.1 x)) = L.1 x
    exact Fin.rev_rev _

theorem prob_before_dual (x y : α) :
    prob (fun L : LinExt αᵒᵈ => L.Before (OrderDual.toDual y) (OrderDual.toDual x)) =
      prob (fun L : LinExt α => L.Before x y) := by
  unfold prob
  have h1 : Nat.card (LinExt αᵒᵈ) = Nat.card (LinExt α) :=
    (Nat.card_congr linExtDualEquiv).symm
  have h2 : Nat.card {L : LinExt αᵒᵈ // L.Before (OrderDual.toDual y) (OrderDual.toDual x)} =
      Nat.card {L : LinExt α // L.Before x y} := by
    refine (Nat.card_congr ?_).symm
    exact
      { toFun := fun L => ⟨linExtDualEquiv L.1, by
          change Fin.rev (L.1.1 y) < Fin.rev (L.1.1 x)
          exact Fin.rev_lt_rev.2 L.2⟩
        invFun := fun L => ⟨linExtDualEquiv.symm L.1, by
          change Fin.rev (L.1.1 (OrderDual.toDual x)) < Fin.rev (L.1.1 (OrderDual.toDual y))
          exact Fin.rev_lt_rev.2 L.2⟩
        left_inv := fun L => Subtype.ext (linExtDualEquiv.symm_apply_apply L.1)
        right_inv := fun L => Subtype.ext (linExtDualEquiv.apply_symm_apply L.1) }
  rw [h1, h2]

theorem hasBalanceMargin_of_dual {T : Finset α} {m : ℝ}
    (h : HasBalanceMargin (T.map OrderDual.toDual.toEmbedding) m) :
    HasBalanceMargin T m := by
  obtain ⟨x', hx', y', hy', hne', h1, h2⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hy'
  have hne : x ≠ y := fun h => hne' (congrArg OrderDual.toDual h)
  simp only [Equiv.coe_toEmbedding] at h1 h2
  rw [prob_before_dual] at h1 h2
  exact ⟨x, hx, y, hy, hne, h2, h1⟩

omit [Fintype α] in
theorem isDesignatedAntichain_dual {T : Finset α} (hT : IsDesignatedAntichain T) :
    IsDesignatedAntichain (T.map OrderDual.toDual.toEmbedding) := by
  intro x' hx' y' hy' hne'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hy'
  have hi := hT.incomp hx hy (fun h => hne' (congrArg OrderDual.toDual h))
  exact ⟨hi.2, hi.1⟩

theorem hasSideCaps_dual {T : Finset α} {ℓ r : ℕ} (hcaps : HasSideCaps T ℓ r) :
    HasSideCaps (T.map OrderDual.toDual.toEmbedding) r ℓ := by
  classical
  have hom : ∀ x : α,
      (omissionSet (T.map OrderDual.toDual.toEmbedding) (OrderDual.toDual x)).card =
        (omissionSet T x).card := by
    intro x
    have heq : omissionSet (T.map OrderDual.toDual.toEmbedding) (OrderDual.toDual x) =
        (omissionSet T x).map OrderDual.toDual.toEmbedding := by
      ext t'
      simp only [mem_omissionSet, Finset.mem_map]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hi⟩
        exact ⟨t, ⟨ht, hi.2, hi.1⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hi⟩, rfl⟩
        exact ⟨⟨t, ht, rfl⟩, hi.2, hi.1⟩
    rw [heq, Finset.card_map]
  refine ⟨fun d' hd' => ?_, fun u' hu' => ?_⟩
  · obtain ⟨hdnot, t', ht', hlt⟩ := mem_lowerDist.1 hd'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ht'
    have hu : OrderDual.ofDual d' ∈ upperDist T := by
      refine mem_upperDist.2 ⟨fun h => hdnot (Finset.mem_map.2 ⟨_, h, rfl⟩), t, ht, hlt⟩
    have hcard := hom (OrderDual.ofDual d')
    rw [OrderDual.toDual_ofDual] at hcard
    rw [hcard]
    exact hcaps.2 (OrderDual.ofDual d') hu
  · obtain ⟨hunot, t', ht', hlt⟩ := mem_upperDist.1 hu'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ht'
    have hd : OrderDual.ofDual u' ∈ lowerDist T := by
      refine mem_lowerDist.2 ⟨fun h => hunot (Finset.mem_map.2 ⟨_, h, rfl⟩), t, ht, hlt⟩
    have hcard := hom (OrderDual.ofDual u')
    rw [OrderDual.toDual_ofDual] at hcard
    rw [hcard]
    exact hcaps.1 (OrderDual.ofDual u') hd

end TwinAndDual

end DesignatedAntichainBalance
