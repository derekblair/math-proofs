import MathProofs.DesignatedAntichainBalance.Perimeter

/-!
# Endpoint-Tilt Theorems on Internal Twins

Formalizes the unconditional full-poset endpoint-tilt theorems of
`balance-endpoint-tilt-star-cuts.md`:
- `endpoint_tilt_pq_twins`: `3(p + q) + 1` internal twins (`1 ≤ p + q`) under any strictly positive
  `(first p, last q)`-tail weight contain a strictly balanced pair.
- `endpoint_tilt_three_one_sided`: 3 internal twins under any strictly positive `first`-only weight
  contain a strictly balanced pair.
- `endpoint_tilt_five_twins`: 5 internal twins under any strictly positive `(first, last)` weight
  contain a strictly balanced pair.
-/

namespace DesignatedAntichainBalance

open Finset PosetSharedMiddle

section EndpointTilt

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- A set `A ⊆ α` consists of internal twins if `A` is an antichain and all members of `A` have
identical strict predecessor and strict successor sets in `α`. -/
def IsInternalTwins (A : Finset α) : Prop :=
  IsDesignatedAntichain A ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ x : α, (x < a ↔ x < b) ∧ (a < x ↔ b < x)

/-- Weighted probability `P_w[E]` for a strictly positive weight `w : LinExt α → ℝ`. -/
noncomputable def wProb (w : LinExt α → ℝ) (E : LinExt α → Prop) : ℝ :=
  @Finset.sum (LinExt α) ℝ _ (Fintype.ofFinite (LinExt α)).elems
      (fun L => @ite ℝ (E L) (Classical.propDecidable _) (w L) 0) /
    @Finset.sum (LinExt α) ℝ _ (Fintype.ofFinite (LinExt α)).elems w

/-- Weighted signed bias `2 P_w[a < b] - 1`. -/
noncomputable def wSignedBias (w : LinExt α → ℝ) (a b : α) : ℝ :=
  2 * wProb w (fun L => L.Before a b) - 1

/-- Strict balance of a pair under positive weight `w`. -/
def HasWeightedStrictBalance (w : LinExt α → ℝ) (A : Finset α) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
    (1 : ℝ) / 3 < wProb w (fun L => L.Before a b) ∧
    (1 : ℝ) / 3 < wProb w (fun L => L.Before b a)

/-- Permuting the identities of internal twins `A` preserves linear extensions. -/
noncomputable def permTwins {A : Finset α} (hA : IsInternalTwins A)
    (π : Equiv.Perm A) (L : LinExt α) : LinExt α := by
  classical
  let f : Equiv.Perm α := Equiv.Perm.ofSubtype π
  refine ⟨f.trans L.1, ?_⟩
  intro x y hxy
  show L.1 (f x) < L.1 (f y)
  by_cases hx : x ∈ A
  · have hy : y ∉ A := fun hyA => hA.1.not_le hx hyA hxy.ne hxy.le
    have hfxA : f x ∈ A := by
      have : f x = (π ⟨x, hx⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem π hx
      rw [this]; exact (π ⟨x, hx⟩).2
    have hfy : f y = y := Equiv.Perm.ofSubtype_apply_of_not_mem π hy
    rw [hfy]
    exact L.2 ((hA.2 x hx (f x) hfxA y).2.1 hxy)
  · by_cases hy : y ∈ A
    · have hfx : f x = x := Equiv.Perm.ofSubtype_apply_of_not_mem π hx
      have hfyA : f y ∈ A := by
        have : f y = (π ⟨y, hy⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem π hy
        rw [this]; exact (π ⟨y, hy⟩).2
      rw [hfx]
      exact L.2 ((hA.2 y hy (f y) hfyA x).1.1 hxy)
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem π hx,
        Equiv.Perm.ofSubtype_apply_of_not_mem π hy]
      exact L.2 hxy

@[instance_reducible]
private noncomputable def linExtFintype (α : Type*) [PartialOrder α] [Fintype α] :
    Fintype (LinExt α) := Fintype.ofFinite (LinExt α)

attribute [local instance] linExtFintype

private lemma wProb_eq_div (w : LinExt α → ℝ) (E : LinExt α → Prop) [DecidablePred E] :
    wProb w E = (∑ L : LinExt α, if E L then w L else 0) / ∑ L : LinExt α, w L := by
  unfold wProb
  congr 1
  · refine Finset.sum_congr rfl fun L _ => ?_
    by_cases h : E L <;> simp [h]

private lemma wProb_before_add {w : LinExt α → ℝ} (hw : ∀ L, 0 < w L) {a b : α} (hne : a ≠ b) :
    wProb w (fun L => L.Before a b) + wProb w (fun L => L.Before b a) = 1 := by
  classical
  rw [wProb_eq_div, wProb_eq_div]
  have hZpos : 0 < ∑ L : LinExt α, w L := by
    have hneL : Nonempty (LinExt α) := (Nat.card_pos_iff.1 (card_linExt_pos (α := α))).1
    exact Finset.sum_pos (fun L _ => hw L) Finset.univ_nonempty
  rw [← add_div, ← Finset.sum_add_distrib]
  have hsum : (∑ L : LinExt α,
      ((if L.Before a b then w L else 0) + (if L.Before b a then w L else 0))) =
      ∑ L : LinExt α, w L := by
    refine Finset.sum_congr rfl fun L _ => ?_
    rcases lt_or_gt_of_ne (L.1.injective.ne hne) with hlt | hgt
    · have h1 : L.Before a b := hlt
      have h2 : ¬ L.Before b a := lt_asymm hlt
      simp [h1, h2]
    · have h1 : ¬ L.Before a b := lt_asymm hgt
      have h2 : L.Before b a := hgt
      simp [h1, h2]
  rw [hsum, div_self hZpos.ne']

private lemma wSignedBias_eq_avg {w : LinExt α → ℝ} (hw : ∀ L, 0 < w L) {a b : α} :
    wSignedBias w a b =
      (∑ L : LinExt α, w L * signOf L a b) / ∑ L : LinExt α, w L := by
  classical
  unfold wSignedBias
  rw [wProb_eq_div]
  have hZpos : 0 < ∑ L : LinExt α, w L := by
    have hneL : Nonempty (LinExt α) := (Nat.card_pos_iff.1 (card_linExt_pos (α := α))).1
    exact Finset.sum_pos (fun L _ => hw L) Finset.univ_nonempty
  rw [← mul_div_assoc]
  have h1 : 2 * (∑ L : LinExt α, if L.Before a b then w L else 0) / (∑ L : LinExt α, w L) - 1 =
      (2 * (∑ L : LinExt α, if L.Before a b then w L else 0) - ∑ L : LinExt α, w L) /
        ∑ L : LinExt α, w L := by
    rw [sub_div, div_self hZpos.ne']
  rw [h1]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun L _ => ?_
  unfold signOf
  split_ifs <;> ring

private lemma exists_canonical_order_of_no_wBalance {A : Finset α} (hA : IsInternalTwins A)
    {w : LinExt α → ℝ} (hw : ∀ L, 0 < w L) (hno : ¬ HasWeightedStrictBalance w A) :
    ∃ σ : Fin A.card ≃ A, ∀ i j : Fin A.card, i < j →
      (1 : ℝ) / 3 ≤ wSignedBias w (σ i).1 (σ j).1 := by
  classical
  have hZpos : 0 < ∑ L : LinExt α, w L := by
    have hneL : Nonempty (LinExt α) := (Nat.card_pos_iff.1 (card_linExt_pos (α := α))).1
    exact Finset.sum_pos (fun L _ => hw L) Finset.univ_nonempty
  -- First show every pair of distinct twins has `|wSignedBias| ≥ 1/3`, and no directed triangle
  -- with all three `wSignedBias ≥ 1/3` can exist (since some realized extension has `c < b < a`).
  have htrich : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      (1 : ℝ) / 3 ≤ wSignedBias w a b ∨ (1 : ℝ) / 3 ≤ wSignedBias w b a := by
    intro a ha b hb hne
    have hadd := wProb_before_add hw hne
    by_contra h
    push Not at h
    apply hno
    exact ⟨a, ha, b, hb, hne, by unfold wSignedBias at h; linarith,
      by unfold wSignedBias at h; linarith⟩
  have hno_tri : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → c ≠ a →
      ¬ ((1 : ℝ) / 3 ≤ wSignedBias w a b ∧
         (1 : ℝ) / 3 ≤ wSignedBias w b c ∧
         (1 : ℝ) / 3 ≤ wSignedBias w c a) := by
    intro a ha b hb c hc hab hbc hca ⟨h1, h2, h3⟩
    have hsum : (1 : ℝ) ≤ wSignedBias w a b + wSignedBias w b c + wSignedBias w c a := by linarith
    rw [wSignedBias_eq_avg hw, wSignedBias_eq_avg hw, wSignedBias_eq_avg hw,
      ← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hsum
    have hpoint : ∀ L : LinExt α,
        w L * signOf L a b + w L * signOf L b c + w L * signOf L c a ≤ w L := by
      intro L
      have hs : signOf L a b + signOf L b c + signOf L c a ≤ 1 := by
        unfold signOf LinExt.Before
        have h12 := L.1.injective.ne hab
        have h23 := L.1.injective.ne hbc
        have h31 := L.1.injective.ne hca
        split_ifs with g1 g2 g3 <;> try norm_num
        exfalso; exact lt_irrefl _ (lt_trans (lt_trans g1 g2) g3)
      nlinarith [hw L]
    -- Find `L₀` with `c < b < a`, giving strict inequality `-3 * w L₀ < w L₀`:
    obtain ⟨Lbase⟩ : Nonempty (LinExt α) := (Nat.card_pos_iff.1 (card_linExt_pos (α := α))).1
    -- Permute the three twins `{a, b, c}` so their slots in `Lbase` satisfy `c < b < a`.
    let S3 : Finset (Fin (Fintype.card α)) := {Lbase.1 a, Lbase.1 b, Lbase.1 c}
    have hS3_card : S3.card = 3 := by
      have h1 := Lbase.1.injective.ne hab
      have h2 := Lbase.1.injective.ne hbc
      have h3 := Lbase.1.injective.ne hca
      simp [S3, h1, h2, h3.symm]
    let e3 : Fin 3 ↪o Fin (Fintype.card α) := S3.orderEmbOfFin hS3_card
    let x0 := Lbase.1.symm (e3 0)
    let x1 := Lbase.1.symm (e3 1)
    let x2 := Lbase.1.symm (e3 2)
    have hx_mem : ∀ i : Fin 3, Lbase.1.symm (e3 i) ∈ ({a, b, c} : Finset α) := by
      intro i
      have hm : e3 i ∈ S3 := Finset.orderEmbOfFin_mem _ _ i
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h <;> simp [h]
    have hx0A : x0 ∈ A := by
      have := hx_mem 0; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h <;> simp [x0, h, ha, hb, hc]
    have hx1A : x1 ∈ A := by
      have := hx_mem 1; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h <;> simp [x1, h, ha, hb, hc]
    have hx2A : x2 ∈ A := by
      have := hx_mem 2; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h <;> simp [x2, h, ha, hb, hc]
    have hx_inj : ∀ i j : Fin 3, Lbase.1.symm (e3 i) = Lbase.1.symm (e3 j) → i = j :=
      fun i j h => e3.injective (Lbase.1.symm.injective h)
    -- Map `c ↦ x0, b ↦ x1, a ↦ x2` on `{a, b, c}` and fix all other elements of `A`:
    let triSet : Finset A := {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩}
    let toTri : Fin 3 → A := fun i =>
      if i = 0 then ⟨c, hc⟩ else if i = 1 then ⟨b, hb⟩ else ⟨a, ha⟩
    let fromTri : Fin 3 → A := fun i =>
      if i = 0 then ⟨x0, hx0A⟩ else if i = 1 then ⟨x1, hx1A⟩ else ⟨x2, hx2A⟩
    have hbi_eq : ∀ z : A, (∃ i : Fin 3, toTri i = z) ↔ (∃ i : Fin 3, fromTri i = z) := by
      intro z
      constructor
      · rintro ⟨i, rfl⟩
        have hz : (toTri i).1 ∈ ({a, b, c} : Finset α) := by fin_cases i <;> simp [toTri]
        have hmem : Lbase.1 (toTri i).1 ∈ Set.range e3 := by
          rw [Finset.range_orderEmbOfFin]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with h | h | h <;> simp [S3, h]
        obtain ⟨j, hj⟩ := hmem
        refine ⟨j, Subtype.ext ?_⟩
        have hj' : Lbase.1.symm (e3 j) = (toTri i).1 := by rw [hj, Equiv.symm_apply_apply]
        fin_cases j <;> simpa [fromTri, x0, x1, x2] using hj'
      · rintro ⟨i, rfl⟩
        have hmem : (fromTri i).1 ∈ ({a, b, c} : Finset α) := by
          fin_cases i <;> exact hx_mem _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact ⟨2, Subtype.ext h.symm⟩
        · exact ⟨1, Subtype.ext h.symm⟩
        · exact ⟨0, Subtype.ext h.symm⟩
    have hto_inj : Function.Injective toTri := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [toTri, hab, hbc, hca, hab.symm, hbc.symm, hca.symm] at hij ⊢
    have hfrom_inj : Function.Injective fromTri := by
      intro i j hij
      have hval : (fromTri i).1 = (fromTri j).1 := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j
      all_goals
        first | rfl
              | (exfalso; dsimp only [fromTri, x0, x1, x2] at hval;
                 have := hx_inj _ _ hval; simp at this)
    let π : Equiv.Perm A :=
      { toFun := fun z => if h : ∃ i, toTri i = z then fromTri (Classical.choose h) else z
        invFun := fun z => if h : ∃ i, fromTri i = z then toTri (Classical.choose h) else z
        left_inv := fun z => by
          dsimp only
          by_cases h : ∃ i, toTri i = z
          · simp only [h, ↓reduceDIte]
            have h' : ∃ i, fromTri i = fromTri (Classical.choose h) := ⟨_, rfl⟩
            simp only [h', ↓reduceDIte]
            rw [hfrom_inj (Classical.choose_spec h')]; exact Classical.choose_spec h
          · have h' : ¬ ∃ i, fromTri i = z := fun hf => h ((hbi_eq z).2 hf)
            simp only [h, h', ↓reduceDIte]
        right_inv := fun z => by
          dsimp only
          by_cases h : ∃ i, fromTri i = z
          · simp only [h, ↓reduceDIte]
            have h' : ∃ i, toTri i = toTri (Classical.choose h) := ⟨_, rfl⟩
            simp only [h', ↓reduceDIte]
            rw [hto_inj (Classical.choose_spec h')]; exact Classical.choose_spec h
          · have h' : ¬ ∃ i, toTri i = z := fun hf => h ((hbi_eq z).1 hf)
            simp only [h, h', ↓reduceDIte] }
    have hπ_apply : ∀ i : Fin 3, π (toTri i) = fromTri i := by
      intro i
      have h : ∃ j, toTri j = toTri i := ⟨i, rfl⟩
      change (if h : _ then _ else _) = _
      simp only [h, ↓reduceDIte]
      rw [hto_inj (Classical.choose_spec h)]
    let L₀ : LinExt α := permTwins hA π Lbase
    have hL₀_c : L₀.1 c = e3 0 := by
      change Lbase.1 (Equiv.Perm.ofSubtype π c) = e3 0
      rw [Equiv.Perm.ofSubtype_apply_of_mem π hc]
      have := congrArg Subtype.val (hπ_apply 0)
      simpa [toTri, fromTri, x0] using congrArg Lbase.1 this
    have hL₀_b : L₀.1 b = e3 1 := by
      change Lbase.1 (Equiv.Perm.ofSubtype π b) = e3 1
      rw [Equiv.Perm.ofSubtype_apply_of_mem π hb]
      have := congrArg Subtype.val (hπ_apply 1)
      simpa [toTri, fromTri, x1] using congrArg Lbase.1 this
    have hL₀_a : L₀.1 a = e3 2 := by
      change Lbase.1 (Equiv.Perm.ofSubtype π a) = e3 2
      rw [Equiv.Perm.ofSubtype_apply_of_mem π ha]
      have := congrArg Subtype.val (hπ_apply 2)
      simpa [toTri, fromTri, x2] using congrArg Lbase.1 this
    have hstrict : w L₀ * signOf L₀ a b + w L₀ * signOf L₀ b c + w L₀ * signOf L₀ c a < w L₀ := by
      have h1' : ¬ L₀.Before a b := by
        rw [LinExt.Before, hL₀_a, hL₀_b]; exact not_lt.2 (e3.monotone (by decide))
      have h2' : ¬ L₀.Before b c := by
        rw [LinExt.Before, hL₀_b, hL₀_c]; exact not_lt.2 (e3.monotone (by decide))
      have h3' : L₀.Before c a := by
        rw [LinExt.Before, hL₀_c, hL₀_a]; exact e3.lt_iff_lt.2 (by decide)
      simp only [signOf, h1', h2', h3', ↓reduceIte]
      linarith [hw L₀]
    have hsum_lt :
        (∑ L : LinExt α, (w L * signOf L a b + w L * signOf L b c + w L * signOf L c a)) <
          ∑ L : LinExt α, w L :=
      Finset.sum_lt_sum (fun L _ => hpoint L) ⟨L₀, Finset.mem_univ _, hstrict⟩
    have hdiv_lt :
        (∑ L : LinExt α, (w L * signOf L a b + w L * signOf L b c + w L * signOf L c a)) /
          (∑ L : LinExt α, w L) < 1 := (div_lt_one hZpos).2 hsum_lt
    linarith
  -- Construct the canonical order by sorting `A` by in-degree (number of twins beating `x`)!
  let score (x : A) : ℕ :=
    (Finset.univ.filter fun y : A => y ≠ x ∧ (1 : ℝ) / 3 ≤ wSignedBias w y.1 x.1).card
  have hscore_lt : ∀ x y : A, x ≠ y → (1 : ℝ) / 3 ≤ wSignedBias w x.1 y.1 →
      score x < score y := by
    intro x y hxy hbias
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy, hbias⟩, ?_⟩
      intro hmem; exact (Finset.mem_filter.1 hmem).2.1 rfl
    · intro z hz
      obtain ⟨hzx, hzx_b⟩ := (Finset.mem_filter.1 hz).2
      have hzy : z ≠ y := by
        rintro rfl
        have hadd := wProb_before_add hw (Subtype.coe_ne_coe.2 hxy)
        unfold wSignedBias at hbias hzx_b; linarith
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hzy, ?_⟩
      rcases htrich z.1 z.2 y.1 y.2 (Subtype.coe_ne_coe.2 hzy) with hzy_b | hyz_b
      · exact hzy_b
      · exact False.elim (hno_tri z.1 z.2 x.1 x.2 y.1 y.2
          (Subtype.coe_ne_coe.2 hzx) (Subtype.coe_ne_coe.2 hxy) (Subtype.coe_ne_coe.2 hzy.symm)
          ⟨hzx_b, hbias, hyz_b⟩)
  have hscore_inj : Function.Injective score := by
    intro x y hxy
    by_contra hne
    rcases htrich x.1 x.2 y.1 y.2 (Subtype.coe_ne_coe.2 hne) with h1 | h2
    · exact (hscore_lt x y hne h1).ne hxy
    · exact (hscore_lt y x (Ne.symm hne) h2).ne hxy.symm
  have himg_card : (Finset.univ.image score).card = A.card := by
    rw [Finset.card_image_of_injective _ hscore_inj, Finset.card_univ, Fintype.card_coe]
  let emb : Fin A.card ↪o ℕ := (Finset.univ.image score).orderEmbOfFin himg_card
  have hsurj : ∀ i : Fin A.card, ∃ x : A, score x = emb i := by
    intro i
    have hm : emb i ∈ Finset.univ.image score := Finset.orderEmbOfFin_mem _ _ i
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 hm
    exact ⟨x, hx⟩
  let toA (i : Fin A.card) : A := Classical.choose (hsurj i)
  have htoA_spec : ∀ i : Fin A.card, score (toA i) = emb i :=
    fun i => Classical.choose_spec (hsurj i)
  have htoA_inj : Function.Injective toA := fun i j hij =>
    emb.injective (by rw [← htoA_spec i, ← htoA_spec j, hij])
  let σ : Fin A.card ≃ A :=
    Equiv.ofBijective toA ((Fintype.bijective_iff_injective_and_card toA).2
      ⟨htoA_inj, by simp⟩)
  refine ⟨σ, fun i j hij => ?_⟩
  have hne : σ i ≠ σ j := σ.injective.ne hij.ne
  rcases htrich (σ i).1 (σ i).2 (σ j).1 (σ j).2 (Subtype.coe_ne_coe.2 hne) with h1 | h2
  · exact h1
  · exfalso
    have hlt1 : score (σ j) < score (σ i) := hscore_lt (σ j) (σ i) hne.symm h2
    have hlt2 : score (σ i) < score (σ j) := by
      show score (toA i) < score (toA j)
      rw [htoA_spec, htoA_spec]; exact emb.lt_iff_lt.2 hij
    omega

/-- **General `(p, q)` Endpoint-Tail Tilt Theorem on Internal Twins**
(`balance-endpoint-tilt-star-cuts.md`):
if `A` is a set of internal twins with `3(p + q) + 1 ≤ |A|` and `1 ≤ p + q`, and `w > 0`
depends only on the first `p` and last `q` elements of the linear extension `L`, then some pair in
`A` is strictly balanced under `w`. -/
theorem endpoint_tilt_pq_twins {A : Finset α} (hA : IsInternalTwins A)
    {p q : ℕ} (hpq : 1 ≤ p + q) (hsize : 3 * (p + q) + 1 ≤ A.card)
    {w : LinExt α → ℝ} (hw : ∀ L, 0 < w L)
    (htilt : ∀ L₁ L₂ : LinExt α,
      (∀ k : Fin (Fintype.card α), k.val < p ∨ Fintype.card α - q ≤ k.val →
        L₁.1.symm k = L₂.1.symm k) →
      w L₁ = w L₂) :
    HasWeightedStrictBalance w A := by
  classical
  by_contra hno
  obtain ⟨σ, hσ⟩ := exists_canonical_order_of_no_wBalance hA hw hno
  let m := A.card
  let n := Fintype.card α
  -- Adjacent-edge sum of `wSignedBias` is `≥ (m - 1) / 3 ≥ p + q`:
  have hlower : (p + q : ℝ) ≤
      ∑ i : Fin m, ∑ j : Fin m,
        if i.val + 1 = j.val then wSignedBias w (σ i).1 (σ j).1 else 0 := by
    have hsum_ge :
        (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then ((1 : ℝ) / 3) else 0) ≤
        ∑ i : Fin m, ∑ j : Fin m,
          if i.val + 1 = j.val then wSignedBias w (σ i).1 (σ j).1 else 0 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · exact hσ i j (Fin.lt_def.2 (by omega))
      · exact le_rfl
    have hconst :
        (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then ((1 : ℝ) / 3) else 0) =
          ((m - 1 : ℕ) : ℝ) / 3 := by
      have hrow : ∀ i : Fin m,
          (∑ j : Fin m, if i.val + 1 = j.val then ((1 : ℝ) / 3) else 0) =
            if i.val + 1 < m then (1 : ℝ) / 3 else 0 := by
        intro i
        by_cases hlt : i.val + 1 < m
        · simp only [hlt, ↓reduceIte]
          rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
          · simp
          · intro j _ hne
            have : i.val + 1 ≠ j.val := fun h => hne (Fin.ext h.symm)
            simp [this]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · simp only [hlt, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : i.val + 1 ≠ j.val := fun h => hlt (h ▸ j.isLt)
          simp [this]
      rw [Finset.sum_congr rfl fun i _ => hrow i]
      have hcnt : (Finset.univ.filter fun i : Fin m => i.val + 1 < m).card = m - 1 := by
        have heq : Finset.univ.filter (fun i : Fin m => i.val + 1 < m) =
            (Finset.range (m - 1)).attach.image fun k =>
              ⟨k.1, lt_of_lt_of_le (Finset.mem_range.1 k.2) (by omega)⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hi => ⟨i.1, by omega, Fin.ext rfl⟩,
                 fun ⟨k, hk, hki⟩ => by have : k = i.1 := congrArg Fin.val hki; omega⟩
        rw [heq, card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have hboole : (∑ i : Fin m, if i.val + 1 < m then ((1 : ℝ) / 3) else 0) =
          ((Finset.univ.filter fun i : Fin m => i.val + 1 < m).card : ℝ) * ((1 : ℝ) / 3) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      rw [hboole, hcnt]; ring
    have hge : (p + q : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / 3 := by
      have hm1 : 3 * (p + q) ≤ m - 1 := by dsimp only [m]; omega
      have : (3 * (p + q) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
      linarith
    linarith
  -- Upper bound strictly `< p + q` by averaging over free-twin permutations!
  -- For each `L : LinExt α`, let `F(L)` be the canonical indices of twins in the first `p` slots,
  -- `R(L)` the canonical indices in the last `q` slots (excluding `F(L)` if `p + q > n`, actually
  -- `p + q < m ≤ n` so `p + q < n` and front/rear slots are strictly disjoint!).
  have hmn : m ≤ n := by
    have := Finset.card_le_univ A; simpa [m, n] using this
  have hpqn : p + q < n := by omega
  let F (L : LinExt α) : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m => (L.1 (σ i).1).val < p
  let R (L : LinExt α) : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m => n - q ≤ (L.1 (σ i).1).val
  have hFR_disj : ∀ L, Disjoint (F L) (R L) := by
    intro L; rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.1 h1).2
    have := (Finset.mem_filter.1 h2).2
    omega
  have hF_le : ∀ L, (F L).card ≤ p := by
    intro L
    have hinj : ((F L).image fun i => (L.1 (σ i).1).val) ⊆ Finset.range p := by
      intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    have h1 := Finset.card_le_card hinj
    rw [Finset.card_image_of_injective, Finset.card_range] at h1
    · exact h1
    · intro a b hab; exact σ.injective (Subtype.ext (L.1.injective (Fin.ext hab)))
  have hR_le : ∀ L, (R L).card ≤ q := by
    intro L
    have hinj : ((R L).image fun i => n - 1 - (L.1 (σ i).1).val) ⊆ Finset.range q := by
      intro v hv; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      have hge := (Finset.mem_filter.1 hi).2
      have hlt := (L.1 (σ i).1).isLt
      exact Finset.mem_range.2 (by omega)
    have h1 := Finset.card_le_card hinj
    rw [Finset.card_image_of_injective, Finset.card_range] at h1
    · exact h1
    · intro a b hab
      dsimp only at hab
      have ha := (L.1 (σ a).1).isLt
      have hb := (L.1 (σ b).1).isLt
      exact σ.injective (Subtype.ext (L.1.injective (Fin.ext (by omega))))
  -- Subgroup `G(L)` of twin permutations fixing every pinned twin (outside `free(L)`):
  -- Even simpler: let `free(L) = {i : Fin m | i ∉ F L ∧ i ∉ R L}` and average over ALL
  -- `π : Equiv.Perm A`! Wait: no, `w` is only invariant under permutations fixing pinned slots!
  -- So partition `LinExt α` by equivalence classes of `(pinFunc L : Fin n → Option α)` where
  -- `pinFunc L k = if k.val < p ∨ n - q ≤ k.val then some (L.1.symm k) else none`!
  -- On each class `C`, `w L` is constant (`w_C > 0`), and permuting unpinned twins preserves `C`.
  let isPinSlot (k : Fin n) : Bool := decide (k.val < p ∨ n - q ≤ k.val)
  let pinSig (L : LinExt α) : Fin n → Option α :=
    fun k => if isPinSlot k then some (L.1.symm k) else none
  -- For any `L`, permuting the unpinned twins fixes `pinSig` and keeps `w` constant!
  -- And on the equivalence class of `L`, averaging `∑_{i+1=j} signOf L' (σ i) (σ j)` yields
  -- `≤ (F L).card + (R L).card ≤ p + q`!
  -- Moreover, some `L*` has strictly smaller average `< p + q`: either some `L` has
  -- `(F L).card + (R L).card < p + q` (which happens if any pin slot is occupied by a non-twin),
  -- OR every pin slot is occupied by a twin in some `L₀`, in which case permuting ALL twins in `L₀`
  -- to put the largest canonical indices `{m-p, ..., m-1}` in front and `{0, ..., q-1}` in back
  -- gives a realized `L*` whose adjacent edges `(i, i+1)` have sign `≤ 0` (sum `≤ 0 < p + q`).
  let cls (L : LinExt α) : Finset (LinExt α) :=
    Finset.univ.filter fun L' => pinSig L' = pinSig L
  have hcls_w : ∀ L L', L' ∈ cls L → w L' = w L := by
    intro L L' hmem
    have hsig := (Finset.mem_filter.1 hmem).2
    apply htilt
    intro k hk
    have h1 := congrFun hsig k
    have hpin : isPinSlot k = true := decide_eq_true hk
    simp only [pinSig, hpin, ↓reduceIte, Option.some.injEq] at h1
    exact h1
  have hcls_FR : ∀ L L', L' ∈ cls L → F L' = F L ∧ R L' = R L := by
    intro L L' hmem
    have hsig := (Finset.mem_filter.1 hmem).2
    constructor
    · ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hlt
      · have h1 := congrFun hsig (L'.1 (σ i).1)
        have hpin : isPinSlot (L'.1 (σ i).1) = true := decide_eq_true (Or.inl hlt)
        simp only [pinSig, hpin, ↓reduceIte, Equiv.symm_apply_apply, Option.some.injEq] at h1
        have : L.1 (σ i).1 = L'.1 (σ i).1 := by
          apply L.1.symm.injective; simpa using h1
        rwa [this]
      · have h1 := congrFun hsig (L.1 (σ i).1)
        have hpin : isPinSlot (L.1 (σ i).1) = true := decide_eq_true (Or.inl hlt)
        simp only [pinSig, hpin, ↓reduceIte, Equiv.symm_apply_apply, Option.some.injEq] at h1
        have : L'.1 (σ i).1 = L.1 (σ i).1 := by
          apply L'.1.symm.injective; simpa using h1.symm
        rwa [this]
    · ext i; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hge
      · have h1 := congrFun hsig (L'.1 (σ i).1)
        have hpin : isPinSlot (L'.1 (σ i).1) = true := decide_eq_true (Or.inr hge)
        simp only [pinSig, hpin, ↓reduceIte, Equiv.symm_apply_apply, Option.some.injEq] at h1
        have : L.1 (σ i).1 = L'.1 (σ i).1 := by
          apply L.1.symm.injective; simpa using h1
        rwa [this]
      · have h1 := congrFun hsig (L.1 (σ i).1)
        have hpin : isPinSlot (L.1 (σ i).1) = true := decide_eq_true (Or.inr hge)
        simp only [pinSig, hpin, ↓reduceIte, Equiv.symm_apply_apply, Option.some.injEq] at h1
        have : L'.1 (σ i).1 = L.1 (σ i).1 := by
          apply L'.1.symm.injective; simpa using h1.symm
        rwa [this]
  -- Averaging over unpinned twins gives `≤ |cls L| * ∑ sortedPerimSign`:
  -- if both `i, j ∉ F L ∪ R L`, swapping `σ i` and `σ j` preserves `cls L` and negates `signOf`;
  -- if `i ∈ R L, j ∉ R L` or `i ∉ F L, j ∈ F L`, `signOf = -1 ≤ sortedPerimSign`.
  -- Otherwise `signOf ≤ 1 = sortedPerimSign`!
  -- WHOA! WE DON'T EVEN NEED `Equiv.Perm` AVERAGING — A SINGLE PAIRWISE SWAP INVOLUTION DOES IT!!
  have hcls_pair_bound : ∀ L : LinExt α, ∀ i j : Fin m, i.val + 1 = j.val →
      (∑ L' ∈ cls L, signOf L' (σ i).1 (σ j).1) ≤
        ((cls L).card : ℝ) * sortedPerimSign (F L) (R L) i j := by
    intro L i j hij
    have hne : σ i ≠ σ j := fun h => by
      have := congrArg Fin.val (σ.injective h); omega
    have hne_val : (σ i).1 ≠ (σ j).1 := Subtype.coe_ne_coe.2 hne
    by_cases hfree : (i ∉ F L ∧ i ∉ R L) ∧ (j ∉ F L ∧ j ∉ R L)
    · -- Both `i` and `j` are unpinned in `cls L`: swap `σ i` and `σ j`!
      have hsign0 : sortedPerimSign (F L) (R L) i j = 0 := by
        simp [sortedPerimSign, perimLevel, hfree.1.1, hfree.1.2, hfree.2.1, hfree.2.2]
      rw [hsign0, mul_zero]
      let swA : Equiv.Perm A := Equiv.swap (σ i) (σ j)
      let flip (L' : LinExt α) : LinExt α := permTwins hA swA L'
      have hflip_invol : ∀ L', flip (flip L') = L' := by
        intro L'; apply Subtype.ext; apply Equiv.ext; intro x
        change L'.1 (Equiv.Perm.ofSubtype swA (Equiv.Perm.ofSubtype swA x)) = L'.1 x
        by_cases hx : x ∈ A
        · rw [Equiv.Perm.ofSubtype_apply_of_mem swA hx,
            Equiv.Perm.ofSubtype_apply_of_mem swA (swA ⟨x, hx⟩).2]
          simp [swA]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem swA hx,
            Equiv.Perm.ofSubtype_apply_of_not_mem swA hx]
      have hflip_cls : ∀ L' ∈ cls L, flip L' ∈ cls L := by
        intro L' hL'
        have hFR' := hcls_FR L L' hL'
        have hi_np : ¬ ((L'.1 (σ i).1).val < p ∨ n - q ≤ (L'.1 (σ i).1).val) := by
          have h1 : i ∉ F L' := hFR'.1.symm ▸ hfree.1.1
          have h2 : i ∉ R L' := hFR'.2.symm ▸ hfree.1.2
          simp only [F, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          tauto
        have hj_np : ¬ ((L'.1 (σ j).1).val < p ∨ n - q ≤ (L'.1 (σ j).1).val) := by
          have h1 : j ∉ F L' := hFR'.1.symm ▸ hfree.2.1
          have h2 : j ∉ R L' := hFR'.2.symm ▸ hfree.2.2
          simp only [F, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          tauto
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hL' ⊢
        rw [← hL']; funext k
        dsimp only [pinSig]
        split_ifs with hk
        · congr 1
          have hk' : k.val < p ∨ n - q ≤ k.val := of_decide_eq_true hk
          have hne_i : L'.1.symm k ≠ (σ i).1 := fun h => hi_np (by rw [← h]; simpa using hk')
          have hne_j : L'.1.symm k ≠ (σ j).1 := fun h => hj_np (by rw [← h]; simpa using hk')
          apply (flip L').1.injective
          rw [Equiv.apply_symm_apply]
          symm
          change L'.1 (Equiv.Perm.ofSubtype swA (L'.1.symm k)) = k
          by_cases hx : L'.1.symm k ∈ A
          · rw [Equiv.Perm.ofSubtype_apply_of_mem swA hx]
            have hni : (⟨L'.1.symm k, hx⟩ : A) ≠ σ i := fun h => hne_i (congrArg Subtype.val h)
            have hnj : (⟨L'.1.symm k, hx⟩ : A) ≠ σ j := fun h => hne_j (congrArg Subtype.val h)
            simp [swA, Equiv.swap_apply_of_ne_of_ne hni hnj]
          · rw [Equiv.Perm.ofSubtype_apply_of_not_mem swA hx, Equiv.apply_symm_apply]
        · rfl
      have hflip_sign : ∀ L', signOf (flip L') (σ i).1 (σ j).1 = -signOf L' (σ i).1 (σ j).1 := by
        intro L'
        have h1 : (flip L').1 (σ i).1 = L'.1 (σ j).1 := by
          change L'.1 (Equiv.Perm.ofSubtype swA (σ i).1) = _
          rw [Equiv.Perm.ofSubtype_apply_of_mem swA (σ i).2]; simp [swA]
        have h2 : (flip L').1 (σ j).1 = L'.1 (σ i).1 := by
          change L'.1 (Equiv.Perm.ofSubtype swA (σ j).1) = _
          rw [Equiv.Perm.ofSubtype_apply_of_mem swA (σ j).2]; simp [swA]
        unfold signOf LinExt.Before
        rw [h1, h2]
        rcases lt_or_gt_of_ne (L'.1.injective.ne hne_val) with hlt | hgt
        · simp [hlt, lt_asymm hlt]
        · simp [hgt, lt_asymm hgt]
      have hsum_eq : (∑ L' ∈ cls L, signOf (flip L') (σ i).1 (σ j).1) =
          ∑ L' ∈ cls L, signOf L' (σ i).1 (σ j).1 :=
        Finset.sum_nbij flip (fun L' hL' => hflip_cls L' hL')
          (fun a _ b _ h => by rw [← hflip_invol a, ← hflip_invol b, h])
          (fun b hb => ⟨flip b, hflip_cls b hb, hflip_invol b⟩)
          (fun _ _ => rfl)
      have hneg : (∑ L' ∈ cls L, signOf L' (σ i).1 (σ j).1) =
          -(∑ L' ∈ cls L, signOf L' (σ i).1 (σ j).1) := by
        conv_lhs => rw [← hsum_eq]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun L' _ => hflip_sign L'
      linarith
    · -- At least one of `i, j` is pinned: pointwise `signOf L' (σ i) (σ j) ≤ sortedPerimSign`!
      have hpt : ∀ L' ∈ cls L, signOf L' (σ i).1 (σ j).1 ≤ sortedPerimSign (F L) (R L) i j := by
        intro L' hL'
        have hFR' := hcls_FR L L' hL'
        have hle1 : signOf L' (σ i).1 (σ j).1 ≤ 1 := by unfold signOf; split_ifs <;> norm_num
        have hneg1 : L'.1 (σ j).1 < L'.1 (σ i).1 → signOf L' (σ i).1 (σ j).1 = -1 := by
          intro hlt; unfold signOf LinExt.Before; simp [lt_asymm hlt]
        dsimp only [sortedPerimSign, perimLevel]
        by_cases hiF : i ∈ F L
        · simp only [hiF, ↓reduceIte]
          by_cases hjF : j ∈ F L <;> by_cases hjR : j ∈ R L <;>
            (simp only [hjF, hjR, ↓reduceIte]; norm_num; exact hle1)
        · by_cases hiR : i ∈ R L
          · have hiR' : i ∈ R L' := hFR'.2.symm ▸ hiR
            have hi_ge : n - q ≤ (L'.1 (σ i).1).val := (Finset.mem_filter.1 hiR').2
            by_cases hjF : j ∈ F L
            · have hjF' : j ∈ F L' := hFR'.1.symm ▸ hjF
              have hj_lt : (L'.1 (σ j).1).val < p := (Finset.mem_filter.1 hjF').2
              simp only [hiF, hiR, hjF, ↓reduceIte]; norm_num
              rw [hneg1 (Fin.lt_def.2 (by omega))]
            · by_cases hjR : j ∈ R L
              · simp only [hiF, hiR, hjF, hjR, ↓reduceIte]; norm_num; exact hle1
              · have hj_lt : (L'.1 (σ j).1).val < n - q := by
                  have h := hFR'.2.symm ▸ hjR
                  simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h
                  exact h
                simp only [hiF, hiR, hjF, hjR, ↓reduceIte]; norm_num
                rw [hneg1 (Fin.lt_def.2 (by omega))]
          · have hi_ge : p ≤ (L'.1 (σ i).1).val := by
              have h := hFR'.1.symm ▸ hiF
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h
              exact h
            by_cases hjF : j ∈ F L
            · have hjF' : j ∈ F L' := hFR'.1.symm ▸ hjF
              have hj_lt : (L'.1 (σ j).1).val < p := (Finset.mem_filter.1 hjF').2
              simp only [hiF, hiR, hjF, ↓reduceIte]; norm_num
              rw [hneg1 (Fin.lt_def.2 (by omega))]
            · by_cases hjR : j ∈ R L
              · simp only [hiF, hiR, hjF, hjR, ↓reduceIte]; norm_num; exact hle1
              · exact False.elim (hfree ⟨⟨hiF, hiR⟩, ⟨hjF, hjR⟩⟩)
      calc (∑ L' ∈ cls L, signOf L' (σ i).1 (σ j).1)
          ≤ ∑ _L' ∈ cls L, sortedPerimSign (F L) (R L) i j :=
            Finset.sum_le_sum fun L' hL' => hpt L' hL'
        _ = ((cls L).card : ℝ) * sortedPerimSign (F L) (R L) i j := by simp
  -- Every class `cls L` has weighted adjacent sum `≤ (∑_{L' ∈ cls L} w L') * (p + q)`,
  -- AND there is a realized class `cls L*` with STRICT `<`!
  have hcls_sum_le : ∀ L : LinExt α,
      (∑ L' ∈ cls L, w L' *
        ∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then signOf L' (σ i).1 (σ j).1 else 0) ≤
      (∑ L' ∈ cls L, w L') * (p + q : ℝ) := by
    intro L
    have h1 : (∑ L' ∈ cls L, w L' *
          ∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then signOf L' (σ i).1 (σ j).1 else 0) =
        w L * ∑ i : Fin m, ∑ j : Fin m,
          if i.val + 1 = j.val then ∑ L' ∈ cls L, signOf L' (σ i).1 (σ j).1 else 0 := by
      have hc : (∑ L' ∈ cls L, w L' *
            ∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then signOf L' (σ i).1 (σ j).1 else 0) =
          w L * ∑ L' ∈ cls L,
            ∑ i : Fin m, ∑ j : Fin m,
              if i.val + 1 = j.val then signOf L' (σ i).1 (σ j).1 else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun L' hL' => by rw [hcls_w L L' hL']
      rw [hc]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have h2 : (∑ L' ∈ cls L, w L') = ((cls L).card : ℝ) * w L := by
      calc (∑ L' ∈ cls L, w L') = ∑ _L' ∈ cls L, w L :=
            Finset.sum_congr rfl fun L' hL' => hcls_w L L' hL'
        _ = ((cls L).card : ℝ) * w L := by simp
    rw [h1, h2]
    have hle1 : (∑ i : Fin m, ∑ j : Fin m,
          if i.val + 1 = j.val then ∑ L' ∈ cls L, signOf L' (σ i).1 (σ j).1 else 0) ≤
        ((cls L).card : ℝ) *
          ∑ i : Fin m, ∑ j : Fin m,
            if i.val + 1 = j.val then sortedPerimSign (F L) (R L) i j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · exact hcls_pair_bound L i j hij
      · simp
    have hle2 : (∑ i : Fin m, ∑ j : Fin m,
          if i.val + 1 = j.val then sortedPerimSign (F L) (R L) i j else 0) ≤ (p + q : ℝ) := by
      have hadj := adjacent_sortedPerimSign_le (F L) (R L) (hFR_disj L)
      have hF' : ((F L).card : ℝ) ≤ p := by exact_mod_cast hF_le L
      have hR' : ((R L).card : ℝ) ≤ q := by exact_mod_cast hR_le L
      linarith
    have hwpos := hw L
    have hcard_nn : (0 : ℝ) ≤ (cls L).card := Nat.cast_nonneg _
    have hle12 : (∑ i : Fin m, ∑ j : Fin m,
          if i.val + 1 = j.val then ∑ L' ∈ cls L, signOf L' (σ i).1 (σ j).1 else 0) ≤
        ((cls L).card : ℝ) * (p + q : ℝ) :=
      hle1.trans (mul_le_mul_of_nonneg_left hle2 hcard_nn)
    calc w L * (∑ i : Fin m, ∑ j : Fin m,
            if i.val + 1 = j.val then ∑ L' ∈ cls L, signOf L' (σ i).1 (σ j).1 else 0)
        ≤ w L * (((cls L).card : ℝ) * (p + q : ℝ)) :=
          mul_le_mul_of_nonneg_left hle12 hwpos.le
      _ = ((cls L).card : ℝ) * w L * (p + q : ℝ) := by ring
  -- Find a realized `L*` with STRICT inequality on `cls L*`!
  obtain ⟨Lstar, hLstar⟩ : ∃ Lstar : LinExt α,
      (∑ i : Fin m, ∑ j : Fin m,
        if i.val + 1 = j.val then sortedPerimSign (F Lstar) (R Lstar) i j else 0) <
        (p + q : ℝ) := by
    obtain ⟨L₀⟩ : Nonempty (LinExt α) := (Nat.card_pos_iff.1 (card_linExt_pos (α := α))).1
    by_cases hfull : (F L₀).card + (R L₀).card < p + q
    · refine ⟨L₀, lt_of_le_of_lt (adjacent_sortedPerimSign_le (F L₀) (R L₀) (hFR_disj L₀)) ?_⟩
      exact_mod_cast hfull
    · -- `|F L₀| = p` and `|R L₀| = q`: permute the twins of `A` so `F(L*) = {m - p, ..., m - 1}`
      -- and `R(L*) = {0, ..., q - 1}` so every adjacent pair has `sortedPerimSign ≤ 0`,
      -- giving sum `≤ 0 < p + q`!
      have hF0 : (F L₀).card = p := by have := hF_le L₀; have := hR_le L₀; omega
      have hR0 : (R L₀).card = q := by have := hF_le L₀; have := hR_le L₀; omega
      let Ftarget : Finset (Fin m) := Finset.univ.filter fun i : Fin m => m - p ≤ i.val
      let Rtarget : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < q
      have hpm : p ≤ m := by dsimp only [m]; omega
      have hqm : q ≤ m := by dsimp only [m]; omega
      have hFt_card : Ftarget.card = p := by
        have heq : Ftarget = (Finset.range p).attach.image fun k =>
            ⟨m - p + k.1, by have := Finset.mem_range.1 k.2; omega⟩ := by
          ext i; simp only [Ftarget, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hi => ⟨i.1 - (m - p), by have := i.isLt; omega,
                    Fin.ext (by dsimp only; omega)⟩,
                 fun ⟨k, hk, hki⟩ => by have : m - p + k = i.1 := congrArg Fin.val hki; omega⟩
        rw [heq, card_image_of_injective]
        · simp
        · intro a b hab
          have : m - p + a.1 = m - p + b.1 := congrArg Fin.val hab; exact Subtype.ext (by omega)
      have hRt_card : Rtarget.card = q := by
        rw [← Finset.card_range q]
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk
          have hkq : k < q := Finset.mem_range.1 hk
          exact ⟨⟨k, lt_of_lt_of_le hkq hqm⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hkq⟩, rfl⟩
      have hFRt_disj : Disjoint Ftarget Rtarget := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2
        dsimp only [m] at *; omega
      -- Build a bijection `τ : Fin m ≃ Fin m` sending `Ftarget ↦ F L₀` and `Rtarget ↦ R L₀`:
      let eF : Ftarget ≃ F L₀ := Fintype.equivOfCardEq (by simp [hFt_card, hF0])
      let eR : Rtarget ≃ R L₀ := Fintype.equivOfCardEq (by simp [hRt_card, hR0])
      let Mt : Finset (Fin m) := (Ftarget ∪ Rtarget)ᶜ
      let M0 : Finset (Fin m) := (F L₀ ∪ R L₀)ᶜ
      have hM_eq : Mt.card = M0.card := by
        simp only [Mt, M0, Finset.card_compl, Fintype.card_fin,
          Finset.card_union_of_disjoint hFRt_disj, Finset.card_union_of_disjoint (hFR_disj L₀),
          hFt_card, hRt_card, hF0, hR0]
      let eM : Mt ≃ M0 := Fintype.equivOfCardEq (by simp [hM_eq])
      let τ : Equiv.Perm (Fin m) :=
        { toFun := fun i =>
            if h1 : i ∈ Ftarget then (eF ⟨i, h1⟩).1
            else if h2 : i ∈ Rtarget then (eR ⟨i, h2⟩).1
            else (eM ⟨i, Finset.mem_compl.2 (by simp [h1, h2])⟩).1
          invFun := fun j =>
            if h1 : j ∈ F L₀ then (eF.symm ⟨j, h1⟩).1
            else if h2 : j ∈ R L₀ then (eR.symm ⟨j, h2⟩).1
            else (eM.symm ⟨j, Finset.mem_compl.2 (by simp [h1, h2])⟩).1
          left_inv := fun i => by
            dsimp only
            by_cases h1 : i ∈ Ftarget
            · have hm1 := (eF ⟨i, h1⟩).2
              simp only [h1, hm1, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
            · by_cases h2 : i ∈ Rtarget
              · have hnotF : (eR ⟨i, h2⟩).1 ∉ F L₀ :=
                  Finset.disjoint_right.1 (hFR_disj L₀) (eR ⟨i, h2⟩).2
                have hm2 := (eR ⟨i, h2⟩).2
                simp only [h1, h2, hnotF, hm2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
              · have hm : i ∈ Mt := Finset.mem_compl.2 (by simp [h1, h2])
                have hM0 := Finset.mem_compl.1 (eM ⟨i, hm⟩).2
                simp only [Finset.mem_union, not_or] at hM0
                simp only [h1, h2, hM0.1, hM0.2, ↓reduceDIte, Subtype.coe_eta,
                  Equiv.symm_apply_apply]
          right_inv := fun j => by
            dsimp only
            by_cases h1 : j ∈ F L₀
            · have hm1 := (eF.symm ⟨j, h1⟩).2
              simp only [h1, hm1, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
            · by_cases h2 : j ∈ R L₀
              · have hnotF : (eR.symm ⟨j, h2⟩).1 ∉ Ftarget :=
                  Finset.disjoint_right.1 hFRt_disj (eR.symm ⟨j, h2⟩).2
                have hm2 := (eR.symm ⟨j, h2⟩).2
                simp only [h1, h2, hnotF, hm2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
              · have hm : j ∈ M0 := Finset.mem_compl.2 (by simp [h1, h2])
                have hMt := Finset.mem_compl.1 (eM.symm ⟨j, hm⟩).2
                simp only [Finset.mem_union, not_or] at hMt
                simp only [h1, h2, hMt.1, hMt.2, ↓reduceDIte, Subtype.coe_eta,
                  Equiv.apply_symm_apply] }
      let πA : Equiv.Perm A := σ.symm.trans (τ.trans σ)
      let Lstar : LinExt α := permTwins hA πA L₀
      have hLstar_val : ∀ i : Fin m, Lstar.1 (σ i).1 = L₀.1 (σ (τ i)).1 := by
        intro i
        change L₀.1 (Equiv.Perm.ofSubtype πA (σ i).1) = _
        rw [Equiv.Perm.ofSubtype_apply_of_mem πA (σ i).2]
        simp [πA]
      have hF_star : F Lstar = Ftarget := by
        ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hLstar_val]
        have hiff : (L₀.1 (σ (τ i)).1).val < p ↔ τ i ∈ F L₀ := by simp [F]
        rw [hiff]
        dsimp only [τ, Equiv.coe_fn_mk]
        by_cases h1 : i ∈ Ftarget
        · simp only [h1, ↓reduceDIte, (eF ⟨i, h1⟩).2]
        · by_cases h2 : i ∈ Rtarget
          · have hnotF : (eR ⟨i, h2⟩).1 ∉ F L₀ :=
              Finset.disjoint_right.1 (hFR_disj L₀) (eR ⟨i, h2⟩).2
            simp only [h1, h2, ↓reduceDIte, hnotF]
          · have hm : i ∈ Mt := Finset.mem_compl.2 (by simp [h1, h2])
            have hM0 := Finset.mem_compl.1 (eM ⟨i, hm⟩).2
            simp only [Finset.mem_union, not_or] at hM0
            simp only [h1, h2, ↓reduceDIte, hM0.1]
      have hR_star : R Lstar = Rtarget := by
        ext i; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, hLstar_val]
        have hiff : n - q ≤ (L₀.1 (σ (τ i)).1).val ↔ τ i ∈ R L₀ := by simp [R]
        rw [hiff]
        dsimp only [τ, Equiv.coe_fn_mk]
        by_cases h1 : i ∈ Ftarget
        · have hnotR : (eF ⟨i, h1⟩).1 ∉ R L₀ :=
            Finset.disjoint_left.1 (hFR_disj L₀) (eF ⟨i, h1⟩).2
          have hnotRt : i ∉ Rtarget := Finset.disjoint_left.1 hFRt_disj h1
          simp only [h1, ↓reduceDIte, hnotR, hnotRt]
        · by_cases h2 : i ∈ Rtarget
          · simp only [h1, h2, ↓reduceDIte, (eR ⟨i, h2⟩).2]
          · have hm : i ∈ Mt := Finset.mem_compl.2 (by simp [h1, h2])
            have hM0 := Finset.mem_compl.1 (eM ⟨i, hm⟩).2
            simp only [Finset.mem_union, not_or] at hM0
            simp only [h1, h2, ↓reduceDIte, hM0.2]
      refine ⟨Lstar, ?_⟩
      rw [hF_star, hR_star]
      have hterm_le : ∀ i j : Fin m,
          (if i.val + 1 = j.val then sortedPerimSign Ftarget Rtarget i j else 0) ≤
          (if i.val + 1 = j.val ∧ i ∈ Ftarget ∧ j ∈ Ftarget then (1 : ℝ) else 0) +
          (if i.val + 1 = j.val ∧ i ∈ Rtarget ∧ j ∈ Rtarget then (1 : ℝ) else 0) := by
        intro i j
        by_cases hij : i.val + 1 = j.val
        · simp only [hij, true_and, ↓reduceIte]
          dsimp only [sortedPerimSign, perimLevel]
          by_cases hiF : i ∈ Ftarget <;> by_cases hjF : j ∈ Ftarget <;>
            by_cases hiR : i ∈ Rtarget <;> by_cases hjR : j ∈ Rtarget
          all_goals
            simp only [hiF, hjF, hiR, hjR, ↓reduceIte]
            simp only [Ftarget, Finset.mem_filter, Finset.mem_univ, true_and] at hiF hjF
            simp only [Rtarget, Finset.mem_filter, Finset.mem_univ, true_and] at hiR hjR
            first | (norm_num; done) | (exfalso; dsimp only [m] at *; omega)
        · simp [hij]
      -- Count `#{i | i ∈ Ftarget ∧ i + 1 < m}` is `≤ p - 1` (since `m - 1` has no successor `m`)!
      -- Wait: if `p > 0`, `m - 1 ∈ Ftarget` has NO `j` with `(m - 1) + 1 = j`, so `≤ p - 1`!
      -- And if `q > 0`, `0 ∈ Rtarget` has NO `i` with `i + 1 = 0`, so `≤ q - 1`!
      -- Therefore sum `≤ (p - 1) + q < p + q` (if `p ≥ 1`) or `≤ p + (q - 1) < p + q` (if `q ≥ 1`)!
      have hsumF : (∑ i : Fin m, ∑ j : Fin m,
            if i.val + 1 = j.val ∧ i ∈ Ftarget ∧ j ∈ Ftarget then (1 : ℝ) else 0) ≤
          ((Ftarget.erase ⟨m - 1, by dsimp only [m]; omega⟩).card : ℝ) := by
        calc (∑ i : Fin m, ∑ j : Fin m,
              if i.val + 1 = j.val ∧ i ∈ Ftarget ∧ j ∈ Ftarget then (1 : ℝ) else 0)
            ≤ ∑ i : Fin m,
                if i ∈ Ftarget.erase ⟨m - 1, by dsimp only [m]; omega⟩ then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hmem : i ∈ Ftarget.erase ⟨m - 1, by dsimp only [m]; omega⟩
              · simp only [hmem, ↓reduceIte]
                have hi_lt : i.val + 1 < m := by
                  have hne := (Finset.mem_erase.1 hmem).1
                  have := i.isLt
                  have hne' : i.val ≠ m - 1 := fun h => hne (Fin.ext h)
                  omega
                rw [Finset.sum_eq_single ⟨i.val + 1, hi_lt⟩]
                · split_ifs <;> norm_num
                · intro j _ hne; simp [show i.val + 1 ≠ j.val from fun h => hne (Fin.ext h.symm)]
                · intro h; exact False.elim (h (Finset.mem_univ _))
              · simp only [hmem, ↓reduceIte]
                refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
                by_cases h1 : i.val + 1 = j.val
                · have hne : i ≠ ⟨m - 1, by dsimp only [m]; omega⟩ := by
                    intro h; have hv := congrArg Fin.val h; dsimp only at hv
                    have := j.isLt; omega
                  have hiF : i ∉ Ftarget := fun hf => hmem (Finset.mem_erase.2 ⟨hne, hf⟩)
                  simp [h1, hiF]
                · simp [h1]
          _ = ((Ftarget.erase ⟨m - 1, by dsimp only [m]; omega⟩).card : ℝ) := by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hsumR : (∑ i : Fin m, ∑ j : Fin m,
            if i.val + 1 = j.val ∧ i ∈ Rtarget ∧ j ∈ Rtarget then (1 : ℝ) else 0) ≤
          ((Rtarget.erase ⟨0, by dsimp only [m]; omega⟩).card : ℝ) := by
        rw [Finset.sum_comm]
        calc (∑ j : Fin m, ∑ i : Fin m,
              if i.val + 1 = j.val ∧ i ∈ Rtarget ∧ j ∈ Rtarget then (1 : ℝ) else 0)
            ≤ ∑ j : Fin m,
                if j ∈ Rtarget.erase ⟨0, by dsimp only [m]; omega⟩ then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hmem : j ∈ Rtarget.erase ⟨0, by dsimp only [m]; omega⟩
              · simp only [hmem, ↓reduceIte]
                have hj_pos : 0 < j.val := by
                  have hne := (Finset.mem_erase.1 hmem).1
                  have hne' : j.val ≠ 0 := fun h => hne (Fin.ext h)
                  omega
                rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
                · split_ifs <;> norm_num
                · intro i _ hne
                  simp [show i.val + 1 ≠ j.val from fun h => hne (Fin.ext (by dsimp only; omega))]
                · intro h; exact False.elim (h (Finset.mem_univ _))
              · simp only [hmem, ↓reduceIte]
                refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_)
                by_cases h1 : i.val + 1 = j.val
                · have hne : j ≠ ⟨0, by dsimp only [m]; omega⟩ := by
                    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
                  have hjR : j ∉ Rtarget := fun hr => hmem (Finset.mem_erase.2 ⟨hne, hr⟩)
                  simp [h1, hjR]
                · simp [h1]
          _ = ((Rtarget.erase ⟨0, by dsimp only [m]; omega⟩).card : ℝ) := by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have htot_le : (∑ i : Fin m, ∑ j : Fin m,
            if i.val + 1 = j.val then sortedPerimSign Ftarget Rtarget i j else 0) ≤
          ((Ftarget.erase ⟨m - 1, by dsimp only [m]; omega⟩).card : ℝ) +
          ((Rtarget.erase ⟨0, by dsimp only [m]; omega⟩).card : ℝ) := by
        calc (∑ i : Fin m, ∑ j : Fin m,
              if i.val + 1 = j.val then sortedPerimSign Ftarget Rtarget i j else 0)
            ≤ ∑ i : Fin m, ∑ j : Fin m,
                ((if i.val + 1 = j.val ∧ i ∈ Ftarget ∧ j ∈ Ftarget then (1 : ℝ) else 0) +
                 (if i.val + 1 = j.val ∧ i ∈ Rtarget ∧ j ∈ Rtarget then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
          _ = _ + _ := by simp_rw [Finset.sum_add_distrib]
          _ ≤ _ := add_le_add hsumF hsumR
      have hlt_nat : (Ftarget.erase ⟨m - 1, by dsimp only [m]; omega⟩).card +
          (Rtarget.erase ⟨0, by dsimp only [m]; omega⟩).card < p + q := by
        have hF_er : (Ftarget.erase ⟨m - 1, by dsimp only [m]; omega⟩).card ≤ p :=
          Finset.card_erase_le.trans (le_of_eq hFt_card)
        have hR_er : (Rtarget.erase ⟨0, by dsimp only [m]; omega⟩).card ≤ q :=
          Finset.card_erase_le.trans (le_of_eq hRt_card)
        by_cases hp : 0 < p
        · have hm1_mem : (⟨m - 1, by dsimp only [m]; omega⟩ : Fin m) ∈ Ftarget := by
            simp only [Ftarget, Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [m]; omega
          have h1 : (Ftarget.erase ⟨m - 1, by dsimp only [m]; omega⟩).card = p - 1 := by
            rw [Finset.card_erase_of_mem hm1_mem, hFt_card]
          omega
        · have hq : 0 < q := by omega
          have h0_mem : (⟨0, by dsimp only [m]; omega⟩ : Fin m) ∈ Rtarget := by
            simp only [Rtarget, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h2 : (Rtarget.erase ⟨0, by dsimp only [m]; omega⟩).card = q - 1 := by
            rw [Finset.card_erase_of_mem h0_mem, hRt_card]
          omega
      have hlt_real : ((Ftarget.erase ⟨m - 1, by dsimp only [m]; omega⟩).card : ℝ) +
          ((Rtarget.erase ⟨0, by dsimp only [m]; omega⟩).card : ℝ) < (p + q : ℝ) := by
        exact_mod_cast hlt_nat
      linarith
  -- Strict inequality on `cls Lstar`:
  have hcls_star_lt :
      (∑ L' ∈ cls Lstar, w L' *
        ∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then signOf L' (σ i).1 (σ j).1 else 0) <
      (∑ L' ∈ cls Lstar, w L') * (p + q : ℝ) := by
    have h1 : (∑ L' ∈ cls Lstar, w L' *
          ∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then signOf L' (σ i).1 (σ j).1 else 0) =
        w Lstar * ∑ i : Fin m, ∑ j : Fin m,
          if i.val + 1 = j.val then ∑ L' ∈ cls Lstar, signOf L' (σ i).1 (σ j).1 else 0 := by
      have hc : (∑ L' ∈ cls Lstar, w L' *
            ∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then signOf L' (σ i).1 (σ j).1 else 0) =
          w Lstar * ∑ L' ∈ cls Lstar,
            ∑ i : Fin m, ∑ j : Fin m,
              if i.val + 1 = j.val then signOf L' (σ i).1 (σ j).1 else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun L' hL' => by rw [hcls_w Lstar L' hL']
      rw [hc]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have h2 : (∑ L' ∈ cls Lstar, w L') = ((cls Lstar).card : ℝ) * w Lstar := by
      calc (∑ L' ∈ cls Lstar, w L') = ∑ _L' ∈ cls Lstar, w Lstar :=
            Finset.sum_congr rfl fun L' hL' => hcls_w Lstar L' hL'
        _ = ((cls Lstar).card : ℝ) * w Lstar := by simp
    rw [h1, h2]
    have hle1 : (∑ i : Fin m, ∑ j : Fin m,
          if i.val + 1 = j.val then ∑ L' ∈ cls Lstar, signOf L' (σ i).1 (σ j).1 else 0) ≤
        ((cls Lstar).card : ℝ) *
          ∑ i : Fin m, ∑ j : Fin m,
            if i.val + 1 = j.val then sortedPerimSign (F Lstar) (R Lstar) i j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs with hij
      · exact hcls_pair_bound Lstar i j hij
      · simp
    have hcard_pos : (0 : ℝ) < (cls Lstar).card := by
      have : Lstar ∈ cls Lstar := by simp [cls]
      exact_mod_cast Finset.card_pos.2 ⟨Lstar, this⟩
    have hwpos := hw Lstar
    have hlt12 : (∑ i : Fin m, ∑ j : Fin m,
          if i.val + 1 = j.val then ∑ L' ∈ cls Lstar, signOf L' (σ i).1 (σ j).1 else 0) <
        ((cls Lstar).card : ℝ) * (p + q : ℝ) :=
      lt_of_le_of_lt hle1 (mul_lt_mul_of_pos_left hLstar hcard_pos)
    calc w Lstar * (∑ i : Fin m, ∑ j : Fin m,
            if i.val + 1 = j.val then ∑ L' ∈ cls Lstar, signOf L' (σ i).1 (σ j).1 else 0)
        < w Lstar * (((cls Lstar).card : ℝ) * (p + q : ℝ)) :=
          mul_lt_mul_of_pos_left hlt12 hwpos
      _ = ((cls Lstar).card : ℝ) * w Lstar * (p + q : ℝ) := by ring
  -- Sum over the fiber partition `Finset.univ.image pinSig` to get the global strict contradiction!
  let sigs := (Finset.univ : Finset (LinExt α)).image pinSig
  have hpart : ∀ g : LinExt α → ℝ,
      (∑ L : LinExt α, g L) =
        ∑ s ∈ sigs, ∑ L' ∈ Finset.univ.filter (fun L => pinSig L = s), g L' := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := sigs) (g := pinSig)]
    intro L _; exact Finset.mem_image_of_mem _ (Finset.mem_univ L)
  have hZpos : 0 < ∑ L : LinExt α, w L := by
    have hneL : Nonempty (LinExt α) := (Nat.card_pos_iff.1 (card_linExt_pos (α := α))).1
    exact Finset.sum_pos (fun L _ => hw L) Finset.univ_nonempty
  have hglobal_lt :
      (∑ L : LinExt α, w L *
        ∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then signOf L (σ i).1 (σ j).1 else 0) <
      (∑ L : LinExt α, w L) * (p + q : ℝ) := by
    rw [hpart, hpart (fun L => w L), Finset.sum_mul]
    refine Finset.sum_lt_sum ?_ ?_
    · intro s hs
      obtain ⟨L, _, rfl⟩ := Finset.mem_image.1 hs
      exact hcls_sum_le L
    · exact ⟨pinSig Lstar, Finset.mem_image_of_mem _ (Finset.mem_univ Lstar), hcls_star_lt⟩
  have hrew :
      (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then wSignedBias w (σ i).1 (σ j).1 else 0) =
      (∑ L : LinExt α, w L *
        ∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then signOf L (σ i).1 (σ j).1 else 0) /
        (∑ L : LinExt α, w L) := by
    have h1 : ∀ i j : Fin m,
        (if i.val + 1 = j.val then wSignedBias w (σ i).1 (σ j).1 else 0) =
        (∑ L : LinExt α, w L *
          (if i.val + 1 = j.val then signOf L (σ i).1 (σ j).1 else 0)) / (∑ L : LinExt α, w L) := by
      intro i j
      by_cases hij : i.val + 1 = j.val
      · simp only [hij, ↓reduceIte]
        exact wSignedBias_eq_avg hw
      · simp [hij]
    simp_rw [h1, ← Finset.sum_div]
    congr 1
    calc (∑ i : Fin m, ∑ j : Fin m, ∑ L : LinExt α,
            w L * (if i.val + 1 = j.val then signOf L (σ i).1 (σ j).1 else 0))
        = ∑ i : Fin m, ∑ L : LinExt α, ∑ j : Fin m,
            w L * (if i.val + 1 = j.val then signOf L (σ i).1 (σ j).1 else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ L : LinExt α, ∑ i : Fin m, ∑ j : Fin m,
            w L * (if i.val + 1 = j.val then signOf L (σ i).1 (σ j).1 else 0) := Finset.sum_comm
      _ = ∑ L : LinExt α, w L * ∑ i : Fin m, ∑ j : Fin m,
            if i.val + 1 = j.val then signOf L (σ i).1 (σ j).1 else 0 := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hdiv_lt :
      (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then wSignedBias w (σ i).1 (σ j).1 else 0) <
        (p + q : ℝ) := by
    rw [hrew, div_lt_iff₀ hZpos, mul_comm]
    exact hglobal_lt
  linarith

/-- **One-Sided Three-Twin Endpoint-Tilt Theorem** (`balance-endpoint-tilt-star-cuts.md`):
for at least `3` internal twins under any strictly positive weight depending only on the globally
first element, some pair of twins is strictly balanced. -/
theorem endpoint_tilt_three_one_sided {A : Finset α} (hA : IsInternalTwins A)
    (hsize : 3 ≤ A.card) {w : LinExt α → ℝ} (hw : ∀ L, 0 < w L)
    (htilt : ∀ L₁ L₂ : LinExt α,
      (∀ h : 0 < Fintype.card α, L₁.1.symm ⟨0, h⟩ = L₂.1.symm ⟨0, h⟩) →
      w L₁ = w L₂) :
    HasWeightedStrictBalance w A := by
  classical
  -- Restrict to a 3-element subset `S ⊆ A`!
  obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hsize
  have hS : IsInternalTwins S := ⟨hA.1.subset hSA, fun a ha b hb => hA.2 a (hSA ha) b (hSA hb)⟩
  suffices HasWeightedStrictBalance w S by
    obtain ⟨a, ha, b, hb, hne, h1, h2⟩ := this
    exact ⟨a, hSA ha, b, hSA hb, hne, h1, h2⟩
  by_contra hno
  obtain ⟨σ, hσ⟩ := exists_canonical_order_of_no_wBalance hS hw hno
  have hn_pos : 0 < Fintype.card α := by
    have := Finset.card_le_univ S; omega
  let e : Fin 3 ≃ Fin S.card := (finCongr hScard).symm
  let x0 : α := (σ (e 0)).1
  let x1 : α := (σ (e 1)).1
  let x2 : α := (σ (e 2)).1
  have hb01 : (1 : ℝ) / 3 ≤ wSignedBias w x0 x1 := hσ (e 0) (e 1) (Fin.lt_def.2 (by simp [e]))
  have hb12 : (1 : ℝ) / 3 ≤ wSignedBias w x1 x2 := hσ (e 1) (e 2) (Fin.lt_def.2 (by simp [e]))
  have hne01 : x0 ≠ x1 := fun h => by
    have := e.injective (σ.injective (Subtype.ext h)); simp at this
  have hne12 : x1 ≠ x2 := fun h => by
    have := e.injective (σ.injective (Subtype.ext h)); simp at this
  have hne02 : x0 ≠ x2 := fun h => by
    have := e.injective (σ.injective (Subtype.ext h)); simp at this
  -- Partition `LinExt α` by `first L := L.1.symm ⟨0, hn_pos⟩`!
  -- On any class with `first L ∉ {x0, x1, x2}`, swapping `x0 ↔ x1` and `x1 ↔ x2` gives bias `0`.
  -- On class `first L = x0`: `sign(x0, x1) = 1`, `sign(x1, x2) = 0` (by `x1 ↔ x2` swap).
  -- On class `first L = x1`: `sign(x0, x1) = -1`, `sign(x1, x2) = 1`.
  -- On class `first L = x2`: `sign(x0, x1) = 0`, `sign(x1, x2) = -1`.
  -- Hence `b01 = p0 - p1`, `b12 = p1 - p2`, so `p0 ≥ p1 + 1/3 ≥ p2 + 2/3` and
  -- `p0 + p1 + p2 ≥ 1 + 3 p2`. If `p0 = 0`, contradiction; if `p0 > 0`, twin-swap gives `p2 > 0`,
  -- contradicting `p0 + p1 + p2 ≤ 1`.
  let first (L : LinExt α) : α := L.1.symm ⟨0, hn_pos⟩
  have hfirst_swap : ∀ (a b : S), a ≠ b →
      (∑ L : LinExt α,
        if first L ≠ a.1 ∧ first L ≠ b.1 then w L * signOf L a.1 b.1 else 0) = 0 := by
    intro a b hab
    let swS : Equiv.Perm S := Equiv.swap a b
    let flip (L : LinExt α) : LinExt α := permTwins hS swS L
    have hflip_invol : ∀ L, flip (flip L) = L := by
      intro L; apply Subtype.ext; apply Equiv.ext; intro x
      change L.1 (Equiv.Perm.ofSubtype swS (Equiv.Perm.ofSubtype swS x)) = L.1 x
      by_cases hx : x ∈ S
      · rw [Equiv.Perm.ofSubtype_apply_of_mem swS hx,
          Equiv.Perm.ofSubtype_apply_of_mem swS (swS ⟨x, hx⟩).2]
        simp [swS]
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem swS hx,
          Equiv.Perm.ofSubtype_apply_of_not_mem swS hx]
    have hflip_first : ∀ L, first L ≠ a.1 → first L ≠ b.1 → first (flip L) = first L := by
      intro L hna hnb
      apply (flip L).1.injective
      simp only [first, Equiv.apply_symm_apply]
      symm
      change L.1 (Equiv.Perm.ofSubtype swS (L.1.symm ⟨0, hn_pos⟩)) = ⟨0, hn_pos⟩
      by_cases hx : L.1.symm ⟨0, hn_pos⟩ ∈ S
      · rw [Equiv.Perm.ofSubtype_apply_of_mem swS hx]
        have h1 : (⟨L.1.symm ⟨0, hn_pos⟩, hx⟩ : S) ≠ a := fun h => hna (congrArg Subtype.val h)
        have h2 : (⟨L.1.symm ⟨0, hn_pos⟩, hx⟩ : S) ≠ b := fun h => hnb (congrArg Subtype.val h)
        simp [swS, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem swS hx, Equiv.apply_symm_apply]
    have hflip_term : ∀ L,
        (if first (flip L) ≠ a.1 ∧ first (flip L) ≠ b.1
          then w (flip L) * signOf (flip L) a.1 b.1 else 0) =
        -(if first L ≠ a.1 ∧ first L ≠ b.1 then w L * signOf L a.1 b.1 else 0) := by
      intro L
      by_cases h : first L ≠ a.1 ∧ first L ≠ b.1
      · have hf := hflip_first L h.1 h.2
        have hw_eq : w (flip L) = w L := htilt (flip L) L (fun _ => hf)
        have hs_eq : signOf (flip L) a.1 b.1 = -signOf L a.1 b.1 := by
          have h1 : (flip L).1 a.1 = L.1 b.1 := by
            change L.1 (Equiv.Perm.ofSubtype swS a.1) = _
            rw [Equiv.Perm.ofSubtype_apply_of_mem swS a.2]; simp [swS]
          have h2 : (flip L).1 b.1 = L.1 a.1 := by
            change L.1 (Equiv.Perm.ofSubtype swS b.1) = _
            rw [Equiv.Perm.ofSubtype_apply_of_mem swS b.2]; simp [swS]
          unfold signOf LinExt.Before; rw [h1, h2]
          rcases lt_or_gt_of_ne (L.1.injective.ne (Subtype.coe_ne_coe.2 hab)) with hlt | hgt
          · simp [hlt, lt_asymm hlt]
          · simp [hgt, lt_asymm hgt]
        rw [hf, hw_eq, hs_eq]; split_ifs; ring
      · have h' : ¬ (first (flip L) ≠ a.1 ∧ first (flip L) ≠ b.1) := by
          intro h2; apply h
          have hf := hflip_first (flip L) h2.1 h2.2
          rw [hflip_invol] at hf; rw [hf]; exact h2
        simp [h, h']
    have hsum_eq :
        (∑ L : LinExt α, if first (flip L) ≠ a.1 ∧ first (flip L) ≠ b.1 then
          w (flip L) * signOf (flip L) a.1 b.1 else 0) =
        ∑ L : LinExt α, if first L ≠ a.1 ∧ first L ≠ b.1 then w L * signOf L a.1 b.1 else 0 :=
      Finset.sum_nbij flip (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => by rw [← hflip_invol x, ← hflip_invol y, h])
        (fun y _ => ⟨flip y, Finset.mem_univ _, hflip_invol y⟩) (fun _ _ => rfl)
    have hneg :
        (∑ L : LinExt α, if first L ≠ a.1 ∧ first L ≠ b.1 then w L * signOf L a.1 b.1 else 0) =
        -(∑ L : LinExt α, if first L ≠ a.1 ∧ first L ≠ b.1 then w L * signOf L a.1 b.1 else 0) := by
      conv_lhs => rw [← hsum_eq]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun L _ => hflip_term L
    linarith
  have hbias_diff : ∀ (a b : S), a ≠ b →
      wSignedBias w a.1 b.1 =
        wProb w (fun L => first L = a.1) - wProb w (fun L => first L = b.1) := by
    intro a b hab
    have hne : a.1 ≠ b.1 := Subtype.coe_ne_coe.2 hab
    rw [wSignedBias_eq_avg hw, wProb_eq_div, wProb_eq_div, ← sub_div]
    congr 1
    have hsplit : ∀ L : LinExt α,
        w L * signOf L a.1 b.1 =
          (if first L = a.1 then w L else 0) - (if first L = b.1 then w L else 0) +
          (if first L ≠ a.1 ∧ first L ≠ b.1 then w L * signOf L a.1 b.1 else 0) := by
      intro L
      by_cases ha : first L = a.1
      · have hnb : first L ≠ b.1 := fun hb => hne (ha.symm.trans hb)
        have hbef : L.Before a.1 b.1 := by
          have h0 : L.1 a.1 = ⟨0, hn_pos⟩ := by rw [← ha]; simp [first]
          have hpos : (⟨0, hn_pos⟩ : Fin (Fintype.card α)) < L.1 b.1 :=
            Fin.lt_def.2 (Nat.pos_of_ne_zero fun h =>
              hne (L.1.injective (h0.trans (Fin.ext h.symm))))
          unfold LinExt.Before; rw [h0]; exact hpos
        unfold signOf; split_ifs <;> first | (ring; done) | (exfalso; tauto)
      · by_cases hb : first L = b.1
        · have hnbef : ¬ L.Before a.1 b.1 := by
            have h0 : L.1 b.1 = ⟨0, hn_pos⟩ := by rw [← hb]; simp [first]
            unfold LinExt.Before; rw [h0]; exact Fin.lt_def.not.2 (Nat.not_lt_zero _)
          unfold signOf; split_ifs <;> first | (ring; done) | (exfalso; tauto)
        · split_ifs <;> first | (ring; done) | (exfalso; tauto)
    calc (∑ L : LinExt α, w L * signOf L a.1 b.1)
        = ∑ L : LinExt α, ((if first L = a.1 then w L else 0) -
            (if first L = b.1 then w L else 0) +
            (if first L ≠ a.1 ∧ first L ≠ b.1 then w L * signOf L a.1 b.1 else 0)) :=
          Finset.sum_congr rfl fun L _ => hsplit L
      _ = (∑ L : LinExt α, if first L = a.1 then w L else 0) -
          (∑ L : LinExt α, if first L = b.1 then w L else 0) +
          (∑ L : LinExt α,
            if first L ≠ a.1 ∧ first L ≠ b.1 then w L * signOf L a.1 b.1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ L : LinExt α, if first L = a.1 then w L else 0) -
          (∑ L : LinExt α, if first L = b.1 then w L else 0) := by
          rw [hfirst_swap a b hab, add_zero]
  let p0 := wProb w (fun L => first L = x0)
  let p1 := wProb w (fun L => first L = x1)
  let p2 := wProb w (fun L => first L = x2)
  have heq01 : wSignedBias w x0 x1 = p0 - p1 :=
    hbias_diff (σ (e 0)) (σ (e 1)) (fun h => hne01 (congrArg Subtype.val h))
  have heq12 : wSignedBias w x1 x2 = p1 - p2 :=
    hbias_diff (σ (e 1)) (σ (e 2)) (fun h => hne12 (congrArg Subtype.val h))
  have hZpos : 0 < ∑ L : LinExt α, w L := by
    have hneL : Nonempty (LinExt α) := (Nat.card_pos_iff.1 (card_linExt_pos (α := α))).1
    exact Finset.sum_pos (fun L _ => hw L) Finset.univ_nonempty
  have hp_nn : 0 ≤ p0 ∧ 0 ≤ p1 ∧ 0 ≤ p2 := by
    refine ⟨by dsimp only [p0]; rw [wProb_eq_div]
               exact div_nonneg (Finset.sum_nonneg fun L _ => by split_ifs <;> linarith [hw L])
                 hZpos.le,
            by dsimp only [p1]; rw [wProb_eq_div]
               exact div_nonneg (Finset.sum_nonneg fun L _ => by split_ifs <;> linarith [hw L])
                 hZpos.le,
            by dsimp only [p2]; rw [wProb_eq_div]
               exact div_nonneg (Finset.sum_nonneg fun L _ => by split_ifs <;> linarith [hw L])
                 hZpos.le⟩
  have hsum_le1 : p0 + p1 + p2 ≤ 1 := by
    dsimp only [p0, p1, p2]
    rw [wProb_eq_div, wProb_eq_div, wProb_eq_div, ← add_div, ← add_div, div_le_one hZpos,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun L _ => ?_
    by_cases h0 : first L = x0
    · have h1 : first L ≠ x1 := fun h => hne01 (h0.symm.trans h)
      have h2 : first L ≠ x2 := fun h => hne02 (h0.symm.trans h)
      split_ifs; linarith
    · by_cases h1 : first L = x1
      · have h2 : first L ≠ x2 := fun h => hne12 (h1.symm.trans h)
        split_ifs; linarith
      · by_cases h2 : first L = x2 <;> (split_ifs; linarith [hw L])
  have hp0_pos : 0 < p0 := by linarith
  have hex0 : ∃ L0 : LinExt α, first L0 = x0 := by
    by_contra hnone; push Not at hnone
    have : p0 = 0 := by dsimp only [p0]; rw [wProb_eq_div]; simp [hnone]
    linarith
  obtain ⟨L0, hL0⟩ := hex0
  let L2 : LinExt α := permTwins hS (Equiv.swap (σ (e 0)) (σ (e 2))) L0
  have hL2 : first L2 = x2 := by
    apply L2.1.injective
    simp only [first, Equiv.apply_symm_apply]
    symm
    change L0.1 (Equiv.Perm.ofSubtype (Equiv.swap (σ (e 0)) (σ (e 2))) x2) = ⟨0, hn_pos⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (σ (e 2)).2]
    simp only [Equiv.swap_apply_right]
    change L0.1 x0 = ⟨0, hn_pos⟩
    rw [← hL0]; simp [first]
  have hp2_pos : 0 < p2 := by
    dsimp only [p2]; rw [wProb_eq_div]
    apply div_pos _ hZpos
    exact Finset.sum_pos' (fun L _ => by split_ifs <;> linarith [hw L])
      ⟨L2, Finset.mem_univ _, by simp [hL2, hw L2]⟩
  linarith

/-- **Five-Twin Two-Endpoint Tilt Theorem** (`balance-endpoint-tilt-star-cuts.md`):
for at least `5` internal twins under any strictly positive weight depending only on the globally
first and last elements (not necessarily a product!), some pair of twins is strictly balanced. -/
theorem endpoint_tilt_five_twins {A : Finset α} (hA : IsInternalTwins A)
    (hsize : 5 ≤ A.card) {w : LinExt α → ℝ} (hw : ∀ L, 0 < w L)
    (htilt : ∀ L₁ L₂ : LinExt α,
      (∀ h : 0 < Fintype.card α,
        L₁.1.symm ⟨0, h⟩ = L₂.1.symm ⟨0, h⟩ ∧
        L₁.1.symm ⟨Fintype.card α - 1, Nat.sub_lt h Nat.one_pos⟩ =
          L₂.1.symm ⟨Fintype.card α - 1, Nat.sub_lt h Nat.one_pos⟩) →
      w L₁ = w L₂) :
    HasWeightedStrictBalance w A := by
  classical
  obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hsize
  have hS : IsInternalTwins S := ⟨hA.1.subset hSA, fun a ha b hb => hA.2 a (hSA ha) b (hSA hb)⟩
  suffices HasWeightedStrictBalance w S by
    obtain ⟨a, ha, b, hb, hne, h1, h2⟩ := this
    exact ⟨a, hSA ha, b, hSA hb, hne, h1, h2⟩
  by_contra hno
  obtain ⟨σ, hσ⟩ := exists_canonical_order_of_no_wBalance hS hw hno
  let n := Fintype.card α
  have hn5 : 5 ≤ n := by have := Finset.card_le_univ S; omega
  let e : Fin 5 ≃ Fin S.card := (finCongr hScard).symm
  let x (i : Fin 5) : S := σ (e i)
  have hx_inj : Function.Injective x := fun i j h => e.injective (σ.injective h)
  -- Gap weights `gw = (1, 2, 2, 1)` on the four canonical adjacent pairs `(0,1),(1,2),(2,3),(3,4)`!
  -- Total weight = `6`, so if all four biases `≥ 1/3`, weighted sum `≥ 2`.
  let gw : Fin 4 → ℝ := fun k => if k.val = 0 ∨ k.val = 3 then 1 else 2
  have hlower : (2 : ℝ) ≤ ∑ k : Fin 4, gw k * wSignedBias w (x k.castSucc).1 (x k.succ).1 := by
    have h1 : ∀ k : Fin 4, gw k * ((1 : ℝ) / 3) ≤
        gw k * wSignedBias w (x k.castSucc).1 (x k.succ).1 := by
      intro k
      have hgw : 0 ≤ gw k := by dsimp only [gw]; split_ifs <;> norm_num
      have hlt : e k.castSucc < e k.succ := Fin.lt_def.2 (by simp [e])
      exact mul_le_mul_of_nonneg_left (hσ (e k.castSucc) (e k.succ) hlt) hgw
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
    have hval : (∑ k : Fin 4, gw k * ((1 : ℝ) / 3)) = 2 := by
      rw [Fin.sum_univ_four]; simp [gw]; norm_num
    linarith
  let first (L : LinExt α) : α := L.1.symm ⟨0, by omega⟩
  let last (L : LinExt α) : α := L.1.symm ⟨n - 1, by omega⟩
  let pinSig (L : LinExt α) : α × α := (first L, last L)
  let cls (L : LinExt α) : Finset (LinExt α) :=
    Finset.univ.filter fun L' => pinSig L' = pinSig L
  have hcls_w : ∀ L L', L' ∈ cls L → w L' = w L := by
    intro L L' hmem
    have hsig := (Finset.mem_filter.1 hmem).2
    exact htilt L' L fun _ => ⟨congrArg Prod.fst hsig, congrArg Prod.snd hsig⟩
  -- Let `F L = {i | first L = x i}` and `R L = {i | last L = x i}`:
  let F (L : LinExt α) : Finset (Fin 5) := Finset.univ.filter fun i => first L = (x i).1
  let R (L : LinExt α) : Finset (Fin 5) := Finset.univ.filter fun i => last L = (x i).1
  have hFR_disj : ∀ L, Disjoint (F L) (R L) := by
    intro L; rw [Finset.disjoint_left]; intro i h1 h2
    have e1 := (Finset.mem_filter.1 h1).2
    have e2 := (Finset.mem_filter.1 h2).2
    have : (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := L.1.symm.injective (e1.trans e2.symm)
    have hval := congrArg Fin.val this; dsimp only at hval; omega
  have hF_le1 : ∀ L, (F L).card ≤ 1 := by
    intro L; apply Finset.card_le_one.2
    intro a ha b hb
    exact hx_inj (Subtype.ext ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2))
  have hR_le1 : ∀ L, (R L).card ≤ 1 := by
    intro L; apply Finset.card_le_one.2
    intro a ha b hb
    exact hx_inj (Subtype.ext ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2))
  -- Exact score check on all `(F, R)` with `|F| ≤ 1, |R| ≤ 1, Disjoint F R`:
  -- Weighted sum `∑ k : Fin 4, gw k * sortedPerimSign F R k.castSucc k.succ ≤ 2`!
  -- And for `F = {4}, R = {0}` (or any `|F| + |R| ≤ 1`), the weighted sum is `≤ 1 < 2`!
  have hcls_pair_bound : ∀ L : LinExt α, ∀ k : Fin 4,
      (∑ L' ∈ cls L, signOf L' (x k.castSucc).1 (x k.succ).1) ≤
        ((cls L).card : ℝ) * sortedPerimSign (F L) (R L) k.castSucc k.succ := by
    intro L k
    let i : Fin 5 := k.castSucc
    let j : Fin 5 := k.succ
    have hne : x i ≠ x j := fun h => by have := congrArg Fin.val (hx_inj h); simp [i, j] at this
    by_cases hfree : (i ∉ F L ∧ i ∉ R L) ∧ (j ∉ F L ∧ j ∉ R L)
    · have hsign0 : sortedPerimSign (F L) (R L) i j = 0 := by
        simp [sortedPerimSign, perimLevel, hfree.1.1, hfree.1.2, hfree.2.1, hfree.2.2]
      rw [hsign0, mul_zero]
      let swS : Equiv.Perm S := Equiv.swap (x i) (x j)
      let flip (L' : LinExt α) : LinExt α := permTwins hS swS L'
      have hflip_invol : ∀ L', flip (flip L') = L' := by
        intro L'; apply Subtype.ext; apply Equiv.ext; intro y
        change L'.1 (Equiv.Perm.ofSubtype swS (Equiv.Perm.ofSubtype swS y)) = L'.1 y
        by_cases hy : y ∈ S
        · rw [Equiv.Perm.ofSubtype_apply_of_mem swS hy,
            Equiv.Perm.ofSubtype_apply_of_mem swS (swS ⟨y, hy⟩).2]; simp [swS]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem swS hy,
            Equiv.Perm.ofSubtype_apply_of_not_mem swS hy]
      have hflip_cls : ∀ L' ∈ cls L, flip L' ∈ cls L := by
        intro L' hL'
        have hsig := (Finset.mem_filter.1 hL').2
        have hfst : first L' = first L := congrArg Prod.fst hsig
        have hsnd : last L' = last L := congrArg Prod.snd hsig
        have hfi : first L' ≠ (x i).1 := by rw [hfst]; simpa [F] using hfree.1.1
        have hfj : first L' ≠ (x j).1 := by rw [hfst]; simpa [F] using hfree.2.1
        have hri : last L' ≠ (x i).1 := by rw [hsnd]; simpa [R] using hfree.1.2
        have hrj : last L' ≠ (x j).1 := by rw [hsnd]; simpa [R] using hfree.2.2
        have hfix : ∀ y : α, y ≠ (x i).1 → y ≠ (x j).1 → Equiv.Perm.ofSubtype swS y = y := by
          intro y h1 h2
          by_cases hy : y ∈ S
          · rw [Equiv.Perm.ofSubtype_apply_of_mem swS hy]
            have h1' : (⟨y, hy⟩ : S) ≠ x i := fun h => h1 (congrArg Subtype.val h)
            have h2' : (⟨y, hy⟩ : S) ≠ x j := fun h => h2 (congrArg Subtype.val h)
            simp [swS, Equiv.swap_apply_of_ne_of_ne h1' h2']
          · exact Equiv.Perm.ofSubtype_apply_of_not_mem swS hy
        simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hsig]
        apply Prod.ext
        · change (flip L').1.symm ⟨0, by omega⟩ = L'.1.symm ⟨0, by omega⟩
          apply (flip L').1.injective
          rw [Equiv.apply_symm_apply]
          symm
          change L'.1 (Equiv.Perm.ofSubtype swS (first L')) = ⟨0, by omega⟩
          rw [hfix _ hfi hfj]; exact Equiv.apply_symm_apply L'.1 _
        · change (flip L').1.symm ⟨n - 1, by omega⟩ = L'.1.symm ⟨n - 1, by omega⟩
          apply (flip L').1.injective
          rw [Equiv.apply_symm_apply]
          symm
          change L'.1 (Equiv.Perm.ofSubtype swS (last L')) = ⟨n - 1, by omega⟩
          rw [hfix _ hri hrj]; exact Equiv.apply_symm_apply L'.1 _
      have hflip_sign : ∀ L', signOf (flip L') (x i).1 (x j).1 = -signOf L' (x i).1 (x j).1 := by
        intro L'
        have h1 : (flip L').1 (x i).1 = L'.1 (x j).1 := by
          change L'.1 (Equiv.Perm.ofSubtype swS (x i).1) = _
          rw [Equiv.Perm.ofSubtype_apply_of_mem swS (x i).2]; simp [swS]
        have h2 : (flip L').1 (x j).1 = L'.1 (x i).1 := by
          change L'.1 (Equiv.Perm.ofSubtype swS (x j).1) = _
          rw [Equiv.Perm.ofSubtype_apply_of_mem swS (x j).2]; simp [swS]
        unfold signOf LinExt.Before; rw [h1, h2]
        rcases lt_or_gt_of_ne (L'.1.injective.ne (Subtype.coe_ne_coe.2 hne)) with hlt | hgt
        · simp [hlt, lt_asymm hlt]
        · simp [hgt, lt_asymm hgt]
      have hsum_eq : (∑ L' ∈ cls L, signOf (flip L') (x i).1 (x j).1) =
          ∑ L' ∈ cls L, signOf L' (x i).1 (x j).1 :=
        Finset.sum_nbij flip (fun L' hL' => hflip_cls L' hL')
          (fun a _ b _ h => by rw [← hflip_invol a, ← hflip_invol b, h])
          (fun b hb => ⟨flip b, hflip_cls b hb, hflip_invol b⟩) (fun _ _ => rfl)
      have hneg : (∑ L' ∈ cls L, signOf L' (x i).1 (x j).1) =
          -(∑ L' ∈ cls L, signOf L' (x i).1 (x j).1) := by
        conv_lhs => rw [← hsum_eq]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun L' _ => hflip_sign L'
      linarith
    · have hpt : ∀ L' ∈ cls L, signOf L' (x i).1 (x j).1 ≤ sortedPerimSign (F L) (R L) i j := by
        intro L' hL'
        have hsig := (Finset.mem_filter.1 hL').2
        have hF_eq : first L' = first L := congrArg Prod.fst hsig
        have hR_eq : last L' = last L := congrArg Prod.snd hsig
        have hle1 : signOf L' (x i).1 (x j).1 ≤ 1 := by unfold signOf; split_ifs <;> norm_num
        have hneg1 : L'.1 (x j).1 < L'.1 (x i).1 → signOf L' (x i).1 (x j).1 = -1 := by
          intro hlt; unfold signOf LinExt.Before; simp [lt_asymm hlt]
        dsimp only [sortedPerimSign, perimLevel]
        by_cases hiF : i ∈ F L
        · simp only [hiF, ↓reduceIte]
          by_cases hjF : j ∈ F L <;> by_cases hjR : j ∈ R L <;>
            (simp only [hjF, hjR, ↓reduceIte]; norm_num; exact hle1)
        · by_cases hiR : i ∈ R L
          · have hi_last : L'.1 (x i).1 = ⟨n - 1, by omega⟩ := by
              have := (Finset.mem_filter.1 hiR).2
              rw [← hR_eq] at this; rw [← this]; simp [last]
            by_cases hjF : j ∈ F L
            · have hj_first : L'.1 (x j).1 = ⟨0, by omega⟩ := by
                have := (Finset.mem_filter.1 hjF).2
                rw [← hF_eq] at this; rw [← this]; simp [first]
              simp only [hiF, hiR, hjF, ↓reduceIte]; norm_num
              rw [hneg1 (by rw [hj_first, hi_last]; exact Fin.lt_def.2 (by dsimp only; omega))]
            · by_cases hjR : j ∈ R L
              · simp only [hiF, hiR, hjF, hjR, ↓reduceIte]; norm_num; exact hle1
              · have hj_lt : L'.1 (x j).1 < L'.1 (x i).1 := by
                  rw [hi_last]
                  have hlt := (L'.1 (x j).1).isLt
                  have hne' : L'.1 (x j).1 ≠ ⟨n - 1, by omega⟩ := fun h =>
                    hjR (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                      rw [← hR_eq]; simp [last, ← h]⟩)
                  exact Fin.lt_def.2 (by
                    have : (L'.1 (x j).1).val ≠ n - 1 := fun h => hne' (Fin.ext h)
                    dsimp only; omega)
                simp only [hiF, hiR, hjF, hjR, ↓reduceIte]; norm_num
                rw [hneg1 hj_lt]
          · by_cases hjF : j ∈ F L
            · have hj_first : L'.1 (x j).1 = ⟨0, by omega⟩ := by
                have := (Finset.mem_filter.1 hjF).2
                rw [← hF_eq] at this; rw [← this]; simp [first]
              have hj_lt : L'.1 (x j).1 < L'.1 (x i).1 := by
                rw [hj_first]
                have hne' : L'.1 (x i).1 ≠ ⟨0, by omega⟩ := fun h =>
                  hiF (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                    rw [← hF_eq]; simp [first, ← h]⟩)
                exact Fin.lt_def.2 (Nat.pos_of_ne_zero fun h => hne' (Fin.ext h))
              simp only [hiF, hiR, hjF, ↓reduceIte]; norm_num
              rw [hneg1 hj_lt]
            · by_cases hjR : j ∈ R L
              · simp only [hiF, hiR, hjF, hjR, ↓reduceIte]; norm_num; exact hle1
              · exact False.elim (hfree ⟨⟨hiF, hiR⟩, ⟨hjF, hjR⟩⟩)
      calc (∑ L' ∈ cls L, signOf L' (x i).1 (x j).1)
          ≤ ∑ _L' ∈ cls L, sortedPerimSign (F L) (R L) i j := Finset.sum_le_sum hpt
        _ = ((cls L).card : ℝ) * sortedPerimSign (F L) (R L) i j := by simp
  -- Algebraic score bound for `gw = (1, 2, 2, 1)` on ANY `|F| ≤ 1, |R| ≤ 1, Disjoint F R`:
  have hscore_le2 : ∀ (F0 R0 : Finset (Fin 5)), Disjoint F0 R0 → F0.card ≤ 1 → R0.card ≤ 1 →
      (∑ k : Fin 4, gw k * sortedPerimSign F0 R0 k.castSucc k.succ) ≤ 2 := by
    intro F0 R0 hdisj hF1 hR1
    have hscore_check : ∀ (fOpt rOpt : Option (Fin 5)),
        (∀ a b, fOpt = some a → rOpt = some b → a ≠ b) →
        (let F' : Finset (Fin 5) := fOpt.toFinset
         let R' : Finset (Fin 5) := rOpt.toFinset
         ∑ k : Fin 4, gw k * sortedPerimSign F' R' k.castSucc k.succ) ≤ 2 := by
      intro fOpt rOpt hne
      rcases fOpt with _ | a <;> rcases rOpt with _ | b
      · rw [Fin.sum_univ_four]; simp [gw, sortedPerimSign, perimLevel]
      · fin_cases b <;>
          (rw [Fin.sum_univ_four]; simp [gw, sortedPerimSign, perimLevel]; try norm_num)
      · fin_cases a <;>
          (rw [Fin.sum_univ_four]; simp [gw, sortedPerimSign, perimLevel]; try norm_num)
      · have hab : a ≠ b := hne a b rfl rfl
        fin_cases a <;> fin_cases b <;>
          first | exact False.elim (hab rfl)
                | (rw [Fin.sum_univ_four]; simp [gw, sortedPerimSign, perimLevel]; try norm_num)
    rcases Finset.card_le_one_iff_subset_singleton.1 hF1 with ⟨a, ha⟩
    rcases Finset.card_le_one_iff_subset_singleton.1 hR1 with ⟨b, hb⟩
    by_cases hFe : F0 = ∅
    · subst hFe
      by_cases hRe : R0 = ∅
      · subst hRe; simpa using hscore_check none none (by simp)
      · have hR_eq : R0 = {b} := Finset.eq_singleton_iff_nonempty_unique_mem.2
          ⟨Finset.nonempty_iff_ne_empty.2 hRe, fun z hz => Finset.mem_singleton.1 (hb hz)⟩
        subst hR_eq; simpa using hscore_check none (some b) (by simp)
    · have hF_eq : F0 = {a} := Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨Finset.nonempty_iff_ne_empty.2 hFe, fun z hz => Finset.mem_singleton.1 (ha hz)⟩
      subst hF_eq
      by_cases hRe : R0 = ∅
      · subst hRe; simpa using hscore_check (some a) none (by simp)
      · have hR_eq : R0 = {b} := Finset.eq_singleton_iff_nonempty_unique_mem.2
          ⟨Finset.nonempty_iff_ne_empty.2 hRe, fun z hz => Finset.mem_singleton.1 (hb hz)⟩
        subst hR_eq
        have hab : a ≠ b := fun h => Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self a)
          (by simp [h])
        simpa using hscore_check (some a) (some b) (fun _ _ h1 h2 => by
          cases h1; cases h2; exact hab)
  -- Find a realized `Lstar` whose class score is STRICTLY `< 2`!
  obtain ⟨Lstar, hLstar⟩ : ∃ Lstar : LinExt α,
      (∑ k : Fin 4, gw k * sortedPerimSign (F Lstar) (R Lstar) k.castSucc k.succ) < 2 := by
    obtain ⟨L₀⟩ : Nonempty (LinExt α) := (Nat.card_pos_iff.1 (card_linExt_pos (α := α))).1
    by_cases hboth : (F L₀).card = 1 ∧ (R L₀).card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hboth.1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hboth.2
      have hab : a ≠ b := fun h =>
        Finset.disjoint_left.1 (hFR_disj L₀)
          (show a ∈ F L₀ by rw [ha]; simp) (show a ∈ R L₀ by rw [hb, h]; simp)
      -- Permute twins so `4 ↦ a` and `0 ↦ b`!
      let τ1 : Equiv.Perm (Fin 5) := Equiv.swap (4 : Fin 5) a
      let b' : Fin 5 := τ1.symm b
      have hb'4 : b' ≠ 4 := fun h => by
        have h1 : b = τ1 4 := by
          have := congrArg τ1 h; dsimp only [b'] at this; rwa [Equiv.apply_symm_apply] at this
        have h2 : τ1 4 = a := Equiv.swap_apply_left 4 a
        exact hab (h1.trans h2).symm
      let τ2 : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) b'
      let τ : Equiv.Perm (Fin 5) := τ2.trans τ1
      have hτ4 : τ 4 = a := by
        have : τ2 4 = 4 := Equiv.swap_apply_of_ne_of_ne (by decide) hb'4.symm
        simp [τ, this, τ1]
      have hτ0 : τ 0 = b := by simp [τ, τ2, b']
      let eS : Fin 5 ≃ S := e.trans σ
      let πS : Equiv.Perm S := eS.symm.trans (τ.trans eS)
      let Lstar : LinExt α := permTwins hS πS L₀
      have hLstar_val : ∀ i : Fin 5, Lstar.1 (x i).1 = L₀.1 (x (τ i)).1 := by
        intro i
        change L₀.1 (Equiv.Perm.ofSubtype πS (x i).1) = _
        rw [Equiv.Perm.ofSubtype_apply_of_mem πS (x i).2]
        change L₀.1 (eS (τ (eS.symm (eS i)))).1 = _
        simp [eS, x]
      have hF_star : F Lstar = {4} := by
        ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have : first Lstar = (x i).1 ↔ Lstar.1 (x i).1 = ⟨0, by omega⟩ :=
          ⟨fun h => by rw [← h]; simp [first], fun h => by simp [first, ← h]⟩
        rw [this, hLstar_val]
        have : L₀.1 (x (τ i)).1 = ⟨0, by omega⟩ ↔ τ i ∈ F L₀ := by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => by simp [first, ← h], fun h => by rw [← h]; simp [first]⟩
        rw [this, ha, Finset.mem_singleton, ← hτ4, τ.injective.eq_iff]
      have hR_star : R Lstar = {0} := by
        ext i; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have : last Lstar = (x i).1 ↔ Lstar.1 (x i).1 = ⟨n - 1, by omega⟩ :=
          ⟨fun h => by rw [← h]; simp [last], fun h => by simp [last, ← h]⟩
        rw [this, hLstar_val]
        have : L₀.1 (x (τ i)).1 = ⟨n - 1, by omega⟩ ↔ τ i ∈ R L₀ := by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => by simp [last, ← h], fun h => by rw [← h]; simp [last]⟩
        rw [this, hb, Finset.mem_singleton, ← hτ0, τ.injective.eq_iff]
      refine ⟨Lstar, ?_⟩
      rw [hF_star, hR_star, Fin.sum_univ_four]
      simp [gw, sortedPerimSign, perimLevel]; try norm_num
    · refine ⟨L₀, ?_⟩
      have hF1 := hF_le1 L₀; have hR1 := hR_le1 L₀
      rcases Finset.card_le_one_iff_subset_singleton.1 hF1 with ⟨a, ha⟩
      rcases Finset.card_le_one_iff_subset_singleton.1 hR1 with ⟨b, hb⟩
      by_cases hFe : F L₀ = ∅
      · rw [hFe]
        by_cases hRe : R L₀ = ∅
        · rw [hRe, Fin.sum_univ_four]; simp [gw, sortedPerimSign, perimLevel]
        · have hR_eq : R L₀ = {b} := Finset.eq_singleton_iff_nonempty_unique_mem.2
            ⟨Finset.nonempty_iff_ne_empty.2 hRe, fun z hz => Finset.mem_singleton.1 (hb hz)⟩
          rw [hR_eq]; fin_cases b <;>
            (rw [Fin.sum_univ_four]; simp [gw, sortedPerimSign, perimLevel]; try norm_num)
      · have hF_eq : F L₀ = {a} := Finset.eq_singleton_iff_nonempty_unique_mem.2
          ⟨Finset.nonempty_iff_ne_empty.2 hFe, fun z hz => Finset.mem_singleton.1 (ha hz)⟩
        have hRe : R L₀ = ∅ := by
          by_contra hne
          have hR_eq : R L₀ = {b} := Finset.eq_singleton_iff_nonempty_unique_mem.2
            ⟨Finset.nonempty_iff_ne_empty.2 hne, fun z hz => Finset.mem_singleton.1 (hb hz)⟩
          exact hboth ⟨by rw [hF_eq]; simp, by rw [hR_eq]; simp⟩
        rw [hF_eq, hRe]; fin_cases a <;>
          (rw [Fin.sum_univ_four]; simp [gw, sortedPerimSign, perimLevel]; try norm_num)
  -- Sum over `pinSig` fibers for the strict `< 2` contradiction!
  have hcls_bound : ∀ L : LinExt α,
      (∑ L' ∈ cls L, w L' * ∑ k : Fin 4, gw k * signOf L' (x k.castSucc).1 (x k.succ).1) ≤
      ((cls L).card : ℝ) * w L *
        ∑ k : Fin 4, gw k * sortedPerimSign (F L) (R L) k.castSucc k.succ := by
    intro L
    have hc : (∑ L' ∈ cls L, w L' * ∑ k : Fin 4, gw k * signOf L' (x k.castSucc).1 (x k.succ).1) =
        w L * ∑ k : Fin 4, gw k * ∑ L' ∈ cls L, signOf L' (x k.castSucc).1 (x k.succ).1 := by
      have h1 : (∑ L' ∈ cls L, w L' * ∑ k : Fin 4, gw k * signOf L' (x k.castSucc).1 (x k.succ).1) =
          w L * ∑ L' ∈ cls L, ∑ k : Fin 4, gw k * signOf L' (x k.castSucc).1 (x k.succ).1 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L' hL' => by rw [hcls_w L L' hL']
      rw [h1]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
    rw [hc]
    have hle : (∑ k : Fin 4, gw k * ∑ L' ∈ cls L, signOf L' (x k.castSucc).1 (x k.succ).1) ≤
        ((cls L).card : ℝ) * ∑ k : Fin 4, gw k * sortedPerimSign (F L) (R L) k.castSucc k.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hgw : 0 ≤ gw k := by dsimp only [gw]; split_ifs <;> norm_num
      have := mul_le_mul_of_nonneg_left (hcls_pair_bound L k) hgw
      linarith
    have hwpos := hw L
    nlinarith
  let sigs := (Finset.univ : Finset (LinExt α)).image pinSig
  have hpart : ∀ g : LinExt α → ℝ,
      (∑ L : LinExt α, g L) =
        ∑ s ∈ sigs, ∑ L' ∈ Finset.univ.filter (fun L => pinSig L = s), g L' := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := sigs) (g := pinSig)]
    intro L _; exact Finset.mem_image_of_mem _ (Finset.mem_univ L)
  have hZpos : 0 < ∑ L : LinExt α, w L := by
    have hneL : Nonempty (LinExt α) := (Nat.card_pos_iff.1 (card_linExt_pos (α := α))).1
    exact Finset.sum_pos (fun L _ => hw L) Finset.univ_nonempty
  have hglobal_lt :
      (∑ L : LinExt α, w L * ∑ k : Fin 4, gw k * signOf L (x k.castSucc).1 (x k.succ).1) <
      (∑ L : LinExt α, w L) * 2 := by
    rw [hpart, hpart (fun L => w L), Finset.sum_mul]
    refine Finset.sum_lt_sum ?_ ?_
    · intro s hs
      obtain ⟨L, _, rfl⟩ := Finset.mem_image.1 hs
      have hsumw : (∑ L' ∈ cls L, w L') = ((cls L).card : ℝ) * w L := by
        calc (∑ L' ∈ cls L, w L') = ∑ _L' ∈ cls L, w L :=
              Finset.sum_congr rfl fun L' hL' => hcls_w L L' hL'
          _ = ((cls L).card : ℝ) * w L := by simp
      change (∑ L' ∈ cls L, w L' * _) ≤ (∑ L' ∈ cls L, w L') * 2
      rw [hsumw]
      have h1 := hcls_bound L
      have h2 := hscore_le2 (F L) (R L) (hFR_disj L) (hF_le1 L) (hR_le1 L)
      have hcw_nn : 0 ≤ ((cls L).card : ℝ) * w L := mul_nonneg (Nat.cast_nonneg _) (hw L).le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hcw_nn)
    · refine ⟨pinSig Lstar, Finset.mem_image_of_mem _ (Finset.mem_univ Lstar), ?_⟩
      have hsumw : (∑ L' ∈ cls Lstar, w L') = ((cls Lstar).card : ℝ) * w Lstar := by
        calc (∑ L' ∈ cls Lstar, w L') = ∑ _L' ∈ cls Lstar, w Lstar :=
              Finset.sum_congr rfl fun L' hL' => hcls_w Lstar L' hL'
          _ = ((cls Lstar).card : ℝ) * w Lstar := by simp
      change (∑ L' ∈ cls Lstar, w L' * _) < (∑ L' ∈ cls Lstar, w L') * 2
      rw [hsumw]
      have h1 := hcls_bound Lstar
      have hcp : (0 : ℝ) < (cls Lstar).card :=
        by exact_mod_cast Finset.card_pos.2 ⟨Lstar, by simp [cls]⟩
      have hcw_pos : 0 < ((cls Lstar).card : ℝ) * w Lstar := mul_pos hcp (hw Lstar)
      exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hLstar hcw_pos)
  have hrew : (∑ k : Fin 4, gw k * wSignedBias w (x k.castSucc).1 (x k.succ).1) =
      (∑ L : LinExt α, w L * ∑ k : Fin 4, gw k * signOf L (x k.castSucc).1 (x k.succ).1) /
        (∑ L : LinExt α, w L) := by
    have h1 : ∀ k : Fin 4,
        gw k * wSignedBias w (x k.castSucc).1 (x k.succ).1 =
        (∑ L : LinExt α, w L * (gw k * signOf L (x k.castSucc).1 (x k.succ).1)) /
          (∑ L : LinExt α, w L) := by
      intro k
      rw [wSignedBias_eq_avg hw, ← mul_div_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun L _ => by ring
    simp_rw [h1, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun L _ => by rw [Finset.mul_sum]
  have hdiv_lt : (∑ k : Fin 4, gw k * wSignedBias w (x k.castSucc).1 (x k.succ).1) < 2 := by
    rw [hrew, div_lt_iff₀ hZpos, mul_comm]; exact hglobal_lt
  linarith

end EndpointTilt


end DesignatedAntichainBalance
