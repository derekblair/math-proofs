import MathProofs.DesignatedAntichainBalance.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Central
import Mathlib.GroupTheory.Perm.Fin

/-!
# Exchangeable Perimeters, Baseline Injections, and Weighted Perimeter Balance

Formalizes the unconditional full-poset exchangeable-perimeter theorems of PR #146:
- `baseline_prob_ge_pow`: `P[IsBaseline T] ≥ 1 / n^(ℓ + r)` under `HasSideCaps T ℓ r`
  (`ℓ + r < |T|`),
- `baseline_prob_ge_choose`: universal baseline lower bound
  `P[IsBaseline T] ≥ 1 / (C(n, |T|) * C(n - |T|, ⌊(n - |T|) / 2⌋))`,
- `weighted_perimeter_balance`: master weighted double-sum theorem reducing strict balance to
  sorted-perimeter score verification,
- `sparse_perimeter_balance`: `|T| ≥ max(3(ℓ + r) + 1, 2)` suffices with margin
  `1/3 + 1/(6 n^(ℓ+r))`,
- `cap_two_two_ten_balance`: `|T| ≥ 10` suffices for cap `(2, 2)` (`W10`, total 31, max score 10),
- `cap_two_one_seven_balance` / `cap_one_two_seven_balance`: `|T| ≥ 7` suffices for caps `(2, 1)`
  and `(1, 2)` (`W7`, total 21, max score 7),
- `cap_one_sided_lower_balance` / `cap_one_sided_upper_balance`: `|T| ≥ 2k + 1` suffices for
  one-sided caps `(k, 0)` and `(0, k)` (`1 ≤ k`),
- `relaxed_nine_obstruction`, `relaxed_one_sided_sharp`, and
  `abstract_four_twin_tilt_obstruction`: sharpness for the abstract exchangeable-middle and
  4-twin endpoint-tilt relaxations (the positive endpoint-tilt theorems on internal twins live in
  `EndpointTilt.lean`).
-/

namespace DesignatedAntichainBalance

open Finset PosetSharedMiddle

section BaselineAndSlots

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- A linear extension `L` is in the baseline event for `T` if every lower distinguisher precedes
every element of `T` and every upper distinguisher follows every element of `T`. -/
def IsBaseline (T : Finset α) (L : LinExt α) : Prop :=
  (∀ d ∈ lowerDist T, ∀ t ∈ T, L.Before d t) ∧
  (∀ u ∈ upperDist T, ∀ t ∈ T, L.Before t u)

/-- Swapping two elements of `T` in a baseline extension produces another baseline extension. -/
theorem unbiasedOn_baseline {T : Finset α} (hT : IsDesignatedAntichain T) :
    UnbiasedOn T (IsBaseline T) := by
  classical
  intro a ha b hb hne
  let sw : α ≃ α := Equiv.swap a b
  have hsw_ext : ∀ L : LinExt α, IsBaseline T L →
      ∀ x y : α, x < y → L.1 (sw x) < L.1 (sw y) := by
    intro L hbase x y hxy
    by_cases hxT : x ∈ T
    · have hyU : y ∈ upperDist T :=
        mem_upperDist.2 ⟨fun hyT => hT.not_le hxT hyT hxy.ne hxy.le, x, hxT, hxy⟩
      have hya : y ≠ a := fun h => (mem_upperDist.1 hyU).1 (h ▸ ha)
      have hyb : y ≠ b := fun h => (mem_upperDist.1 hyU).1 (h ▸ hb)
      have hswx : sw x ∈ T := by
        by_cases hxa : x = a
        · rw [hxa]; simp [sw, hb]
        · by_cases hxb : x = b
          · rw [hxb]; simp [sw, ha]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb, hxT]
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact hbase.2 y hyU (sw x) hswx
    · by_cases hyT : y ∈ T
      · have hxD : x ∈ lowerDist T := mem_lowerDist.2 ⟨hxT, y, hyT, hxy⟩
        have hxa : x ≠ a := fun h => hxT (h ▸ ha)
        have hxb : x ≠ b := fun h => hxT (h ▸ hb)
        have hswy : sw y ∈ T := by
          by_cases hya : y = a
          · rw [hya]; simp [sw, hb]
          · by_cases hyb : y = b
            · rw [hyb]; simp [sw, ha]
            · simp [sw, Equiv.swap_apply_of_ne_of_ne hya hyb, hyT]
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        exact hbase.1 x hxD (sw y) hswy
      · have hxa : x ≠ a := fun h => hxT (h ▸ ha)
        have hxb : x ≠ b := fun h => hxT (h ▸ hb)
        have hya : y ≠ a := fun h => hyT (h ▸ ha)
        have hyb : y ≠ b := fun h => hyT (h ▸ hb)
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact L.2 hxy
  have hsw_base : ∀ L : LinExt α, (hbase : IsBaseline T L) →
      IsBaseline T ⟨sw.trans L.1, hsw_ext L hbase⟩ := by
    intro L hbase
    refine ⟨fun d hd t ht => ?_, fun u hu t ht => ?_⟩
    · have hda : d ≠ a := fun h => (mem_lowerDist.1 hd).1 (h ▸ ha)
      have hdb : d ≠ b := fun h => (mem_lowerDist.1 hd).1 (h ▸ hb)
      have hswt : sw t ∈ T := by
        by_cases hta : t = a
        · rw [hta]; simp [sw, hb]
        · by_cases htb : t = b
          · rw [htb]; simp [sw, ha]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hta htb, ht]
      change L.1 (sw d) < L.1 (sw t)
      rw [Equiv.swap_apply_of_ne_of_ne hda hdb]
      exact hbase.1 d hd (sw t) hswt
    · have hua : u ≠ a := fun h => (mem_upperDist.1 hu).1 (h ▸ ha)
      have hub : u ≠ b := fun h => (mem_upperDist.1 hu).1 (h ▸ hb)
      have hswt : sw t ∈ T := by
        by_cases hta : t = a
        · rw [hta]; simp [sw, hb]
        · by_cases htb : t = b
          · rw [htb]; simp [sw, ha]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hta htb, ht]
      change L.1 (sw t) < L.1 (sw u)
      rw [Equiv.swap_apply_of_ne_of_ne hua hub]
      exact hbase.2 u hu (sw t) hswt
  let flipB (L : {L : LinExt α // IsBaseline T L}) : {L : LinExt α // IsBaseline T L} :=
    ⟨⟨sw.trans L.1.1, hsw_ext L.1 L.2⟩, hsw_base L.1 L.2⟩
  have hinvol : ∀ L : {L : LinExt α // IsBaseline T L}, flipB (flipB L) = L := by
    intro L; apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
    simp [flipB, sw]
  let e : {L : LinExt α // IsBaseline T L ∧ L.Before a b} ≃
      {L : LinExt α // IsBaseline T L ∧ L.Before b a} :=
    { toFun := fun L => ⟨(flipB ⟨L.1, L.2.1⟩).1, (flipB ⟨L.1, L.2.1⟩).2, by
        change L.1.1 (sw b) < L.1.1 (sw a)
        simpa [sw, LinExt.Before] using L.2.2⟩
      invFun := fun L => ⟨(flipB ⟨L.1, L.2.1⟩).1, (flipB ⟨L.1, L.2.1⟩).2, by
        change L.1.1 (sw a) < L.1.1 (sw b)
        simpa [sw, LinExt.Before] using L.2.2⟩
      left_inv := fun L => by
        apply Subtype.ext
        change (flipB (flipB ⟨L.1, L.2.1⟩)).1 = L.1
        rw [hinvol]
      right_inv := fun L => by
        apply Subtype.ext
        change (flipB (flipB ⟨L.1, L.2.1⟩)).1 = L.1
        rw [hinvol] }
  exact Nat.card_congr e

/-- Sorted `Fin |α|` positions occupied by elements of `T` in linear extension `L`. -/
noncomputable def tSlot (L : LinExt α) (T : Finset α) :
    Fin T.card ↪o Fin (Fintype.card α) := by
  classical
  exact (T.image L.1).orderEmbOfFin (by rw [card_image_of_injective _ L.1.injective])

/-- Elements of `T` listed in the order in which they appear in `L`. -/
noncomputable def tElem (L : LinExt α) (T : Finset α) (i : Fin T.card) : α :=
  L.1.symm (tSlot L T i)

theorem tElem_mem (L : LinExt α) (T : Finset α) (i : Fin T.card) : tElem L T i ∈ T := by
  classical
  have hmem : tSlot L T i ∈ T.image L.1 := Finset.orderEmbOfFin_mem _ _ i
  obtain ⟨t, ht, hEq⟩ := Finset.mem_image.1 hmem
  simpa [tElem, ← hEq] using ht

theorem apply_tElem (L : LinExt α) (T : Finset α) (i : Fin T.card) :
    L.1 (tElem L T i) = tSlot L T i := by
  simp [tElem]

theorem tElem_injective (L : LinExt α) (T : Finset α) : Function.Injective (tElem L T) := by
  intro i j hij
  exact (tSlot L T).injective (L.1.symm.injective hij)

theorem exists_tElem_eq (L : LinExt α) {T : Finset α} {t : α} (ht : t ∈ T) :
    ∃ i : Fin T.card, tElem L T i = t := by
  classical
  have hmem : L.1 t ∈ T.image L.1 := Finset.mem_image_of_mem L.1 ht
  have hrange : Set.range (tSlot L T) = (T.image L.1 : Set (Fin (Fintype.card α))) :=
    Finset.range_orderEmbOfFin _ _
  have hmem' : L.1 t ∈ Set.range (tSlot L T) := by rw [hrange]; exact hmem
  obtain ⟨i, hi⟩ := hmem'
  exact ⟨i, by simp [tElem, hi]⟩

theorem tElem_before_iff (L : LinExt α) (T : Finset α) (i j : Fin T.card) :
    L.Before (tElem L T i) (tElem L T j) ↔ i < j := by
  simp [LinExt.Before, apply_tElem]

/-- Under lower cap `ℓ`, every lower distinguisher precedes the `(ℓ + 1)`-st `T`-slot in `L`. -/
theorem lowerDist_lt_tSlot_cap {T : Finset α} (hT : IsDesignatedAntichain T) {ℓ r : ℕ}
    (hcaps : HasSideCaps T ℓ r) (hℓ : ℓ < T.card) (L : LinExt α)
    {d : α} (hd : d ∈ lowerDist T) : L.1 d < tSlot L T ⟨ℓ, hℓ⟩ := by
  classical
  let pref : Finset α := (Finset.univ.filter fun i : Fin T.card => i.val ≤ ℓ).image (tElem L T)
  have hpref_card : pref.card = ℓ + 1 := by
    rw [card_image_of_injective _ (tElem_injective L T)]
    have hfilt : (Finset.univ.filter fun i : Fin T.card => i.val ≤ ℓ).card = ℓ + 1 := by
      have heq : Finset.univ.filter (fun i : Fin T.card => i.val ≤ ℓ) =
          (Finset.range (ℓ + 1)).attach.image fun k => ⟨k.1, by
            have hk := Finset.mem_range.1 k.2; omega⟩ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
          mem_range, true_and]
        constructor
        · intro hi; exact ⟨i.1, by omega, Fin.ext rfl⟩
        · rintro ⟨k, hk, hki⟩; have : k = i.1 := congrArg Fin.val hki; omega
      rw [heq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    exact hfilt
  have hcap : (omissionSet T d).card < pref.card := by
    have := hcaps.1 d hd; omega
  obtain ⟨t, htpref, htnom⟩ : ∃ t ∈ pref, t ∉ omissionSet T d := by
    by_contra hall
    push Not at hall
    have hle := card_le_card (show pref ⊆ omissionSet T d from hall)
    omega
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 htpref
  have hile : i.val ≤ ℓ := (Finset.mem_filter.1 hi).2
  have hdt : d < tElem L T i :=
    lt_of_mem_lowerDist_not_mem_omission hT hd (tElem_mem L T i) htnom
  have h1 : L.1 d < tSlot L T i := by rw [← apply_tElem]; exact L.2 hdt
  have h2 : tSlot L T i ≤ tSlot L T ⟨ℓ, hℓ⟩ := (tSlot L T).monotone hile
  exact lt_of_lt_of_le h1 h2

/-- Under upper cap `r`, every upper distinguisher follows the `(m - 1 - r)`-th `T`-slot in `L`. -/
theorem tSlot_cap_lt_upperDist {T : Finset α} (hT : IsDesignatedAntichain T) {ℓ r : ℕ}
    (hcaps : HasSideCaps T ℓ r) (hr : r < T.card) (L : LinExt α)
    {u : α} (hu : u ∈ upperDist T) :
    tSlot L T ⟨T.card - 1 - r, by omega⟩ < L.1 u := by
  classical
  let suff : Finset α :=
    (Finset.univ.filter fun i : Fin T.card => T.card - 1 - r ≤ i.val).image (tElem L T)
  have hsuff_card : suff.card = r + 1 := by
    rw [card_image_of_injective _ (tElem_injective L T)]
    have heq : Finset.univ.filter (fun i : Fin T.card => T.card - 1 - r ≤ i.val) =
        (Finset.range (r + 1)).attach.image fun k =>
          ⟨T.card - 1 - r + k.1, by have hk := Finset.mem_range.1 k.2; omega⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
        mem_range, true_and]
      constructor
      · intro hi
        have hilt := i.isLt
        refine ⟨i.1 - (T.card - 1 - r), by omega, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨k, hk, hki⟩
        have : T.card - 1 - r + k = i.1 := congrArg Fin.val hki
        omega
    rw [heq, card_image_of_injective]
    · simp
    · intro a b hab
      have : T.card - 1 - r + a.1 = T.card - 1 - r + b.1 := congrArg Fin.val hab
      exact Subtype.ext (by omega)
  have hcap : (omissionSet T u).card < suff.card := by
    have := hcaps.2 u hu; omega
  obtain ⟨t, htsuff, htnom⟩ : ∃ t ∈ suff, t ∉ omissionSet T u := by
    by_contra hall
    push Not at hall
    have hle := card_le_card (show suff ⊆ omissionSet T u from hall)
    omega
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 htsuff
  have hile : T.card - 1 - r ≤ i.val := (Finset.mem_filter.1 hi).2
  have htu : tElem L T i < u :=
    lt_of_mem_upperDist_not_mem_omission hT hu (tElem_mem L T i) htnom
  have h1 : tSlot L T i < L.1 u := by rw [← apply_tElem]; exact L.2 htu
  have h2 : tSlot L T ⟨T.card - 1 - r, by omega⟩ ≤ tSlot L T i := (tSlot L T).monotone hile
  exact lt_of_le_of_lt h2 h1

/-- Helper: build a `LinExt α` from any strictly monotone injective key into a linear order. -/
noncomputable def linExtOfKey {β : Type*} [LinearOrder β] (key : α → β)
    (hinj : Function.Injective key) (hmono : ∀ x y : α, x < y → key x < key y) :
    LinExt α := by
  classical
  let img := Finset.univ.image key
  have hcard : img.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  let emb : Fin (Fintype.card α) ↪o β := img.orderEmbOfFin hcard
  have hsurj : ∀ x : α, key x ∈ Set.range emb := by
    intro x
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem key (Finset.mem_univ x)
  let r : α → Fin (Fintype.card α) := fun x => Classical.choose (hsurj x)
  have hr_spec : ∀ x : α, emb (r x) = key x := fun x => Classical.choose_spec (hsurj x)
  have hr_lt : ∀ x y : α, r x < r y ↔ key x < key y := by
    intro x y
    rw [← emb.lt_iff_lt, hr_spec, hr_spec]
  have hr_inj : Function.Injective r := by
    intro x y hxy
    exact hinj (by rw [← hr_spec x, ← hr_spec y, hxy])
  let e : α ≃ Fin (Fintype.card α) :=
    Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).2 ⟨hr_inj, by simp⟩)
  exact ⟨e, fun x y hxy => (hr_lt x y).2 (hmono x y hxy)⟩

theorem linExtOfKey_before_iff {β : Type*} [LinearOrder β] (key : α → β)
    (hinj : Function.Injective key) (hmono : ∀ x y : α, x < y → key x < key y) (x y : α) :
    (linExtOfKey key hinj hmono).Before x y ↔ key x < key y := by
  classical
  dsimp only [linExtOfKey, LinExt.Before, Equiv.ofBijective_apply]
  let img := Finset.univ.image key
  have hcard : img.card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  let emb : Fin (Fintype.card α) ↪o β := img.orderEmbOfFin hcard
  have hx := Classical.choose_spec (show key x ∈ Set.range emb by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem key (Finset.mem_univ x))
  have hy := Classical.choose_spec (show key y ∈ Set.range emb by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem key (Finset.mem_univ y))
  rw [← emb.lt_iff_lt]
  exact ⟨fun h => by simpa [hx, hy] using h, fun h => by simpa [hx, hy] using h⟩

/-- Two linear extensions with the same `Before` relation on all pairs are equal. -/
theorem linExt_ext_of_before_iff {L₁ L₂ : LinExt α}
    (h : ∀ x y : α, L₁.Before x y ↔ L₂.Before x y) : L₁ = L₂ := by
  classical
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Fin.ext
  have hcard : ∀ L : LinExt α,
      (L.1 x).val = (Finset.univ.filter fun y : α => L.Before y x).card := by
    intro L
    have heq : Finset.univ.filter (fun y : α => L.Before y x) =
        (Finset.range (L.1 x).val).attach.image fun k =>
          L.1.symm ⟨k.1, lt_trans (Finset.mem_range.1 k.2) (L.1 x).isLt⟩ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      unfold LinExt.Before
      constructor
      · intro hy
        exact ⟨(L.1 y).val, hy, by simp⟩
      · rintro ⟨k, hk, rfl⟩
        simpa [Fin.lt_def] using hk
    rw [heq, card_image_of_injective]
    · simp
    · intro a b hab
      have := L.1.symm.injective hab
      exact Subtype.ext (congrArg Fin.val this)
  rw [hcard L₁, hcard L₂]
  congr 1; ext y; simp [h y x]

/-- **Baseline Mass Lower Bound (Perimeter-Cap Power Form)**:
under `HasSideCaps T ℓ r` with `ℓ + r < T.card`, `P[IsBaseline T] ≥ 1 / n^(ℓ + r)`. -/
theorem baseline_prob_ge_pow {T : Finset α} (hT : IsDesignatedAntichain T) {ℓ r : ℕ}
    (hcaps : HasSideCaps T ℓ r) (hcard : ℓ + r < T.card) :
    1 / ((Fintype.card α : ℝ) ^ (ℓ + r)) ≤ prob (IsBaseline T) := by
  classical
  have hℓ : ℓ < T.card := by omega
  have hr : r < T.card := by omega
  let n := Fintype.card α
  -- Map each `L : LinExt α` to a baseline extension plus the `(ℓ + r)` original perimeter slots.
  let idxOf (L : LinExt α) (x : α) : Option (Fin T.card) :=
    if hx : x ∈ T then some (Classical.choose (exists_tElem_eq L hx)) else none
  have hidx_eq : ∀ L x (hx : x ∈ T),
      tElem L T (Classical.choose (exists_tElem_eq L hx)) = x :=
    fun L x hx => Classical.choose_spec (exists_tElem_eq L hx)
  let key (L : LinExt α) (x : α) : ℕ ×ₗ ℕ :=
    match idxOf L x with
    | some i =>
      if i.val < ℓ then toLex (2 * (tSlot L T ⟨ℓ, hℓ⟩).val, i.val)
      else if T.card - r ≤ i.val then
        toLex (2 * (tSlot L T ⟨T.card - 1 - r, by omega⟩).val + 2, i.val)
      else toLex (2 * (L.1 x).val + 1, 0)
    | none => toLex (2 * (L.1 x).val + 1, 0)
  have hanch_le : ∀ L : LinExt α,
      (tSlot L T ⟨ℓ, hℓ⟩).val ≤ (tSlot L T ⟨T.card - 1 - r, by omega⟩).val := fun L =>
    (tSlot L T).monotone (show ℓ ≤ T.card - 1 - r by omega)
  have hkey_inj : ∀ L : LinExt α, Function.Injective (key L) := by
    intro L x y hxy
    have hidx_inj : ∀ {x y : α} {i j : Fin T.card},
        idxOf L x = some i → idxOf L y = some j → i = j → x = y := by
      intro x y i j hx hy hij
      dsimp only [idxOf] at hx hy
      split_ifs at hx with hxT
      split_ifs at hy with hyT
      have hi := Option.some.inj hx
      have hj := Option.some.inj hy
      rw [← hidx_eq L x hxT, ← hidx_eq L y hyT, hi, hj, hij]
    dsimp only [key] at hxy
    cases hx : idxOf L x with
    | none =>
      cases hy : idxOf L y with
      | none =>
        simp only [hx, hy] at hxy
        have h1 : (L.1 x).val = (L.1 y).val := by
          have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        exact L.1.injective (Fin.ext h1)
      | some j =>
        simp only [hx, hy] at hxy
        split_ifs at hxy with hj1 hj2
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · have h1 : (L.1 x).val = (L.1 y).val := by
            have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
          exact L.1.injective (Fin.ext h1)
    | some i =>
      cases hy : idxOf L y with
      | none =>
        simp only [hx, hy] at hxy
        split_ifs at hxy with hi1 hi2
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · have h1 : (L.1 x).val = (L.1 y).val := by
            have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
          exact L.1.injective (Fin.ext h1)
      | some j =>
        simp only [hx, hy] at hxy
        have hale := hanch_le L
        split_ifs at hxy with hi1 hj1 hj2 hi2 hj3 hj4 hi3 hj5
        · exact hidx_inj hx hy (Fin.ext (congrArg (fun p => (ofLex p).2) hxy))
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · exact hidx_inj hx hy (Fin.ext (congrArg (fun p => (ofLex p).2) hxy))
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
        · have h1 : (L.1 x).val = (L.1 y).val := by
            have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
          exact L.1.injective (Fin.ext h1)
  have hkey_mono : ∀ L : LinExt α, ∀ x y : α, x < y → key L x < key L y := by
    intro L x y hxy
    have hLxLy : (L.1 x).val < (L.1 y).val := L.2 hxy
    have hale := hanch_le L
    dsimp only [key]
    cases hx : idxOf L x with
    | none =>
      have hxnot : x ∉ T := by
        dsimp only [idxOf] at hx; split_ifs at hx with h; exact h
      cases hy : idxOf L y with
      | none =>
        exact Prod.Lex.left _ _ (by omega)
      | some j =>
        have hyT : y ∈ T := by
          dsimp only [idxOf] at hy; split_ifs at hy with h; exact h
        have hxD : x ∈ lowerDist T := mem_lowerDist.2 ⟨hxnot, y, hyT, hxy⟩
        have hltL : (L.1 x).val < (tSlot L T ⟨ℓ, hℓ⟩).val :=
          lowerDist_lt_tSlot_cap hT hcaps hℓ L hxD
        dsimp only
        split_ifs <;> exact Prod.Lex.left _ _ (by omega)
    | some i =>
      have hxT : x ∈ T := by
        dsimp only [idxOf] at hx; split_ifs at hx with h; exact h
      have hynot : y ∉ T := fun hyT => hT.not_le hxT hyT hxy.ne hxy.le
      have hy : idxOf L y = none := by dsimp only [idxOf]; simp [hynot]
      have hyU : y ∈ upperDist T := mem_upperDist.2 ⟨hynot, x, hxT, hxy⟩
      have hltR : (tSlot L T ⟨T.card - 1 - r, by omega⟩).val < (L.1 y).val :=
        tSlot_cap_lt_upperDist hT hcaps hr L hyU
      rw [hy]; dsimp only
      split_ifs <;> exact Prod.Lex.left _ _ (by omega)
  let toBase (L : LinExt α) : LinExt α := linExtOfKey (key L) (hkey_inj L) (hkey_mono L)
  have htoBase_base : ∀ L : LinExt α, IsBaseline T (toBase L) := by
    intro L
    have hale := hanch_le L
    refine ⟨fun d hd t ht => ?_, fun u hu t ht => ?_⟩
    · rw [linExtOfKey_before_iff]
      have hdnot : d ∉ T := (mem_lowerDist.1 hd).1
      have hdi : idxOf L d = none := by dsimp only [idxOf]; simp [hdnot]
      have hti : idxOf L t = some (Classical.choose (exists_tElem_eq L ht)) := by
        dsimp only [idxOf]; simp [ht]
      have hltL : (L.1 d).val < (tSlot L T ⟨ℓ, hℓ⟩).val :=
        lowerDist_lt_tSlot_cap hT hcaps hℓ L hd
      dsimp only [key]
      rw [hdi, hti]; dsimp only
      split_ifs with h1 h2
      · exact Prod.Lex.left _ _ (by omega)
      · exact Prod.Lex.left _ _ (by omega)
      · have hi_ge : ℓ ≤ (Classical.choose (exists_tElem_eq L ht)).val := by omega
        have ht_ge : (tSlot L T ⟨ℓ, hℓ⟩).val ≤ (L.1 t).val := by
          have := (tSlot L T).monotone (show (⟨ℓ, hℓ⟩ : Fin T.card) ≤
            Classical.choose (exists_tElem_eq L ht) from Fin.le_def.2 hi_ge)
          have heq := hidx_eq L t ht
          rw [← apply_tElem L T (Classical.choose (exists_tElem_eq L ht)), heq] at this
          exact this
        exact Prod.Lex.left _ _ (by omega)
    · rw [linExtOfKey_before_iff]
      have hunot : u ∉ T := (mem_upperDist.1 hu).1
      have hui : idxOf L u = none := by dsimp only [idxOf]; simp [hunot]
      have hti : idxOf L t = some (Classical.choose (exists_tElem_eq L ht)) := by
        dsimp only [idxOf]; simp [ht]
      have hltR : (tSlot L T ⟨T.card - 1 - r, by omega⟩).val < (L.1 u).val :=
        tSlot_cap_lt_upperDist hT hcaps hr L hu
      dsimp only [key]
      rw [hui, hti]; dsimp only
      split_ifs with h1 h2
      · exact Prod.Lex.left _ _ (by omega)
      · exact Prod.Lex.left _ _ (by omega)
      · have hi_le : (Classical.choose (exists_tElem_eq L ht)).val ≤ T.card - 1 - r := by omega
        have ht_le : (L.1 t).val ≤ (tSlot L T ⟨T.card - 1 - r, by omega⟩).val := by
          have := (tSlot L T).monotone (show Classical.choose (exists_tElem_eq L ht) ≤
            (⟨T.card - 1 - r, by omega⟩ : Fin T.card) from Fin.le_def.2 hi_le)
          have heq := hidx_eq L t ht
          rw [← apply_tElem L T (Classical.choose (exists_tElem_eq L ht)), heq] at this
          exact this
        exact Prod.Lex.left _ _ (by omega)
  have htoBase_T_order : ∀ L : LinExt α, ∀ i j : Fin T.card,
      (toBase L).Before (tElem L T i) (tElem L T j) ↔ i < j := by
    intro L i j
    rw [linExtOfKey_before_iff]
    have hti : idxOf L (tElem L T i) = some i := by
      dsimp only [idxOf]
      rw [dite_eq_left (tElem_mem L T i)]
      congr 1
      exact tElem_injective L T (hidx_eq L _ (tElem_mem L T i))
    have htj : idxOf L (tElem L T j) = some j := by
      dsimp only [idxOf]
      rw [dite_eq_left (tElem_mem L T j)]
      congr 1
      exact tElem_injective L T (hidx_eq L _ (tElem_mem L T j))
    have hale := hanch_le L
    dsimp only [key]
    rw [hti, htj, apply_tElem, apply_tElem]; dsimp only
    have hslot_lt : ∀ a b : Fin T.card, (tSlot L T a).val < (tSlot L T b).val ↔ a < b :=
      fun a b => (tSlot L T).lt_iff_lt
    have hslot_le : ∀ a b : Fin T.card, (tSlot L T a).val ≤ (tSlot L T b).val ↔ a ≤ b :=
      fun a b => (tSlot L T).le_iff_le
    constructor
    · intro hlt
      by_contra hnot
      have hji : j ≤ i := le_of_not_gt hnot
      have hge : key L (tElem L T j) ≤ key L (tElem L T i) := by
        dsimp only [key]; rw [hti, htj, apply_tElem, apply_tElem]; dsimp only
        rcases hji.lt_or_eq with hlt' | rfl
        · split_ifs with hj1 hi1 hi2 hj2 hi3 hi4 hj3 hi5
          · exact le_of_lt (Prod.Lex.right _ hlt')
          · exact le_of_lt (Prod.Lex.left _ _ (by omega))
          · have : (tSlot L T ⟨ℓ, hℓ⟩).val ≤ (tSlot L T i).val :=
              (hslot_le _ _).2 (Fin.le_def.2 (show ℓ ≤ i.val by omega))
            exact le_of_lt (Prod.Lex.left _ _ (by omega))
          · omega
          · exact le_of_lt (Prod.Lex.right _ hlt')
          · omega
          · omega
          · have : (tSlot L T j).val ≤ (tSlot L T ⟨T.card - 1 - r, by omega⟩).val :=
              (hslot_le _ _).2 (Fin.le_def.2 (show j.val ≤ T.card - 1 - r by omega))
            exact le_of_lt (Prod.Lex.left _ _ (by omega))
          · have : (tSlot L T j).val < (tSlot L T i).val := (hslot_lt _ _).2 hlt'
            exact le_of_lt (Prod.Lex.left _ _ (by omega))
        · exact le_rfl
      dsimp only [key] at hge; rw [hti, htj, apply_tElem, apply_tElem] at hge; dsimp only at hge
      exact not_lt_of_ge hge hlt
    · intro hij
      split_ifs with hi1 hj1 hj2 hi2 hj3 hj4 hi3 hj5
      · exact Prod.Lex.right _ hij
      · exact Prod.Lex.left _ _ (by omega)
      · have : (tSlot L T ⟨ℓ, hℓ⟩).val ≤ (tSlot L T j).val :=
          (hslot_le _ _).2 (Fin.le_def.2 (show ℓ ≤ j.val by omega))
        exact Prod.Lex.left _ _ (by omega)
      · omega
      · exact Prod.Lex.right _ hij
      · omega
      · omega
      · have : (tSlot L T i).val ≤ (tSlot L T ⟨T.card - 1 - r, by omega⟩).val :=
          (hslot_le _ _).2 (Fin.le_def.2 (show i.val ≤ T.card - 1 - r by omega))
        exact Prod.Lex.left _ _ (by omega)
      · have : (tSlot L T i).val < (tSlot L T j).val := (hslot_lt _ _).2 hij
        exact Prod.Lex.left _ _ (by omega)
  have htoBase_tElem : ∀ L : LinExt α, ∀ i : Fin T.card, tElem (toBase L) T i = tElem L T i := by
    intro L i
    have hemb : ∀ k : Fin T.card, (toBase L).1 (tElem L T k) = tSlot (toBase L) T k := by
      have hstrict : StrictMono (fun k : Fin T.card => (toBase L).1 (tElem L T k)) :=
        fun a b hab => (htoBase_T_order L a b).2 hab
      have hrange : Set.range (fun k : Fin T.card => (toBase L).1 (tElem L T k)) =
          (T.image (toBase L).1 : Set (Fin n)) := by
        ext p
        simp only [Set.mem_range, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨tElem L T k, tElem_mem L T k, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨k, rfl⟩ := exists_tElem_eq L ht
          exact ⟨k, rfl⟩
      have heq_emb : OrderEmbedding.ofStrictMono (fun k => (toBase L).1 (tElem L T k)) hstrict =
          tSlot (toBase L) T := by
        apply OrderEmbedding.eq_of_range_eq
        simpa [tSlot, Finset.range_orderEmbOfFin] using hrange
      intro k
      exact congrArg (fun e => e k) heq_emb
    exact (toBase L).1.injective (by rw [apply_tElem, hemb i])
  let perimIdx (k : Fin (ℓ + r)) : Fin T.card :=
    if hk : k.val < ℓ then ⟨k.val, by omega⟩ else ⟨T.card - r + (k.val - ℓ), by omega⟩
  let enc (L : LinExt α) :
      {L' : LinExt α // IsBaseline T L'} × (Fin (ℓ + r) → Fin n) :=
    (⟨toBase L, htoBase_base L⟩, fun k => L.1 (tElem L T (perimIdx k)))
  have henc_inj : Function.Injective enc := by
    intro L₁ L₂ heq
    have hB : toBase L₁ = toBase L₂ := congrArg (fun p => p.1.1) heq
    have hP : ∀ k : Fin (ℓ + r),
        L₁.1 (tElem L₁ T (perimIdx k)) = L₂.1 (tElem L₂ T (perimIdx k)) :=
      fun k => congrFun (congrArg Prod.snd heq) k
    have htE : ∀ i : Fin T.card, tElem L₁ T i = tElem L₂ T i := fun i => by
      rw [← htoBase_tElem L₁ i, ← htoBase_tElem L₂ i, hB]
    let Pset : Finset α := Finset.univ.image fun k : Fin (ℓ + r) => tElem L₁ T (perimIdx k)
    have hP_eq : ∀ x ∈ Pset, L₁.1 x = L₂.1 x := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hx
      rw [hP k, htE (perimIdx k)]
    have hnotP_key : ∀ (L : LinExt α) (x : α), (∀ k : Fin (ℓ + r), x ≠ tElem L T (perimIdx k)) →
        key L x = toLex (2 * (L.1 x).val + 1, 0) := by
      intro L x hx
      dsimp only [key]
      cases hix : idxOf L x with
      | none => rfl
      | some i =>
        have hx_eq : tElem L T i = x := by
          dsimp only [idxOf] at hix; split_ifs at hix with hxT
          have hi := Option.some.inj hix; rw [← hi]; exact hidx_eq L x hxT
        have hnot1 : ¬ i.val < ℓ := fun h1 =>
          hx ⟨i.val, by omega⟩ (by rw [← hx_eq]; congr 1; simp [perimIdx, h1])
        have hnot2 : ¬ T.card - r ≤ i.val := fun h2 =>
          hx ⟨ℓ + (i.val - (T.card - r)), by omega⟩ (by
            rw [← hx_eq]; congr 1
            have hn : ¬ (ℓ + (i.val - (T.card - r))) < ℓ := by omega
            simp only [perimIdx, hn, ↓reduceDIte]
            apply Fin.ext; dsimp only; omega)
        simp [hnot1, hnot2]
    have hnotP_ord : ∀ x ∉ Pset, ∀ y ∉ Pset, L₁.Before x y ↔ L₂.Before x y := by
      intro x hx y hy
      have hx1 : ∀ k, x ≠ tElem L₁ T (perimIdx k) := fun k h =>
        hx (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h.symm⟩)
      have hy1 : ∀ k, y ≠ tElem L₁ T (perimIdx k) := fun k h =>
        hy (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h.symm⟩)
      have hx2 : ∀ k, x ≠ tElem L₂ T (perimIdx k) := fun k => htE _ ▸ hx1 k
      have hy2 : ∀ k, y ≠ tElem L₂ T (perimIdx k) := fun k => htE _ ▸ hy1 k
      have h1 : (toBase L₁).Before x y ↔ L₁.Before x y := by
        rw [linExtOfKey_before_iff, hnotP_key L₁ x hx1, hnotP_key L₁ y hy1]
        simp only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, and_false, or_false, LinExt.Before,
          Fin.lt_def]
        omega
      have h2 : (toBase L₂).Before x y ↔ L₂.Before x y := by
        rw [linExtOfKey_before_iff, hnotP_key L₂ x hx2, hnotP_key L₂ y hy2]
        simp only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, and_false, or_false, LinExt.Before,
          Fin.lt_def]
        omega
      rw [← h1, ← h2, hB]
    -- Show `L₁.1 x = L₂.1 x` for all `x : α` by counting predecessors in `Pset` and `Psetᶜ`!
    apply Subtype.ext; apply Equiv.ext; intro x
    by_cases hxP : x ∈ Pset
    · exact hP_eq x hxP
    · have himg : Pset.image L₁.1 = Pset.image L₂.1 := by
        ext p; simp only [Finset.mem_image]
        exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, (hP_eq z hz).symm.trans h⟩,
               fun ⟨z, hz, h⟩ => ⟨z, hz, (hP_eq z hz).trans h⟩⟩
      let A := Finset.univ.filter fun p : Fin n => p ∉ Pset.image L₁.1
      have hA_card : ∀ (L : LinExt α), Pset.image L.1 = Pset.image L₁.1 →
          (A.filter fun p => p < L.1 x).card =
            (Finset.univ.filter fun y : α => y ∉ Pset ∧ L.Before y x).card := by
        intro L hPL
        have heq : A.filter (fun p => p < L.1 x) =
            (Finset.univ.filter fun y : α => y ∉ Pset ∧ L.Before y x).image L.1 := by
          ext p
          rw [Finset.mem_filter, Finset.mem_image]
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          unfold LinExt.Before
          constructor
          · rintro ⟨hp, hlt⟩
            refine ⟨L.1.symm p, ⟨?_, by simpa using hlt⟩, by simp⟩
            intro hmem
            apply hp; rw [← hPL]
            exact Finset.mem_image.2 ⟨L.1.symm p, hmem, by simp⟩
          · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
            refine ⟨?_, hlt⟩
            intro hmem; rw [← hPL] at hmem
            obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hmem
            exact hy (L.1.injective hzy ▸ hz)
        rw [heq, card_image_of_injective _ L.1.injective]
      have h1 := hA_card L₁ rfl
      have h2 := hA_card L₂ himg.symm
      have heq_sets : (Finset.univ.filter fun y : α => y ∉ Pset ∧ L₁.Before y x) =
          (Finset.univ.filter fun y : α => y ∉ Pset ∧ L₂.Before y x) := by
        ext y; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨hy, h⟩ => ⟨hy, (hnotP_ord y hy x hxP).1 h⟩,
               fun ⟨hy, h⟩ => ⟨hy, (hnotP_ord y hy x hxP).2 h⟩⟩
      have hcard_eq :
          (A.filter fun p => p < L₁.1 x).card = (A.filter fun p => p < L₂.1 x).card := by
        rw [h1, h2, heq_sets]
      have hxA : L₁.1 x ∈ A := by
        simp only [A, mem_filter, mem_univ, true_and]
        intro hmem; obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 hmem
        exact hxP (L₁.1.injective hzx ▸ hz)
      have hxA2 : L₂.1 x ∈ A := by
        simp only [A, mem_filter, mem_univ, true_and]
        intro hmem; rw [himg] at hmem; obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 hmem
        exact hxP (L₂.1.injective hzx ▸ hz)
      rcases lt_trichotomy (L₁.1 x) (L₂.1 x) with hlt | heq | hgt
      · have hss : A.filter (fun p => p < L₁.1 x) ⊂ A.filter (fun p => p < L₂.1 x) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨L₁.1 x, mem_filter.2 ⟨hxA, hlt⟩, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
          · intro p hp; exact mem_filter.2 ⟨(mem_filter.1 hp).1, lt_trans (mem_filter.1 hp).2 hlt⟩
        exact False.elim ((Finset.card_lt_card hss).ne hcard_eq)
      · exact heq
      · have hss : A.filter (fun p => p < L₂.1 x) ⊂ A.filter (fun p => p < L₁.1 x) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨L₂.1 x, mem_filter.2 ⟨hxA2, hgt⟩, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
          · intro p hp; exact mem_filter.2 ⟨(mem_filter.1 hp).1, lt_trans (mem_filter.1 hp).2 hgt⟩
        exact False.elim ((Finset.card_lt_card hss).ne hcard_eq.symm)
  have hle : Nat.card (LinExt α) ≤ Nat.card {L' : LinExt α // IsBaseline T L'} * n ^ (ℓ + r) := by
    have h1 := Nat.card_le_card_of_injective enc henc_inj
    rw [Nat.card_prod] at h1
    have h2 : Nat.card (Fin (ℓ + r) → Fin n) = n ^ (ℓ + r) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rwa [h2] at h1
  simpa [n, Nat.cast_pow] using one_div_le_prob hle

/-- **Universal Baseline Mass Lower Bound (Binomial Form)**:
for ANY designated antichain `T` in a finite `n`-element poset (no cap needed!),
`P[IsBaseline T] ≥ 1 / (C(n, |T|) * C(n - |T|, ⌊(n - |T|)/2⌋))`. -/
theorem baseline_prob_ge_choose {T : Finset α} (hT : IsDesignatedAntichain T) :
    1 / (((Fintype.card α).choose T.card *
      (Fintype.card α - T.card).choose ((Fintype.card α - T.card) / 2) : ℕ) : ℝ) ≤
      prob (IsBaseline T) := by
  classical
  let n := Fintype.card α
  let D := lowerDist T
  let U := upperDist T
  let N := neutral T
  -- Map each `L : LinExt α` to a baseline extension by placing `D` before `T`, `T` in the gap
  -- between `D` and `U`, and `U` after `T`, while stably keeping `D`, `U`, `N`, `T` internal
  -- orders and keeping `N` positions fixed relative to `D ∪ U` (Wait: even simpler! In `L`,
  -- erase `T` to get `n - |T|` elements; keep `N` at their exact positions among `Tᶜ`, stably
  -- put all `D` into the first `|D|` slots of `D ∪ U` and all `U` into the last `|U|` slots
  -- of `D ∪ U`, then insert `T` in its `L`-order immediately after the last `D`!).
  -- Let's encode the target baseline order via an explicit `(ℕ × ℕ)` key on `α`!
  -- For any `L`, let `duSlots : Fin (D.card + U.card) ↪o Fin n` be the sorted `L`-positions of
  -- `D ∪ U`. Let `dIdx : D ≃ Fin D.card` and `uIdx : U ≃ Fin U.card` order `D` and `U` by `L`.
  -- Assign each `x ∈ D` to `duSlots ⟨dIdx x, _⟩`, each `x ∈ U` to `duSlots ⟨D.card + uIdx x, _⟩`,
  -- each `x ∈ N` to `L.1 x`!
  -- Wait: if `d ∈ D` moves earlier (its new slot `duSlots (dIdx d) ≤ L.1 d`!) and `u ∈ U` moves
  -- later (`L.1 u ≤ duSlots (D.card + uIdx u)`!), then `d < n` stays `<`, `n < u` stays `<`,
  -- `d < u` stays `<` (all `D` precede all `U`), `d₁ < d₂` stays `<`, `u₁ < u₂` stays `<`,
  -- `n₁ < n₂` stays `<`.
  -- Insert `T` immediately after `max_{d ∈ D} newSlot d` (or before everything if `D = ∅`):
  -- every `u ∈ U` has `newSlot u > newSlot d`, so `T` lands strictly after `D` and before `U`.
  -- Given `(toBase L, T-slot-set of card |T|, D-in-DU-set of card |D|)`, we recover `L` uniquely.
  have hdisj_DU : Disjoint D U := disjoint_lowerDist_upperDist hT
  have hDU_card : (D ∪ U).card = D.card + U.card := Finset.card_union_of_disjoint hdisj_DU
  let duSlot (L : LinExt α) : Fin (D.card + U.card) ↪o Fin n :=
    ((D ∪ U).image L.1).orderEmbOfFin (by
      rw [card_image_of_injective _ L.1.injective, hDU_card])
  let dSlot (L : LinExt α) : Fin D.card ↪o Fin n :=
    (D.image L.1).orderEmbOfFin (by rw [card_image_of_injective _ L.1.injective])
  let uSlot (L : LinExt α) : Fin U.card ↪o Fin n :=
    (U.image L.1).orderEmbOfFin (by rw [card_image_of_injective _ L.1.injective])
  have hD_idx : ∀ (L : LinExt α) {x : α}, x ∈ D → ∃ i : Fin D.card, dSlot L i = L.1 x := by
    intro L x hx
    have hmem : L.1 x ∈ Set.range (dSlot L) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem L.1 hx
    exact hmem
  have hU_idx : ∀ (L : LinExt α) {x : α}, x ∈ U → ∃ i : Fin U.card, uSlot L i = L.1 x := by
    intro L x hx
    have hmem : L.1 x ∈ Set.range (uSlot L) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem L.1 hx
    exact hmem
  -- Crucial monotonicity: `duSlot L ⟨i, _⟩ ≤ dSlot L i` and `uSlot L j ≤ duSlot L ⟨D.card + j, _⟩`!
  have hdu_le_d : ∀ (L : LinExt α) (i : Fin D.card),
      duSlot L ⟨i.val, by omega⟩ ≤ dSlot L i := by
    intro L i
    by_contra hgt
    push Not at hgt
    -- Every `k ≤ i` has `dSlot L k ≤ dSlot L i < duSlot L ⟨i, _⟩`, giving `i + 1` elements of
    -- `(D ∪ U).image L.1` strictly below `duSlot L ⟨i, _⟩`, impossible since only `i` elements of
    -- `range (duSlot L)` are strictly below `duSlot L ⟨i, _⟩`!
    let S := (Finset.univ.filter fun k : Fin D.card => k ≤ i).image (dSlot L)
    let R := (Finset.univ.filter fun m : Fin (D.card + U.card) => m.val < i.val).image (duSlot L)
    have hSR : S ⊆ R := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
      have hki : k ≤ i := (Finset.mem_filter.1 hk).2
      have hlt : dSlot L k < duSlot L ⟨i.val, by omega⟩ :=
        lt_of_le_of_lt ((dSlot L).monotone hki) hgt
      have hmemD : dSlot L k ∈ D.image L.1 := Finset.orderEmbOfFin_mem _ _ k
      have hmemDU : dSlot L k ∈ (D ∪ U).image L.1 :=
        Finset.image_subset_image Finset.subset_union_left hmemD
      have hmemR : dSlot L k ∈ Set.range (duSlot L) := by
        rw [Finset.range_orderEmbOfFin]; exact hmemDU
      obtain ⟨m, hm⟩ := hmemR
      rw [← hm] at hlt ⊢
      have hmlt : m.val < i.val := (duSlot L).lt_iff_lt.1 hlt
      exact Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
    have hScard : S.card = i.val + 1 := by
      rw [card_image_of_injective _ (dSlot L).injective]
      have heq : Finset.univ.filter (fun k : Fin D.card => k ≤ i) =
          (Finset.range (i.val + 1)).attach.image fun a =>
            ⟨a.1, by have ha := Finset.mem_range.1 a.2; have := i.isLt; omega⟩ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.le_def]
        exact ⟨fun hk => ⟨k.1, by omega, Fin.ext rfl⟩,
               fun ⟨a, ha, hka⟩ => by have : a = k.1 := congrArg Fin.val hka; omega⟩
      rw [heq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hRcard : R.card = i.val := by
      rw [card_image_of_injective _ (duSlot L).injective]
      have heq : Finset.univ.filter (fun m : Fin (D.card + U.card) => m.val < i.val) =
          (Finset.range i.val).attach.image fun a =>
            ⟨a.1, lt_trans (Finset.mem_range.1 a.2) (by omega)⟩ := by
        ext m; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
          mem_range, true_and]
        exact ⟨fun hm => ⟨m.1, hm, Fin.ext rfl⟩,
               fun ⟨a, ha, hma⟩ => by have : a = m.1 := congrArg Fin.val hma; omega⟩
      rw [heq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hle := card_le_card hSR
    omega
  have hu_le_du : ∀ (L : LinExt α) (j : Fin U.card),
      uSlot L j ≤ duSlot L ⟨D.card + j.val, by omega⟩ := by
    intro L j
    by_contra hgt
    push Not at hgt
    let S := (Finset.univ.filter fun k : Fin U.card => j ≤ k).image (uSlot L)
    let R := (Finset.univ.filter fun m : Fin (D.card + U.card) => D.card + j.val < m.val).image
      (duSlot L)
    have hSR : S ⊆ R := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
      have hjk : j ≤ k := (Finset.mem_filter.1 hk).2
      have hlt : duSlot L ⟨D.card + j.val, by omega⟩ < uSlot L k :=
        lt_of_lt_of_le hgt ((uSlot L).monotone hjk)
      have hmemU : uSlot L k ∈ U.image L.1 := Finset.orderEmbOfFin_mem _ _ k
      have hmemDU : uSlot L k ∈ (D ∪ U).image L.1 :=
        Finset.image_subset_image Finset.subset_union_right hmemU
      have hmemR : uSlot L k ∈ Set.range (duSlot L) := by
        rw [Finset.range_orderEmbOfFin]; exact hmemDU
      obtain ⟨m, hm⟩ := hmemR
      rw [← hm] at hlt ⊢
      have hmlt : D.card + j.val < m.val := (duSlot L).lt_iff_lt.1 hlt
      exact Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
    have hScard : S.card = U.card - j.val := by
      rw [card_image_of_injective _ (uSlot L).injective]
      have heq : Finset.univ.filter (fun k : Fin U.card => j ≤ k) =
          (Finset.range (U.card - j.val)).attach.image fun a =>
            ⟨j.val + a.1, by have ha := Finset.mem_range.1 a.2; omega⟩ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.le_def]
        exact ⟨fun hk => ⟨k.1 - j.1, by have := k.isLt; omega, Fin.ext (by dsimp only; omega)⟩,
               fun ⟨a, ha, hka⟩ => by have : j.1 + a = k.1 := congrArg Fin.val hka; omega⟩
      rw [heq, card_image_of_injective]
      · simp
      · intro a b hab
        have : j.1 + a.1 = j.1 + b.1 := congrArg Fin.val hab
        exact Subtype.ext (by omega)
    have hRcard : R.card = U.card - j.val - 1 := by
      rw [card_image_of_injective _ (duSlot L).injective]
      have heq : Finset.univ.filter (fun m : Fin (D.card + U.card) => D.card + j.val < m.val) =
          (Finset.range (U.card - j.val - 1)).attach.image fun a =>
            ⟨D.card + j.val + 1 + a.1, by have ha := Finset.mem_range.1 a.2; omega⟩ := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hm => ⟨m.1 - (D.card + j.1 + 1), by have := m.isLt; omega,
                Fin.ext (by dsimp only; omega)⟩,
               fun ⟨a, ha, hma⟩ => by
                 have : D.card + j.1 + 1 + a = m.1 := congrArg Fin.val hma; omega⟩
      rw [heq, card_image_of_injective]
      · simp
      · intro a b hab
        have : D.card + j.1 + 1 + a.1 = D.card + j.1 + 1 + b.1 := congrArg Fin.val hab
        exact Subtype.ext (by omega)
    have hle := card_le_card hSR
    omega
  -- New outer slot (in `Fin n`) for every `x ∉ T`:
  let newOuter (L : LinExt α) (x : α) : Fin n :=
    if hxD : x ∈ D then duSlot L ⟨(Classical.choose (hD_idx L hxD)).val, by omega⟩
    else if hxU : x ∈ U then duSlot L ⟨D.card + (Classical.choose (hU_idx L hxU)).val, by omega⟩
    else L.1 x
  -- Threshold `tAnchor L : ℕ` where `T` is inserted (immediately after all `D` slots, or at `0`):
  let tAnchor (L : LinExt α) : ℕ :=
    if hD : 0 < D.card then 2 * (duSlot L ⟨D.card - 1, by omega⟩).val + 2 else 0
  let key (L : LinExt α) (x : α) : ℕ ×ₗ ℕ :=
    if x ∈ T then toLex (tAnchor L, (L.1 x).val)
    else toLex (2 * (newOuter L x).val + 1, 0)
  have houter_inj : ∀ L : LinExt α, ∀ x ∉ T, ∀ y ∉ T, newOuter L x = newOuter L y → x = y := by
    intro L x hxT y hyT hxy
    dsimp only [newOuter] at hxy
    have hmemN_not_DU : ∀ z ∈ N, L.1 z ∉ Set.range (duSlot L) := by
      intro z hz hmem
      rw [Finset.range_orderEmbOfFin] at hmem
      obtain ⟨w, hw, hzw⟩ := Finset.mem_image.1 hmem
      have hzw' : w = z := L.1.injective hzw
      subst hzw'
      rcases Finset.mem_union.1 hw with hD | hU
      · obtain ⟨_, t, ht, hwt⟩ := mem_lowerDist.1 hD
        exact (mem_neutral.1 hz).2 t ht |>.1 hwt.le
      · obtain ⟨_, t, ht, htw⟩ := mem_upperDist.1 hU
        exact (mem_neutral.1 hz).2 t ht |>.2 htw.le
    split_ifs at hxy with hxD hyD hyU hxU hyD2 hyU2
    · have h1 := congrArg Fin.val ((duSlot L).injective hxy)
      dsimp only at h1
      have h2 : Classical.choose (hD_idx L hxD) = Classical.choose (hD_idx L hyD) := Fin.ext h1
      have h3 := Classical.choose_spec (hD_idx L hxD)
      have h4 := Classical.choose_spec (hD_idx L hyD)
      exact L.1.injective (h3.symm.trans (by rw [h2]; exact h4))
    · have h1 := congrArg Fin.val ((duSlot L).injective hxy)
      dsimp only at h1
      have := (Classical.choose (hD_idx L hxD)).isLt; omega
    · have hyN : y ∈ N := (mem_outsider_cases hyT).resolve_left hyD |>.resolve_left hyU
      exact False.elim (hmemN_not_DU y hyN ⟨_, hxy⟩)
    · have h1 := congrArg Fin.val ((duSlot L).injective hxy)
      dsimp only at h1
      have := (Classical.choose (hD_idx L hyD2)).isLt; omega
    · have h1 := congrArg Fin.val ((duSlot L).injective hxy)
      dsimp only at h1
      have h2 : Classical.choose (hU_idx L hxU) = Classical.choose (hU_idx L hyU2) :=
        Fin.ext (by omega)
      have h3 := Classical.choose_spec (hU_idx L hxU)
      have h4 := Classical.choose_spec (hU_idx L hyU2)
      exact L.1.injective (h3.symm.trans (by rw [h2]; exact h4))
    · have hyN : y ∈ N := (mem_outsider_cases hyT).resolve_left hyD2 |>.resolve_left hyU2
      exact False.elim (hmemN_not_DU y hyN ⟨_, hxy⟩)
    · have hxN : x ∈ N := (mem_outsider_cases hxT).resolve_left hxD |>.resolve_left hxU
      exact False.elim (hmemN_not_DU x hxN ⟨_, hxy.symm⟩)
    · have hxN : x ∈ N := (mem_outsider_cases hxT).resolve_left hxD |>.resolve_left hxU
      exact False.elim (hmemN_not_DU x hxN ⟨_, hxy.symm⟩)
    · exact L.1.injective hxy
  have hkey_inj : ∀ L : LinExt α, Function.Injective (key L) := by
    intro L x y hxy
    dsimp only [key] at hxy
    have heven : tAnchor L % 2 = 0 := by dsimp only [tAnchor]; split_ifs <;> omega
    split_ifs at hxy with hxT hyT hyT2
    · exact L.1.injective (Fin.ext (congrArg (fun p => (ofLex p).2) hxy))
    · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
    · have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega
    · have h1 : newOuter L x = newOuter L y := Fin.ext (by
        have := congrArg (fun p => (ofLex p).1) hxy; simp only [ofLex_toLex] at this; omega)
      exact houter_inj L x hxT y hyT2 h1
  have hD_lt_anchor : ∀ (L : LinExt α) {d : α} (hd : d ∈ D),
      2 * (newOuter L d).val + 1 < tAnchor L := by
    intro L d hd
    have hDpos : 0 < D.card := Finset.card_pos.2 ⟨d, hd⟩
    dsimp only [newOuter, tAnchor]
    simp only [hd, hDpos, ↓reduceDIte]
    have hle : (duSlot L ⟨(Classical.choose (hD_idx L hd)).val, by omega⟩).val ≤
        (duSlot L ⟨D.card - 1, by omega⟩).val :=
      (duSlot L).monotone (show (Classical.choose (hD_idx L hd)).val ≤ D.card - 1 by
        have := (Classical.choose (hD_idx L hd)).isLt; omega)
    omega
  have hanchor_lt_U : ∀ (L : LinExt α) {u : α} (hu : u ∈ U),
      tAnchor L < 2 * (newOuter L u).val + 1 := by
    intro L u hu
    dsimp only [newOuter, tAnchor]
    have hunotD : u ∉ D := fun hd => Finset.disjoint_left.1 hdisj_DU hd hu
    simp only [hunotD, hu, ↓reduceDIte]
    split_ifs with hDpos
    · have hlt : (duSlot L ⟨D.card - 1, by omega⟩).val <
          (duSlot L ⟨D.card + (Classical.choose (hU_idx L hu)).val, by omega⟩).val :=
        (duSlot L).lt_iff_lt.2 (show D.card - 1 < D.card + (Classical.choose (hU_idx L hu)).val by
          omega)
      omega
    · omega
  have hkey_mono : ∀ L : LinExt α, ∀ x y : α, x < y → key L x < key L y := by
    intro L x y hxy
    dsimp only [key]
    by_cases hxT : x ∈ T
    · have hyU : y ∈ U := mem_upperDist.2 ⟨fun hyT => hT.not_le hxT hyT hxy.ne hxy.le, x, hxT, hxy⟩
      have hynot : y ∉ T := (mem_upperDist.1 hyU).1
      simp only [hxT, hynot, ↓reduceIte]
      exact Prod.Lex.left _ _ (hanchor_lt_U L hyU)
    · by_cases hyT : y ∈ T
      · have hxD : x ∈ D := mem_lowerDist.2 ⟨hxT, y, hyT, hxy⟩
        simp only [hxT, hyT, ↓reduceIte]
        exact Prod.Lex.left _ _ (hD_lt_anchor L hxD)
      · simp only [hxT, hyT, ↓reduceIte]
        apply Prod.Lex.left
        have hlt : newOuter L x < newOuter L y := by
          rcases mem_outsider_cases hxT with hxD | hxU | hxN
          · change x ∈ D at hxD
            rcases mem_outsider_cases hyT with hyD | hyU | hyN
            · change y ∈ D at hyD
              dsimp only [newOuter]; simp only [hxD, hyD, ↓reduceDIte]
              apply (duSlot L).lt_iff_lt.2
              show (Classical.choose (hD_idx L hxD)).val < (Classical.choose (hD_idx L hyD)).val
              have h1 := Classical.choose_spec (hD_idx L hxD)
              have h2 := Classical.choose_spec (hD_idx L hyD)
              exact (dSlot L).lt_iff_lt.1 (by rw [h1, h2]; exact L.2 hxy)
            · change y ∈ U at hyU
              have hynotD : y ∉ D := fun h => Finset.disjoint_left.1 hdisj_DU h hyU
              dsimp only [newOuter]; simp only [hxD, hynotD, hyU, ↓reduceDIte]
              apply (duSlot L).lt_iff_lt.2
              have := (Classical.choose (hD_idx L hxD)).isLt
              show (Classical.choose (hD_idx L hxD)).val <
                D.card + (Classical.choose (hU_idx L hyU)).val
              omega
            · have hynotD : y ∉ D := fun h => not_le_of_mem_neutral_lowerDist hyN h le_rfl
              have hynotU : y ∉ U := fun h => not_le_of_mem_upperDist_neutral h hyN le_rfl
              dsimp only [newOuter]; simp only [hxD, hynotD, hynotU, ↓reduceDIte]
              have hle := hdu_le_d L (Classical.choose (hD_idx L hxD))
              rw [Classical.choose_spec (hD_idx L hxD)] at hle
              exact lt_of_le_of_lt hle (L.2 hxy)
          · change x ∈ U at hxU
            rcases mem_outsider_cases hyT with hyD | hyU | hyN
            · exact False.elim (not_le_of_mem_upperDist_lowerDist hT hxU hyD hxy.le)
            · change y ∈ U at hyU
              have hxnotD : x ∉ D := fun h => Finset.disjoint_left.1 hdisj_DU h hxU
              have hynotD : y ∉ D := fun h => Finset.disjoint_left.1 hdisj_DU h hyU
              dsimp only [newOuter]; simp only [hxnotD, hxU, hynotD, hyU, ↓reduceDIte]
              apply (duSlot L).lt_iff_lt.2
              have h1 := Classical.choose_spec (hU_idx L hxU)
              have h2 := Classical.choose_spec (hU_idx L hyU)
              have hlt' : Classical.choose (hU_idx L hxU) < Classical.choose (hU_idx L hyU) :=
                (uSlot L).lt_iff_lt.1 (by rw [h1, h2]; exact L.2 hxy)
              show D.card + (Classical.choose (hU_idx L hxU)).val <
                D.card + (Classical.choose (hU_idx L hyU)).val
              omega
            · exact False.elim (not_le_of_mem_upperDist_neutral hxU hyN hxy.le)
          · rcases mem_outsider_cases hyT with hyD | hyU | hyN
            · exact False.elim (not_le_of_mem_neutral_lowerDist hxN hyD hxy.le)
            · change y ∈ U at hyU
              have hxnotD : x ∉ D := fun h => not_le_of_mem_neutral_lowerDist hxN h le_rfl
              have hxnotU : x ∉ U := fun h => not_le_of_mem_upperDist_neutral h hxN le_rfl
              have hynotD : y ∉ D := fun h => Finset.disjoint_left.1 hdisj_DU h hyU
              dsimp only [newOuter]
              simp only [hxnotD, hxnotU, hynotD, hyU, ↓reduceDIte]
              have hle := hu_le_du L (Classical.choose (hU_idx L hyU))
              rw [Classical.choose_spec (hU_idx L hyU)] at hle
              exact lt_of_lt_of_le (L.2 hxy) hle
            · have hxnotD : x ∉ D := fun h => not_le_of_mem_neutral_lowerDist hxN h le_rfl
              have hxnotU : x ∉ U := fun h => not_le_of_mem_upperDist_neutral h hxN le_rfl
              have hynotD : y ∉ D := fun h => not_le_of_mem_neutral_lowerDist hyN h le_rfl
              have hynotU : y ∉ U := fun h => not_le_of_mem_upperDist_neutral h hyN le_rfl
              dsimp only [newOuter]
              simp only [hxnotD, hxnotU, hynotD, hynotU, ↓reduceDIte]
              exact L.2 hxy
        omega
  let toBase (L : LinExt α) : LinExt α := linExtOfKey (key L) (hkey_inj L) (hkey_mono L)
  have htoBase_base : ∀ L : LinExt α, IsBaseline T (toBase L) := by
    intro L
    refine ⟨fun d hd t ht => ?_, fun u hu t ht => ?_⟩
    · rw [linExtOfKey_before_iff]; dsimp only [key]
      simp only [(mem_lowerDist.1 hd).1, ht, ↓reduceIte]
      exact Prod.Lex.left _ _ (hD_lt_anchor L hd)
    · rw [linExtOfKey_before_iff]; dsimp only [key]
      simp only [ht, (mem_upperDist.1 hu).1, ↓reduceIte]
      exact Prod.Lex.left _ _ (hanchor_lt_U L hu)
  -- Encode each `L` by `(toBase L, T-positions : powersetCard T.card univ, D-in-DU-positions)`.
  let tPosSet (L : LinExt α) : {s : Finset (Fin n) // s.card = T.card} :=
    ⟨T.image L.1, card_image_of_injective _ L.1.injective⟩
  let dInDU (L : LinExt α) : {s : Finset (Fin (D.card + U.card)) // s.card = D.card} :=
    ⟨Finset.univ.filter fun k => L.1.symm (duSlot L k) ∈ D, by
      have heq : (Finset.univ.filter fun k : Fin (D.card + U.card) =>
          L.1.symm (duSlot L k) ∈ D).image (fun k => L.1.symm (duSlot L k)) = D := by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx
          have hmem : L.1 x ∈ Set.range (duSlot L) := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_image_of_mem L.1 (Finset.mem_union_left U hx)
          obtain ⟨k, hk⟩ := hmem
          exact ⟨k, by simpa [hk] using hx, by simp [hk]⟩
      conv_rhs => rw [← heq]
      rw [card_image_of_injective]
      intro a b hab
      exact (duSlot L).injective (L.1.symm.injective hab)⟩
  let enc (L : LinExt α) :
      {L' : LinExt α // IsBaseline T L'} ×
      {s : Finset (Fin n) // s.card = T.card} ×
      {s : Finset (Fin (D.card + U.card)) // s.card = D.card} :=
    (⟨toBase L, htoBase_base L⟩, tPosSet L, dInDU L)
  have henc_inj : Function.Injective enc := by
    intro L₁ L₂ heq
    have hB : toBase L₁ = toBase L₂ := congrArg (fun p => p.1.1) heq
    have hTpos : T.image L₁.1 = T.image L₂.1 := congrArg (fun p => p.2.1.1) heq
    have hDset : ∀ k : Fin (D.card + U.card),
        L₁.1.symm (duSlot L₁ k) ∈ D ↔ L₂.1.symm (duSlot L₂ k) ∈ D := fun k => by
      have h := congrArg (fun p => k ∈ p.2.2.1) heq
      simpa only [enc, dInDU, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] using h
    -- Helper: two subsets of `α` with the same `L`-image and the same relative order under `L₁`,
    -- `L₂` must have identical `L₁` and `L₂` positions!
    have hsame_on : ∀ (S : Finset α), S.image L₁.1 = S.image L₂.1 →
        (∀ x ∈ S, ∀ y ∈ S, L₁.Before x y ↔ L₂.Before x y) →
        ∀ x ∈ S, L₁.1 x = L₂.1 x := by
      intro S hSimg hSord x hx
      let A := S.image L₁.1
      have hcnt : ∀ (L : LinExt α), S.image L.1 = A →
          (A.filter fun p => p < L.1 x).card = (S.filter fun y => L.Before y x).card := by
        intro L hLA
        have he : A.filter (fun p => p < L.1 x) = (S.filter fun y => L.Before y x).image L.1 := by
          ext p; simp only [Finset.mem_filter, Finset.mem_image]
          unfold LinExt.Before
          constructor
          · rintro ⟨hp, hlt⟩
            rw [← hLA] at hp; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
            exact ⟨y, ⟨hy, hlt⟩, rfl⟩
          · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
            exact ⟨by rw [← hLA]; exact Finset.mem_image_of_mem _ hy, hlt⟩
        rw [he, card_image_of_injective _ L.1.injective]
      have h1 := hcnt L₁ rfl
      have h2 := hcnt L₂ hSimg.symm
      have hfilt : S.filter (fun y => L₁.Before y x) = S.filter (fun y => L₂.Before y x) := by
        ext y; simp only [mem_filter]
        exact ⟨fun ⟨hy, h⟩ => ⟨hy, (hSord y hy x hx).1 h⟩,
               fun ⟨hy, h⟩ => ⟨hy, (hSord y hy x hx).2 h⟩⟩
      have hc : (A.filter fun p => p < L₁.1 x).card = (A.filter fun p => p < L₂.1 x).card := by
        rw [h1, h2, hfilt]
      have hx1 : L₁.1 x ∈ A := Finset.mem_image_of_mem _ hx
      have hx2 : L₂.1 x ∈ A := by dsimp only [A]; rw [hSimg]; exact Finset.mem_image_of_mem _ hx
      rcases lt_trichotomy (L₁.1 x) (L₂.1 x) with hlt | heq | hgt
      · have hss : A.filter (fun p => p < L₁.1 x) ⊂ A.filter (fun p => p < L₂.1 x) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨L₁.1 x, mem_filter.2 ⟨hx1, hlt⟩, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
          · intro p hp; exact mem_filter.2 ⟨(mem_filter.1 hp).1, lt_trans (mem_filter.1 hp).2 hlt⟩
        exact False.elim ((Finset.card_lt_card hss).ne hc)
      · exact heq
      · have hss : A.filter (fun p => p < L₂.1 x) ⊂ A.filter (fun p => p < L₁.1 x) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨L₂.1 x, mem_filter.2 ⟨hx2, hgt⟩, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
          · intro p hp; exact mem_filter.2 ⟨(mem_filter.1 hp).1, lt_trans (mem_filter.1 hp).2 hgt⟩
        exact False.elim ((Finset.card_lt_card hss).ne hc.symm)
    -- Step 1: `L₁` and `L₂` agree on `T` (same `T`-order from `toBase`, same `T.image`!).
    have hT_ord : ∀ x ∈ T, ∀ y ∈ T, L₁.Before x y ↔ L₂.Before x y := by
      intro x hx y hy
      have h1 : (toBase L₁).Before x y ↔ L₁.Before x y := by
        rw [linExtOfKey_before_iff]; dsimp only [key]
        simp only [hx, hy, ↓reduceIte, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or,
          true_and, LinExt.Before, Fin.lt_def]
      have h2 : (toBase L₂).Before x y ↔ L₂.Before x y := by
        rw [linExtOfKey_before_iff]; dsimp only [key]
        simp only [hx, hy, ↓reduceIte, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or,
          true_and, LinExt.Before, Fin.lt_def]
      rw [← h1, ← h2, hB]
    have hT_eq : ∀ x ∈ T, L₁.1 x = L₂.1 x := hsame_on T hTpos hT_ord
    have hNO_ord : ∀ x ∉ T, ∀ y ∉ T,
        newOuter L₁ x < newOuter L₁ y ↔ newOuter L₂ x < newOuter L₂ y := by
      intro x hx y hy
      have h1 : (toBase L₁).Before x y ↔ newOuter L₁ x < newOuter L₁ y := by
        rw [linExtOfKey_before_iff]; dsimp only [key]
        simp only [hx, hy, ↓reduceIte, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, and_false,
          or_false, Fin.lt_def]
        omega
      have h2 : (toBase L₂).Before x y ↔ newOuter L₂ x < newOuter L₂ y := by
        rw [linExtOfKey_before_iff]; dsimp only [key]
        simp only [hx, hy, ↓reduceIte, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, and_false,
          or_false, Fin.lt_def]
        omega
      rw [← h1, ← h2, hB]
    have hNO_img : ∀ L : LinExt α, Tᶜ.image (newOuter L) = Finset.univ \ T.image L.1 := by
      intro L
      have hsub : Tᶜ.image (newOuter L) ⊆ Finset.univ \ T.image L.1 := by
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
        have hxnot : x ∉ T := Finset.mem_compl.1 hx
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
        intro hmemT
        obtain ⟨t, ht, htEq⟩ := Finset.mem_image.1 hmemT
        dsimp only [newOuter] at htEq
        split_ifs at htEq with hxD hxU
        · have hmemDU : L.1 t ∈ (D ∪ U).image L.1 := by
            rw [htEq]; exact Finset.orderEmbOfFin_mem _ _ _
          obtain ⟨w, hw, hwt⟩ := Finset.mem_image.1 hmemDU
          have : w = t := L.1.injective hwt; subst this
          rcases Finset.mem_union.1 hw with h1 | h2
          · exact (mem_lowerDist.1 h1).1 ht
          · exact (mem_upperDist.1 h2).1 ht
        · have hmemDU : L.1 t ∈ (D ∪ U).image L.1 := by
            rw [htEq]; exact Finset.orderEmbOfFin_mem _ _ _
          obtain ⟨w, hw, hwt⟩ := Finset.mem_image.1 hmemDU
          have : w = t := L.1.injective hwt; subst this
          rcases Finset.mem_union.1 hw with h1 | h2
          · exact (mem_lowerDist.1 h1).1 ht
          · exact (mem_upperDist.1 h2).1 ht
        · exact hxnot (L.1.injective htEq ▸ ht)
      apply Finset.eq_of_subset_of_card_le hsub
      have hcard1 : (Tᶜ.image (newOuter L)).card = Tᶜ.card := by
        rw [Finset.card_image_of_injOn]
        intro x hx y hy hxy
        exact houter_inj L x (Finset.mem_compl.1 hx) y (Finset.mem_compl.1 hy) hxy
      rw [hcard1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_compl,
        card_image_of_injective _ L.1.injective, Finset.card_univ, Fintype.card_fin]
    have hNO_eq : ∀ x ∉ T, newOuter L₁ x = newOuter L₂ x := by
      intro x hx
      let A := Finset.univ \ T.image L₁.1
      have hcnt : ∀ L : LinExt α, Tᶜ.image (newOuter L) = A →
          (A.filter fun p => p < newOuter L x).card =
            (Tᶜ.filter fun y => newOuter L y < newOuter L x).card := by
        intro L hLA
        have he : A.filter (fun p => p < newOuter L x) =
            (Tᶜ.filter fun y => newOuter L y < newOuter L x).image (newOuter L) := by
          ext p; simp only [mem_filter, mem_image]
          constructor
          · rintro ⟨hp, hlt⟩
            rw [← hLA] at hp; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hp
            exact ⟨y, ⟨hy, hlt⟩, rfl⟩
          · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
            exact ⟨by rw [← hLA]; exact Finset.mem_image_of_mem _ hy, hlt⟩
        rw [he, Finset.card_image_of_injOn]
        intro a ha b hb hab
        exact houter_inj L a (Finset.mem_compl.1 (Finset.mem_filter.1 ha).1)
          b (Finset.mem_compl.1 (Finset.mem_filter.1 hb).1) hab
      have hA1 : Tᶜ.image (newOuter L₁) = A := hNO_img L₁
      have hA2 : Tᶜ.image (newOuter L₂) = A := by rw [hNO_img L₂, ← hTpos]
      have hfilt : (Tᶜ.filter fun y => newOuter L₁ y < newOuter L₁ x) =
          (Tᶜ.filter fun y => newOuter L₂ y < newOuter L₂ x) := by
        ext y; simp only [mem_filter, mem_compl]
        exact ⟨fun ⟨hy, h⟩ => ⟨hy, (hNO_ord y hy x hx).1 h⟩,
               fun ⟨hy, h⟩ => ⟨hy, (hNO_ord y hy x hx).2 h⟩⟩
      have hc : (A.filter fun p => p < newOuter L₁ x).card =
          (A.filter fun p => p < newOuter L₂ x).card := by
        rw [hcnt L₁ hA1, hcnt L₂ hA2, hfilt]
      have hx1 : newOuter L₁ x ∈ A := by
        rw [← hA1]; exact Finset.mem_image_of_mem _ (Finset.mem_compl.2 hx)
      have hx2 : newOuter L₂ x ∈ A := by
        rw [← hA2]; exact Finset.mem_image_of_mem _ (Finset.mem_compl.2 hx)
      rcases lt_trichotomy (newOuter L₁ x) (newOuter L₂ x) with hlt | heq | hgt
      · have hss :
            A.filter (fun p => p < newOuter L₁ x) ⊂ A.filter (fun p => p < newOuter L₂ x) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨newOuter L₁ x, mem_filter.2 ⟨hx1, hlt⟩, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
          · intro p hp; exact mem_filter.2 ⟨(mem_filter.1 hp).1, lt_trans (mem_filter.1 hp).2 hlt⟩
        exact False.elim ((Finset.card_lt_card hss).ne hc)
      · exact heq
      · have hss :
            A.filter (fun p => p < newOuter L₂ x) ⊂ A.filter (fun p => p < newOuter L₁ x) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨newOuter L₂ x, mem_filter.2 ⟨hx2, hgt⟩, fun h => lt_irrefl _ (mem_filter.1 h).2⟩
          · intro p hp; exact mem_filter.2 ⟨(mem_filter.1 hp).1, lt_trans (mem_filter.1 hp).2 hgt⟩
        exact False.elim ((Finset.card_lt_card hss).ne hc.symm)
    -- Step 3: `N` agrees directly (`newOuter = L.1` on `N`), so
    -- `(D ∪ U).image L₁.1 = (D ∪ U).image L₂.1`, hence `duSlot L₁ = duSlot L₂`, hence
    -- `D.image L₁.1 = D.image L₂.1` (from `hDset`) and `U.image L₁.1 = U.image L₂.1`, and `D`, `U`
    -- have the same internal orders (from `hNO_ord`), so `L₁` and `L₂` agree everywhere.
    have hN_eq : ∀ x ∈ N, L₁.1 x = L₂.1 x := by
      intro x hx
      have hxnot : x ∉ T := (mem_neutral.1 hx).1
      have hxD : x ∉ D := fun h => not_le_of_mem_neutral_lowerDist hx h le_rfl
      have hxU : x ∉ U := fun h => not_le_of_mem_upperDist_neutral h hx le_rfl
      have h := hNO_eq x hxnot
      dsimp only [newOuter] at h
      rwa [dite_eq_right hxD, dite_eq_right hxU, dite_eq_right hxD, dite_eq_right hxU] at h
    have hDU_img : (D ∪ U).image L₁.1 = (D ∪ U).image L₂.1 := by
      have hcompl : ∀ L : LinExt α,
          (D ∪ U).image L.1 = Finset.univ \ (T.image L.1 ∪ N.image L.1) := by
        intro L; ext p; simp only [mem_image, mem_sdiff, mem_univ, true_and, mem_union]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rintro (⟨t, ht, htx⟩ | ⟨w, hw, hwx⟩)
          · have : t = x := L.1.injective htx; subst this
            rcases hx with hD | hU
            · exact (mem_lowerDist.1 hD).1 ht
            · exact (mem_upperDist.1 hU).1 ht
          · have : w = x := L.1.injective hwx; subst this
            rcases hx with hD | hU
            · exact not_le_of_mem_neutral_lowerDist hw hD le_rfl
            · exact not_le_of_mem_upperDist_neutral hU hw le_rfl
        · intro hnot
          refine ⟨L.1.symm p, ?_, by simp⟩
          have hnotT : L.1.symm p ∉ T := fun h => hnot (Or.inl ⟨L.1.symm p, h, by simp⟩)
          have hnotN : L.1.symm p ∉ N := fun h => hnot (Or.inr ⟨L.1.symm p, h, by simp⟩)
          rcases mem_outsider_cases hnotT with hD | hU | hN
          · exact Or.inl hD
          · exact Or.inr hU
          · exact False.elim (hnotN hN)
      have hNimg : N.image L₁.1 = N.image L₂.1 := by
        ext p; simp only [mem_image]
        exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, (hN_eq z hz).symm.trans h⟩,
               fun ⟨z, hz, h⟩ => ⟨z, hz, (hN_eq z hz).trans h⟩⟩
      rw [hcompl L₁, hcompl L₂, hTpos, hNimg]
    have hduSlot_eq : duSlot L₁ = duSlot L₂ := by
      apply OrderEmbedding.eq_of_range_eq
      simp only [duSlot, Finset.range_orderEmbOfFin, hDU_img]
    have hD_img : D.image L₁.1 = D.image L₂.1 := by
      ext p; simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem : L₁.1 x ∈ Set.range (duSlot L₁) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_image_of_mem _ (Finset.mem_union_left U hx)
        obtain ⟨k, hk⟩ := hmem
        have hkD : L₂.1.symm (duSlot L₂ k) ∈ D := (hDset k).1 (by simpa [hk] using hx)
        exact ⟨L₂.1.symm (duSlot L₂ k), hkD, by rw [← hduSlot_eq, hk]; simp⟩
      · rintro ⟨x, hx, rfl⟩
        have hmem : L₂.1 x ∈ Set.range (duSlot L₂) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_image_of_mem _ (Finset.mem_union_left U hx)
        obtain ⟨k, hk⟩ := hmem
        have hkD : L₁.1.symm (duSlot L₁ k) ∈ D := (hDset k).2 (by simpa [hk] using hx)
        exact ⟨L₁.1.symm (duSlot L₁ k), hkD, by rw [hduSlot_eq, hk]; simp⟩
    have hU_img : U.image L₁.1 = U.image L₂.1 := by
      have h1 : U.image L₁.1 = (D ∪ U).image L₁.1 \ D.image L₁.1 := by
        rw [Finset.image_union, Finset.union_sdiff_cancel_left]
        refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp1
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hp2
        exact Finset.disjoint_left.1 hdisj_DU ha (L₁.1.injective hba ▸ hb)
      have h2 : U.image L₂.1 = (D ∪ U).image L₂.1 \ D.image L₂.1 := by
        rw [Finset.image_union, Finset.union_sdiff_cancel_left]
        refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp1
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hp2
        exact Finset.disjoint_left.1 hdisj_DU ha (L₂.1.injective hba ▸ hb)
      rw [h1, h2, hDU_img, hD_img]
    have hD_ord : ∀ x ∈ D, ∀ y ∈ D, L₁.Before x y ↔ L₂.Before x y := by
      intro x hx y hy
      have h1 : newOuter L₁ x < newOuter L₁ y ↔ L₁.Before x y := by
        dsimp only [newOuter]; rw [dite_eq_left hx, dite_eq_left hy, (duSlot L₁).lt_iff_lt]
        show (Classical.choose (hD_idx L₁ hx)).val < (Classical.choose (hD_idx L₁ hy)).val ↔ _
        rw [← Fin.lt_def, ← (dSlot L₁).lt_iff_lt,
          Classical.choose_spec (hD_idx L₁ hx), Classical.choose_spec (hD_idx L₁ hy)]
        rfl
      have h2 : newOuter L₂ x < newOuter L₂ y ↔ L₂.Before x y := by
        dsimp only [newOuter]; rw [dite_eq_left hx, dite_eq_left hy, (duSlot L₂).lt_iff_lt]
        show (Classical.choose (hD_idx L₂ hx)).val < (Classical.choose (hD_idx L₂ hy)).val ↔ _
        rw [← Fin.lt_def, ← (dSlot L₂).lt_iff_lt,
          Classical.choose_spec (hD_idx L₂ hx), Classical.choose_spec (hD_idx L₂ hy)]
        rfl
      rw [← h1, ← h2, hNO_ord x (mem_lowerDist.1 hx).1 y (mem_lowerDist.1 hy).1]
    have hU_ord : ∀ x ∈ U, ∀ y ∈ U, L₁.Before x y ↔ L₂.Before x y := by
      intro x hx y hy
      have hxD : x ∉ D := fun h => Finset.disjoint_left.1 hdisj_DU h hx
      have hyD : y ∉ D := fun h => Finset.disjoint_left.1 hdisj_DU h hy
      have h1 : newOuter L₁ x < newOuter L₁ y ↔ L₁.Before x y := by
        dsimp only [newOuter]
        rw [dite_eq_right hxD, dite_eq_left hx, dite_eq_right hyD, dite_eq_left hy,
          (duSlot L₁).lt_iff_lt]
        show D.card + (Classical.choose (hU_idx L₁ hx)).val <
          D.card + (Classical.choose (hU_idx L₁ hy)).val ↔ _
        rw [Nat.add_lt_add_iff_left, ← Fin.lt_def, ← (uSlot L₁).lt_iff_lt,
          Classical.choose_spec (hU_idx L₁ hx), Classical.choose_spec (hU_idx L₁ hy)]
        rfl
      have h2 : newOuter L₂ x < newOuter L₂ y ↔ L₂.Before x y := by
        dsimp only [newOuter]
        rw [dite_eq_right hxD, dite_eq_left hx, dite_eq_right hyD, dite_eq_left hy,
          (duSlot L₂).lt_iff_lt]
        show D.card + (Classical.choose (hU_idx L₂ hx)).val <
          D.card + (Classical.choose (hU_idx L₂ hy)).val ↔ _
        rw [Nat.add_lt_add_iff_left, ← Fin.lt_def, ← (uSlot L₂).lt_iff_lt,
          Classical.choose_spec (hU_idx L₂ hx), Classical.choose_spec (hU_idx L₂ hy)]
        rfl
      rw [← h1, ← h2, hNO_ord x (mem_upperDist.1 hx).1 y (mem_upperDist.1 hy).1]
    have hD_eq := hsame_on D hD_img hD_ord
    have hU_eq := hsame_on U hU_img hU_ord
    apply Subtype.ext; apply Equiv.ext; intro x
    by_cases hxT : x ∈ T
    · exact hT_eq x hxT
    · rcases mem_outsider_cases hxT with hxD | hxU | hxN
      · exact hD_eq x hxD
      · exact hU_eq x hxU
      · exact hN_eq x hxN
  have hDU_le : D.card + U.card ≤ n - T.card := by
    have hsub : D ∪ U ⊆ Tᶜ := by
      intro x hx
      rw [Finset.mem_compl]
      rcases Finset.mem_union.1 hx with h | h
      · exact (mem_lowerDist.1 h).1
      · exact (mem_upperDist.1 h).1
    have hle := Finset.card_le_card hsub
    rw [hDU_card, Finset.card_compl] at hle
    exact hle
  have hchoose_le : (D.card + U.card).choose D.card ≤ (n - T.card).choose ((n - T.card) / 2) := by
    calc (D.card + U.card).choose D.card
        ≤ (n - T.card).choose D.card := Nat.choose_le_choose D.card hDU_le
      _ ≤ (n - T.card).choose ((n - T.card) / 2) := Nat.choose_le_middle D.card (n - T.card)
  have hcard_pow : ∀ (m k : ℕ), Nat.card {s : Finset (Fin m) // s.card = k} = m.choose k := by
    intro m k
    have heq : Nat.card {s : Finset (Fin m) // s.card = k} =
        ((Finset.univ : Finset (Fin m)).powersetCard k).card := by
      rw [Nat.card_eq_fintype_card]
      change (Finset.univ : Finset {s : Finset (Fin m) // s.card = k}).card = _
      refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
      · intro s _; exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, s.2⟩
      · intro s₁ _ s₂ _ h; exact Subtype.ext h
      · intro s hs; exact ⟨⟨s, (Finset.mem_powersetCard.1 hs).2⟩, Finset.mem_univ _, rfl⟩
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hle : Nat.card (LinExt α) ≤ Nat.card {L' : LinExt α // IsBaseline T L'} *
      (n.choose T.card * (n - T.card).choose ((n - T.card) / 2)) := by
    have h1 := Nat.card_le_card_of_injective enc henc_inj
    rw [Nat.card_prod, Nat.card_prod, hcard_pow n T.card, hcard_pow (D.card + U.card) D.card] at h1
    exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hchoose_le))
  exact one_div_le_prob hle

end BaselineAndSlots

section ExchangeableMiddle

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- Level of index `i` relative to front set `F` (level 0), middle (level 1), rear set `R`
(level 2). -/
def perimLevel {m : ℕ} (F R : Finset (Fin m)) (i : Fin m) : ℕ :=
  if i ∈ F then 0 else if i ∈ R then 2 else 1

/-- Sorted-perimeter pair sign: `+1` when `i` strictly precedes `j` across blocks or both lie in
the same sorted perimeter block (`F` or `R`), `-1` when `j` precedes `i` across blocks, and `0`
when both lie in the exchangeable middle. -/
def sortedPerimSign {m : ℕ} (F R : Finset (Fin m)) (i j : Fin m) : ℝ :=
  let a := perimLevel F R i
  let b := perimLevel F R j
  if a < b ∨ (a = b ∧ a ≠ 1) then 1 else if b < a then -1 else 0

/-- **Master Weighted Exchangeable-Perimeter Theorem**:
let `T` be a designated antichain of size `m` with `HasSideCaps T ℓ r` and `ℓ + r < m`. If
nonnegative weights `w : Fin m → Fin m → ℝ` (strictly positive total `W = ∑_{i < j} w i j`)
satisfy `∑_{i < j} w i j * sortedPerimSign F R i j ≤ W / 3` for every pair of disjoint subsets
`F, R ⊆ Fin m` of sizes `ℓ` and `r`, then
`HasBalanceMargin T (1 / 3 + prob (IsBaseline T) / 6)`. -/
theorem weighted_perimeter_balance {T : Finset α} (hT : IsDesignatedAntichain T) {ℓ r : ℕ}
    (hcaps : HasSideCaps T ℓ r) (hcard : ℓ + r < T.card)
    (w : Fin T.card → Fin T.card → ℝ) (hw_nonneg : ∀ i j, i < j → 0 ≤ w i j)
    (hW_pos : 0 < ∑ i : Fin T.card, ∑ j : Fin T.card, if i < j then w i j else 0)
    (hscore : ∀ F R : Finset (Fin T.card), Disjoint F R → F.card = ℓ → R.card = r →
      (∑ i : Fin T.card, ∑ j : Fin T.card,
        if i < j then w i j * sortedPerimSign F R i j else 0) ≤
      (∑ i : Fin T.card, ∑ j : Fin T.card, if i < j then w i j else 0) / 3) :
    HasBalanceMargin T (1 / 3 + prob (IsBaseline T) / 6) := by
  classical
  let m := T.card
  let β := prob (IsBaseline T)
  let θ := (1 - β) / 3
  have hθ : 1 - prob (IsBaseline T) ≤ 3 * θ := by dsimp only [θ, β]; linarith
  rcases exists_canonical_order_or_margin (unbiasedOn_baseline hT) hθ with hbal | ⟨σ, hσ⟩
  · have hmargin : (1 - θ) / 2 = 1 / 3 + β / 6 := by dsimp only [θ]; ring
    rwa [hmargin] at hbal
  · -- Contradiction: weighted sum of canonical biases is strictly `> W * (1 - β) / 3`, while
    -- averaging over middle-slot permutations gives `≤ W * (1 - β) / 3`!
    exfalso
    let W := ∑ i : Fin m, ∑ j : Fin m, if i < j then w i j else 0
    have hgt : W * θ < ∑ i : Fin m, ∑ j : Fin m,
        if i < j then w i j * signedBias (σ i).1 (σ j).1 else 0 := by
      have hdiff : 0 < ∑ i : Fin m, ∑ j : Fin m,
          if i < j then w i j * (signedBias (σ i).1 (σ j).1 - θ) else 0 := by
        -- At least one pair `i < j` has `w i j > 0` (since `W > 0`), and all terms are `≥ 0`
        -- with strict positivity at that pair!
        have hex : ∃ i j : Fin m, i < j ∧ 0 < w i j := by
          by_contra hall
          push Not at hall
          have hle : W ≤ 0 := by
            refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
            split_ifs with hij
            · exact hall i j hij
            · exact le_rfl
          linarith
        obtain ⟨i₀, j₀, hij₀, hw₀⟩ := hex
        refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => ?_)
          ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ => ?_)
            ⟨j₀, Finset.mem_univ _, ?_⟩⟩
        · split_ifs with hij
          · exact mul_nonneg (hw_nonneg i j hij) (sub_nonneg.2 (le_of_lt (hσ i j hij)))
          · exact le_rfl
        · split_ifs with hij
          · exact mul_nonneg (hw_nonneg i₀ j hij) (sub_nonneg.2 (le_of_lt (hσ i₀ j hij)))
          · exact le_rfl
        · rw [ite_eq_left hij₀]
          exact mul_pos hw₀ (sub_pos.2 (hσ i₀ j₀ hij₀))
      have hrew : (∑ i : Fin m, ∑ j : Fin m,
            if i < j then w i j * (signedBias (σ i).1 (σ j).1 - θ) else 0) =
          (∑ i : Fin m, ∑ j : Fin m,
            if i < j then w i j * signedBias (σ i).1 (σ j).1 else 0) - W * θ := by
        dsimp only [W]
        rw [Finset.sum_mul]
        simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      linarith
    -- Upper bound the weighted sum of signed biases by `W * (1 - β) / 3 = W * θ`:
    let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
    have hN_pos : (0 : ℝ) < Fintype.card (LinExt α) := by
      rw [← Nat.card_eq_fintype_card]; exact_mod_cast card_linExt_pos (α := α)
    -- Middle-slot permutation action on `LinExt α`:
    let q := m - ℓ - r
    have hq_pos : 0 < q := by dsimp only [q, m]; omega
    let midIdx (k : Fin q) : Fin m := ⟨ℓ + k.val, by dsimp only [q, m] at *; omega⟩
    have hℓ_lt : ℓ < m := by omega
    have hr_lt : r < m := by omega
    -- For any `π : Equiv.Perm (Fin q)` and `L : LinExt α`, permute the `q` middle `T`-elements
    -- while keeping every other element of `α` fixed!
    let permAlpha (L : LinExt α) (π : Equiv.Perm (Fin q)) : Equiv.Perm α :=
      { toFun := fun x =>
          if hx : ∃ k : Fin q, tElem L T (midIdx k) = x then
            tElem L T (midIdx (π (Classical.choose hx)))
          else x
        invFun := fun x =>
          if hx : ∃ k : Fin q, tElem L T (midIdx k) = x then
            tElem L T (midIdx (π.symm (Classical.choose hx)))
          else x
        left_inv := fun x => by
          dsimp only
          by_cases hx : ∃ k : Fin q, tElem L T (midIdx k) = x
          · simp only [hx, ↓reduceDIte]
            have hx' : ∃ k : Fin q, tElem L T (midIdx k) =
                tElem L T (midIdx (π (Classical.choose hx))) := ⟨_, rfl⟩
            simp only [hx', ↓reduceDIte]
            have hch : Classical.choose hx' = π (Classical.choose hx) := by
              have h1 := Classical.choose_spec hx'
              have h2 := tElem_injective L T h1
              exact Fin.ext (by have := congrArg Fin.val h2; dsimp only [midIdx] at this; omega)
            rw [hch, Equiv.symm_apply_apply]
            exact Classical.choose_spec hx
          · simp only [hx, ↓reduceDIte]
        right_inv := fun x => by
          dsimp only
          by_cases hx : ∃ k : Fin q, tElem L T (midIdx k) = x
          · simp only [hx, ↓reduceDIte]
            have hx' : ∃ k : Fin q, tElem L T (midIdx k) =
                tElem L T (midIdx (π.symm (Classical.choose hx))) := ⟨_, rfl⟩
            simp only [hx', ↓reduceDIte]
            have hch : Classical.choose hx' = π.symm (Classical.choose hx) := by
              have h1 := Classical.choose_spec hx'
              have h2 := tElem_injective L T h1
              exact Fin.ext (by have := congrArg Fin.val h2; dsimp only [midIdx] at this; omega)
            rw [hch, Equiv.apply_symm_apply]
            exact Classical.choose_spec hx
          · simp only [hx, ↓reduceDIte] }
    have hperm_mid : ∀ L π (k : Fin q),
        permAlpha L π (tElem L T (midIdx k)) = tElem L T (midIdx (π k)) := by
      intro L π k
      have hx : ∃ k' : Fin q, tElem L T (midIdx k') = tElem L T (midIdx k) := ⟨k, rfl⟩
      change (if hx : _ then _ else _) = _
      simp only [hx, ↓reduceDIte]
      have hch : Classical.choose hx = k := by
        have h1 := tElem_injective L T (Classical.choose_spec hx)
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp only [midIdx] at this; omega)
      rw [hch]
    have hperm_ext : ∀ (L : LinExt α) (π : Equiv.Perm (Fin q)),
        ∀ x y : α, x < y → L.1 (permAlpha L π x) < L.1 (permAlpha L π y) := by
      intro L π x y hxy
      by_cases hx : ∃ k : Fin q, tElem L T (midIdx k) = x
      · obtain ⟨k, rfl⟩ := hx
        have hyU : y ∈ upperDist T :=
          mem_upperDist.2 ⟨fun hyT => hT.not_le (tElem_mem L T _) hyT hxy.ne hxy.le,
            tElem L T (midIdx k), tElem_mem L T _, hxy⟩
        have hy_not : ¬ ∃ k' : Fin q, tElem L T (midIdx k') = y := by
          rintro ⟨k', rfl⟩; exact (mem_upperDist.1 hyU).1 (tElem_mem L T _)
        rw [hperm_mid]
        change L.1 (tElem L T (midIdx (π k))) < L.1 (if h : _ then _ else y)
        rw [dite_eq_right hy_not, apply_tElem]
        have hle : tSlot L T (midIdx (π k)) ≤ tSlot L T ⟨m - 1 - r, by omega⟩ :=
          (tSlot L T).monotone (show ℓ + (π k).val ≤ m - 1 - r by
            dsimp only [q, m] at *; have := (π k).isLt; omega)
        exact lt_of_le_of_lt hle (tSlot_cap_lt_upperDist hT hcaps hr_lt L hyU)
      · by_cases hy : ∃ k : Fin q, tElem L T (midIdx k) = y
        · obtain ⟨k, rfl⟩ := hy
          have hxD : x ∈ lowerDist T :=
            mem_lowerDist.2 ⟨fun hxT => hT.not_le hxT (tElem_mem L T _) hxy.ne hxy.le,
              tElem L T (midIdx k), tElem_mem L T _, hxy⟩
          rw [hperm_mid]
          change L.1 (if h : _ then _ else x) < L.1 (tElem L T (midIdx (π k)))
          rw [dite_eq_right hx, apply_tElem]
          have hle : tSlot L T ⟨ℓ, hℓ_lt⟩ ≤ tSlot L T (midIdx (π k)) :=
            (tSlot L T).monotone (show ℓ ≤ ℓ + (π k).val by omega)
          exact lt_of_lt_of_le (lowerDist_lt_tSlot_cap hT hcaps hℓ_lt L hxD) hle
        · change L.1 (if h : _ then _ else x) < L.1 (if h : _ then _ else y)
          rw [dite_eq_right hx, dite_eq_right hy]
          exact L.2 hxy
    let act (π : Equiv.Perm (Fin q)) (L : LinExt α) : LinExt α :=
      ⟨(permAlpha L π).trans L.1, hperm_ext L π⟩
    -- Notice `act π L` preserves the set of `T`-slots AND preserves every `tElem` outside `midIdx`
    -- while permuting `tElem` on `midIdx` by `π⁻¹`:
    -- `(act π L).1 (tElem L T (midIdx k)) = L.1 (tElem L T (midIdx (π k)))`
    -- `= tSlot L T (midIdx (π k))`,
    -- so `tElem (act π L) T (midIdx k) = tElem L T (midIdx (π⁻¹ k))`, and `act π` is a bijection
    -- on `LinExt α` preserving `IsBaseline T`.
    have hact_tSlot : ∀ π L, tSlot (act π L) T = tSlot L T := by
      intro π L
      apply OrderEmbedding.eq_of_range_eq
      simp only [tSlot, Finset.range_orderEmbOfFin]
      ext p; simp only [Finset.mem_coe, Finset.mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨permAlpha L π t, ?_, rfl⟩
        by_cases h : ∃ k : Fin q, tElem L T (midIdx k) = t
        · obtain ⟨k, rfl⟩ := h; rw [hperm_mid]; exact tElem_mem L T _
        · change (if h : _ then _ else t) ∈ T; rw [dite_eq_right h]; exact ht
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(permAlpha L π).symm t, ?_, by simp [act]⟩
        by_cases h : ∃ k : Fin q, tElem L T (midIdx k) = t
        · obtain ⟨k, rfl⟩ := h
          have h1 : (permAlpha L π).symm (tElem L T (midIdx k)) = tElem L T (midIdx (π.symm k)) :=
            (permAlpha L π).symm_apply_eq.2 (by rw [hperm_mid, Equiv.apply_symm_apply])
          rw [h1]; exact tElem_mem L T _
        · have h1 : (permAlpha L π).symm t = t :=
            (permAlpha L π).symm_apply_eq.2 (by
              show t = if hx : ∃ k : Fin q, tElem L T (midIdx k) = t then
                tElem L T (midIdx (π (Classical.choose hx))) else t
              simp only [h, ↓reduceDIte])
          rw [h1]; exact ht
    have hact_base : ∀ π L, IsBaseline T (act π L) ↔ IsBaseline T L := by
      intro π L
      have hT_min_max : ∀ (L' : LinExt α), IsBaseline T L' ↔
          (∀ d ∈ lowerDist T, ∀ i : Fin m, L'.1 d < tSlot L' T i) ∧
          (∀ u ∈ upperDist T, ∀ i : Fin m, tSlot L' T i < L'.1 u) := by
        intro L'
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun d hd i => by rw [← apply_tElem]; exact h1 d hd _ (tElem_mem L' T i),
                 fun u hu i => by rw [← apply_tElem]; exact h2 u hu _ (tElem_mem L' T i)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨fun d hd t ht => ?_, fun u hu t ht => ?_⟩
          · obtain ⟨i, rfl⟩ := exists_tElem_eq L' ht
            rw [LinExt.Before, apply_tElem]; exact h1 d hd i
          · obtain ⟨i, rfl⟩ := exists_tElem_eq L' ht
            rw [LinExt.Before, apply_tElem]; exact h2 u hu i
      rw [hT_min_max (act π L), hT_min_max L, hact_tSlot]
      have hfix : ∀ x ∉ T, (act π L).1 x = L.1 x := by
        intro x hx
        have hnot : ¬ ∃ k : Fin q, tElem L T (midIdx k) = x := by
          rintro ⟨k, rfl⟩; exact hx (tElem_mem L T _)
        change L.1 (if h : _ then _ else x) = L.1 x
        rw [dite_eq_right hnot]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun d hd i => by simpa [hfix d (mem_lowerDist.1 hd).1] using h1 d hd i,
               fun u hu i => by simpa [hfix u (mem_upperDist.1 hu).1] using h2 u hu i⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun d hd i => by simpa [hfix d (mem_lowerDist.1 hd).1] using h1 d hd i,
               fun u hu i => by simpa [hfix u (mem_upperDist.1 hu).1] using h2 u hu i⟩
    have hact_tElem_mid : ∀ π L (k : Fin q),
        tElem (act π L) T (midIdx k) = tElem L T (midIdx (π.symm k)) := by
      intro π L k
      apply (act π L).1.injective
      rw [apply_tElem, hact_tSlot]
      change tSlot L T (midIdx k) = L.1 (permAlpha L π (tElem L T (midIdx (π.symm k))))
      rw [hperm_mid, Equiv.apply_symm_apply, apply_tElem]
    have hact_inv : ∀ π L, act π.symm (act π L) = L := by
      intro π L
      apply Subtype.ext; apply Equiv.ext; intro x
      by_cases hx : ∃ k : Fin q, tElem L T (midIdx k) = x
      · obtain ⟨k, rfl⟩ := hx
        change (act π L).1 (permAlpha (act π L) π.symm (tElem L T (midIdx k))) = L.1 _
        have hx' : tElem L T (midIdx k) = tElem (act π L) T (midIdx (π k)) := by
          rw [hact_tElem_mid, Equiv.symm_apply_apply]
        conv_lhs => rw [hx', hperm_mid, Equiv.symm_apply_apply, apply_tElem, hact_tSlot]
        rw [apply_tElem]
      · have hnot' : ¬ ∃ k : Fin q, tElem (act π L) T (midIdx k) = x := by
          rintro ⟨k, hk⟩
          rw [hact_tElem_mid] at hk
          exact hx ⟨π.symm k, hk⟩
        change (act π L).1 (if h : _ then _ else x) = L.1 x
        rw [dite_eq_right hnot']
        change L.1 (if h : _ then _ else x) = L.1 x
        rw [dite_eq_right hx]
    -- Double-sum bound: for each fixed `L`, averaging `signOf (act π L) (σ i) (σ j)` over all
    -- `π : Equiv.Perm (Fin q)` is bounded by `sortedPerimSign F_L R_L i j`!
    let frontFin (L : LinExt α) : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m =>
        ∃ k : Fin m, k.val < ℓ ∧ tElem L T k = (σ i).1
    let rearFin (L : LinExt α) : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m =>
        ∃ k : Fin m, m - r ≤ k.val ∧ tElem L T k = (σ i).1
    have hFR_props : ∀ L : LinExt α,
        Disjoint (frontFin L) (rearFin L) ∧ (frontFin L).card = ℓ ∧ (rearFin L).card = r := by
      intro L
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro i hF hR
        obtain ⟨k₁, hk₁, he₁⟩ := (Finset.mem_filter.1 hF).2
        obtain ⟨k₂, hk₂, he₂⟩ := (Finset.mem_filter.1 hR).2
        have := tElem_injective L T (he₁.trans he₂.symm)
        have : k₁.val = k₂.val := congrArg Fin.val this
        omega
      · have heq : frontFin L = (Finset.range ℓ).attach.image fun k =>
            σ.symm ⟨tElem L T ⟨k.1, lt_trans (Finset.mem_range.1 k.2) hℓ_lt⟩, tElem_mem L T _⟩ := by
          ext i
          simp only [frontFin, mem_filter, mem_univ, true_and, mem_image, mem_attach,
            Subtype.exists, mem_range, true_and]
          constructor
          · rintro ⟨k, hk, he⟩
            refine ⟨k.1, hk, ?_⟩
            apply σ.injective; apply Subtype.ext; simpa using he
          · rintro ⟨k, hk, rfl⟩
            exact ⟨⟨k, lt_trans hk hℓ_lt⟩, hk, by simp⟩
        rw [heq, card_image_of_injective]
        · simp
        · intro a b hab
          have h1 := σ.symm.injective hab
          have h2 := tElem_injective L T (congrArg Subtype.val h1)
          exact Subtype.ext (congrArg Fin.val h2)
      · have heq : rearFin L = (Finset.range r).attach.image fun k =>
            σ.symm ⟨tElem L T ⟨m - r + k.1, by have hk := Finset.mem_range.1 k.2; omega⟩,
              tElem_mem L T _⟩ := by
          ext i
          simp only [rearFin, mem_filter, mem_univ, true_and, mem_image, mem_attach,
            Subtype.exists, mem_range, true_and]
          constructor
          · rintro ⟨k, hk, he⟩
            refine ⟨k.1 - (m - r), by omega, ?_⟩
            apply σ.injective; apply Subtype.ext
            simpa [show m - r + (k.1 - (m - r)) = k.1 by omega] using he
          · rintro ⟨k, hk, rfl⟩
            exact ⟨⟨m - r + k, by dsimp only [m] at *; omega⟩,
              show m - r ≤ (⟨m - r + k, _⟩ : Fin m).val by dsimp only; omega, by simp⟩
        rw [heq, card_image_of_injective]
        · simp
        · intro a b hab
          have h1 := σ.symm.injective hab
          have h2 := tElem_injective L T (congrArg Subtype.val h1)
          have h3 : m - r + a.1 = m - r + b.1 := congrArg Fin.val h2
          exact Subtype.ext (by omega)
    have havg_pair : ∀ (L : LinExt α) (i j : Fin m), i < j →
        ∑ π : Equiv.Perm (Fin q), signOf (act π L) (σ i).1 (σ j).1 ≤
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
            sortedPerimSign (frontFin L) (rearFin L) i j := by
      intro L i j hij
      obtain ⟨ki, hki⟩ := exists_tElem_eq L (σ i).2
      obtain ⟨kj, hkj⟩ := exists_tElem_eq L (σ j).2
      have hne_ij : ki ≠ kj := by
        intro h; apply hij.ne; apply σ.injective; apply Subtype.ext
        rw [← hki, ← hkj, h]
      have hlev : ∀ (idx : Fin m) (k : Fin m), tElem L T k = (σ idx).1 →
          perimLevel (frontFin L) (rearFin L) idx =
            if k.val < ℓ then 0 else if m - r ≤ k.val then 2 else 1 := by
        intro idx k hk
        have hF_iff : idx ∈ frontFin L ↔ k.val < ℓ := by
          simp only [frontFin, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k', hk', he'⟩
            have : k' = k := tElem_injective L T (he'.trans hk.symm)
            exact this ▸ hk'
          · intro hlt; exact ⟨k, hlt, hk⟩
        have hR_iff : idx ∈ rearFin L ↔ m - r ≤ k.val := by
          simp only [rearFin, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k', hk', he'⟩
            have : k' = k := tElem_injective L T (he'.trans hk.symm)
            exact this ▸ hk'
          · intro hge; exact ⟨k, hge, hk⟩
        dsimp only [perimLevel]
        simp only [hF_iff, hR_iff]
      have hact_pos : ∀ (π : Equiv.Perm (Fin q)) (k : Fin m),
          (act π L).1 (tElem L T k) =
            if h1 : k.val < ℓ then tSlot L T k
            else if h2 : m - r ≤ k.val then tSlot L T k
            else tSlot L T (midIdx (π ⟨k.val - ℓ, by dsimp only [q]; omega⟩)) := by
        intro π k
        split_ifs with h1 h2
        · have hnot : ¬ ∃ c : Fin q, tElem L T (midIdx c) = tElem L T k := by
            rintro ⟨c, hc⟩
            have := congrArg Fin.val (tElem_injective L T hc)
            dsimp only [midIdx] at this; omega
          change L.1 (if h : _ then _ else tElem L T k) = _
          rw [dite_eq_right hnot, apply_tElem]
        · have hnot : ¬ ∃ c : Fin q, tElem L T (midIdx c) = tElem L T k := by
            rintro ⟨c, hc⟩
            have := congrArg Fin.val (tElem_injective L T hc)
            dsimp only [midIdx, q] at this; have := c.isLt; omega
          change L.1 (if h : _ then _ else tElem L T k) = _
          rw [dite_eq_right hnot, apply_tElem]
        · have hkeq : k = midIdx ⟨k.val - ℓ, by dsimp only [q]; omega⟩ := by
            apply Fin.ext; dsimp only [midIdx]; omega
          conv_lhs => rw [hkeq]
          change L.1 (permAlpha L π (tElem L T (midIdx _))) = _
          rw [hperm_mid, apply_tElem]
      have hli := hlev i ki hki
      have hlj := hlev j kj hkj
      dsimp only [sortedPerimSign]
      rw [hli, hlj]
      -- Case split on whether `(ki, kj)` are both in middle or not:
      by_cases hmid_both : (¬ ki.val < ℓ ∧ ¬ m - r ≤ ki.val) ∧ (¬ kj.val < ℓ ∧ ¬ m - r ≤ kj.val)
      · -- Both in middle: RHS is `0`, and LHS cancels to `0` by swapping `ki - ℓ` and `kj - ℓ`!
        simp only [hmid_both.1.1, hmid_both.1.2, hmid_both.2.1, hmid_both.2.2, ↓reduceIte,
          lt_self_iff_false, ne_eq, not_true_eq_false, and_false, or_false, mul_zero]
        let ci : Fin q := ⟨ki.val - ℓ, by dsimp only [q]; omega⟩
        let cj : Fin q := ⟨kj.val - ℓ, by dsimp only [q]; omega⟩
        have hcij : ci ≠ cj := fun h => hne_ij (Fin.ext (by
          have := congrArg Fin.val h; dsimp only [ci, cj] at this; omega))
        let sw : Equiv.Perm (Fin q) := Equiv.swap ci cj
        have hflip : ∀ π : Equiv.Perm (Fin q),
            signOf (act (π * sw) L) (σ i).1 (σ j).1 = -signOf (act π L) (σ i).1 (σ j).1 := by
          intro π
          unfold signOf
          have hb : ∀ ρ : Equiv.Perm (Fin q),
              (act ρ L).Before (σ i).1 (σ j).1 ↔ ρ ci < ρ cj := by
            intro ρ
            rw [← hki, ← hkj, LinExt.Before, hact_pos ρ ki, hact_pos ρ kj]
            simp only [hmid_both.1.1, hmid_both.1.2, hmid_both.2.1, hmid_both.2.2, ↓reduceDIte,
              (tSlot L T).lt_iff_lt, Fin.lt_def, midIdx]
            exact Nat.add_lt_add_iff_left
          rw [hb (π * sw), hb π]
          have h1 : (π * sw) ci = π cj := by simp [sw]
          have h2 : (π * sw) cj = π ci := by simp [sw]
          rw [h1, h2]
          by_cases hlt : π ci < π cj
          · have hgt : ¬ π cj < π ci := lt_asymm hlt
            simp [hlt, hgt]
          · have hgt : π cj < π ci :=
              lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hcij (π.injective h.symm))
            simp [hlt, hgt]
        have hsum_eq : (∑ π : Equiv.Perm (Fin q), signOf (act (π * sw) L) (σ i).1 (σ j).1) =
            ∑ π : Equiv.Perm (Fin q), signOf (act π L) (σ i).1 (σ j).1 :=
          Fintype.sum_equiv (Equiv.mulRight sw) _ _ (fun _ => rfl)
        have hneg : (∑ π : Equiv.Perm (Fin q), signOf (act π L) (σ i).1 (σ j).1) =
            -(∑ π : Equiv.Perm (Fin q), signOf (act π L) (σ i).1 (σ j).1) := by
          conv_lhs => rw [← hsum_eq]
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun π _ => hflip π
        linarith
      · -- Not both in middle: every `π` gives the exact constant sign (or `≤ 1` when same block)!
        have hconst : ∀ π : Equiv.Perm (Fin q),
            signOf (act π L) (σ i).1 (σ j).1 ≤
              if (if ki.val < ℓ then 0 else if m - r ≤ ki.val then 2 else 1) <
                  (if kj.val < ℓ then 0 else if m - r ≤ kj.val then 2 else 1) ∨
                 ((if ki.val < ℓ then 0 else if m - r ≤ ki.val then 2 else 1) =
                  (if kj.val < ℓ then 0 else if m - r ≤ kj.val then 2 else 1) ∧
                  (if ki.val < ℓ then 0 else if m - r ≤ ki.val then 2 else 1) ≠ 1)
              then (1 : ℝ)
              else if (if kj.val < ℓ then 0 else if m - r ≤ kj.val then 2 else 1) <
                      (if ki.val < ℓ then 0 else if m - r ≤ ki.val then 2 else 1)
              then -1 else 0 := by
          intro π
          have hsign_le1 : signOf (act π L) (σ i).1 (σ j).1 ≤ 1 := by
            unfold signOf; split_ifs <;> norm_num
          have hbef_false : (act π L).1 (tElem L T kj) < (act π L).1 (tElem L T ki) →
              signOf (act π L) (σ i).1 (σ j).1 = -1 := by
            intro hlt
            unfold signOf
            have hnb : ¬ (act π L).Before (σ i).1 (σ j).1 := by
              rw [← hki, ← hkj, LinExt.Before]; exact lt_asymm hlt
            simp [hnb]
          by_cases hki1 : ki.val < ℓ
          · by_cases hkj1 : kj.val < ℓ
            · simp only [hki1, hkj1, ↓reduceIte]; norm_num; exact hsign_le1
            · by_cases hkj2 : m - r ≤ kj.val <;>
                (simp only [hki1, hkj1, hkj2, ↓reduceIte]; norm_num; exact hsign_le1)
          · by_cases hki2 : m - r ≤ ki.val
            · by_cases hkj1 : kj.val < ℓ
              · simp only [hki1, hki2, hkj1, ↓reduceIte]; norm_num
                rw [hbef_false]
                rw [hact_pos π kj, hact_pos π ki]
                simp only [hki1, hki2, hkj1, ↓reduceDIte]
                exact (tSlot L T).lt_iff_lt.2 (Fin.lt_def.2 (by omega))
              · by_cases hkj2 : m - r ≤ kj.val
                · simp only [hki1, hki2, hkj1, hkj2, ↓reduceIte]; norm_num; exact hsign_le1
                · simp only [hki1, hki2, hkj1, hkj2, ↓reduceIte]; norm_num
                  rw [hbef_false]
                  rw [hact_pos π kj, hact_pos π ki]
                  simp only [hki1, hki2, hkj1, hkj2, ↓reduceDIte]
                  apply (tSlot L T).lt_iff_lt.2
                  show (midIdx (π ⟨kj.val - ℓ, _⟩)).val < ki.val
                  dsimp only [midIdx, q]; have := (π ⟨kj.val - ℓ, by omega⟩).isLt; omega
            · by_cases hkj1 : kj.val < ℓ
              · simp only [hki1, hki2, hkj1, ↓reduceIte]; norm_num
                rw [hbef_false]
                rw [hact_pos π kj, hact_pos π ki]
                simp only [hki1, hki2, hkj1, ↓reduceDIte]
                apply (tSlot L T).lt_iff_lt.2
                show kj.val < (midIdx (π ⟨ki.val - ℓ, _⟩)).val
                dsimp only [midIdx]; omega
              · by_cases hkj2 : m - r ≤ kj.val
                · simp only [hki1, hki2, hkj1, hkj2, ↓reduceIte]; norm_num; exact hsign_le1
                · exact False.elim (hmid_both ⟨⟨hki1, hki2⟩, ⟨hkj1, hkj2⟩⟩)
        calc ∑ π : Equiv.Perm (Fin q), signOf (act π L) (σ i).1 (σ j).1
            ≤ ∑ _π : Equiv.Perm (Fin q), _ := Finset.sum_le_sum fun π _ => hconst π
          _ = (Fintype.card (Equiv.Perm (Fin q)) : ℝ) * _ := by simp
    -- Combine the double sum over `(L, π)` with `IsBaseline` unbiasedness!
    have hP_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin q)) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin q))
    have hle_sum :
        (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j * signedBias (σ i).1 (σ j).1 else 0) ≤
          W * θ := by
      -- First rewrite `signedBias (σ i) (σ j)` as average over `¬ IsBaseline T L`!
      have hsb_nonbase : ∀ i j : Fin m, i < j →
          signedBias (σ i).1 (σ j).1 =
            (∑ L : LinExt α, if IsBaseline T L then 0 else signOf L (σ i).1 (σ j).1) /
              (Fintype.card (LinExt α) : ℝ) := by
        intro i j hij
        have hne : (σ i).1 ≠ (σ j).1 := fun h => hij.ne (σ.injective (Subtype.ext h))
        rw [signedBias_eq_avg_sign hne]
        congr 1
        have h0 : ∑ L : LinExt α, (if IsBaseline T L then signOf L (σ i).1 (σ j).1 else 0) = 0 := by
          have hc := unbiasedOn_baseline hT (σ i).1 (σ i).2 (σ j).1 (σ j).2 hne
          have h1 : (∑ L : LinExt α,
              if IsBaseline T L ∧ L.Before (σ i).1 (σ j).1 then (1 : ℝ) else 0) =
              (Nat.card {L : LinExt α // IsBaseline T L ∧ L.Before (σ i).1 (σ j).1} : ℝ) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [Finset.sum_boole]
          have h2 : (∑ L : LinExt α,
              if IsBaseline T L ∧ L.Before (σ j).1 (σ i).1 then (1 : ℝ) else 0) =
              (Nat.card {L : LinExt α // IsBaseline T L ∧ L.Before (σ j).1 (σ i).1} : ℝ) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simp [Finset.sum_boole]
          have hdiff : ∑ L : LinExt α, (if IsBaseline T L then signOf L (σ i).1 (σ j).1 else 0) =
              (∑ L : LinExt α, if IsBaseline T L ∧ L.Before (σ i).1 (σ j).1 then (1 : ℝ) else 0) -
              (∑ L : LinExt α,
                if IsBaseline T L ∧ L.Before (σ j).1 (σ i).1 then (1 : ℝ) else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun L _ => ?_
            unfold signOf
            by_cases hB : IsBaseline T L
            · by_cases hxy : L.Before (σ i).1 (σ j).1
              · have hyx : ¬ L.Before (σ j).1 (σ i).1 := L.before_asymm hxy
                simp [hB, hxy, hyx]
              · have hyx : L.Before (σ j).1 (σ i).1 := (L.before_or_before hne).resolve_left hxy
                simp [hB, hxy, hyx]
            · simp [hB]
          rw [hdiff, h1, h2, hc, sub_self]
        have hadd : ∑ L : LinExt α, signOf L (σ i).1 (σ j).1 =
            (∑ L : LinExt α, if IsBaseline T L then signOf L (σ i).1 (σ j).1 else 0) +
            (∑ L : LinExt α, if IsBaseline T L then 0 else signOf L (σ i).1 (σ j).1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun L _ => ?_
          split_ifs <;> ring
        linarith
      -- Average over `π : Equiv.Perm (Fin q)`:
      have hact_equiv : ∀ π : Equiv.Perm (Fin q), Function.Bijective (act π) := by
        intro π
        exact Function.bijective_iff_has_inverse.2 ⟨act π.symm, hact_inv π, fun L => by
          simpa using hact_inv π.symm L⟩
      have hnonbase_avg : ∀ i j : Fin m, i < j →
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
            (∑ L : LinExt α, if IsBaseline T L then 0 else signOf L (σ i).1 (σ j).1) =
          ∑ L : LinExt α, if IsBaseline T L then 0 else
            ∑ π : Equiv.Perm (Fin q), signOf (act π L) (σ i).1 (σ j).1 := by
        intro i j _
        have h1 : (Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
            (∑ L : LinExt α, if IsBaseline T L then 0 else signOf L (σ i).1 (σ j).1) =
            ∑ π : Equiv.Perm (Fin q),
              ∑ L : LinExt α, if IsBaseline T L then 0 else signOf L (σ i).1 (σ j).1 := by
          simp
        rw [h1]
        have h2 : ∀ π : Equiv.Perm (Fin q),
            (∑ L : LinExt α, if IsBaseline T L then 0 else signOf L (σ i).1 (σ j).1) =
            ∑ L : LinExt α, if IsBaseline T L then 0 else signOf (act π L) (σ i).1 (σ j).1 := by
          intro π
          refine (Fintype.sum_equiv (Equiv.ofBijective (act π) (hact_equiv π)) _ _ fun L => ?_).symm
          simp only [Equiv.ofBijective_apply, hact_base π L]
        rw [Finset.sum_congr rfl fun π _ => h2 π, Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => ?_
        split_ifs <;> simp
      have hmain : (Fintype.card (Equiv.Perm (Fin q)) : ℝ) * (Fintype.card (LinExt α) : ℝ) *
          (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j * signedBias (σ i).1 (σ j).1 else 0) ≤
          (Fintype.card (Equiv.Perm (Fin q)) : ℝ) * (Fintype.card (LinExt α) : ℝ) * (W * θ) := by
        have hL_eq : (Fintype.card (Equiv.Perm (Fin q)) : ℝ) * (Fintype.card (LinExt α) : ℝ) *
            (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j * signedBias (σ i).1 (σ j).1 else 0) =
            ∑ L : LinExt α, if IsBaseline T L then 0 else
              ∑ i : Fin m, ∑ j : Fin m, if i < j then
                w i j * ∑ π : Equiv.Perm (Fin q), signOf (act π L) (σ i).1 (σ j).1 else 0 := by
          rw [Finset.mul_sum]
          have hstep : ∀ i : Fin m,
              (Fintype.card (Equiv.Perm (Fin q)) : ℝ) * (Fintype.card (LinExt α) : ℝ) *
                (∑ j : Fin m, if i < j then w i j * signedBias (σ i).1 (σ j).1 else 0) =
              ∑ j : Fin m, ∑ L : LinExt α, if IsBaseline T L then 0 else
                if i < j then w i j * ∑ π : Equiv.Perm (Fin q),
                  signOf (act π L) (σ i).1 (σ j).1 else 0 := by
            intro i
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hij
            · rw [hsb_nonbase i j hij]
              have hcancel : (Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
                  (Fintype.card (LinExt α) : ℝ) *
                  (w i j * ((∑ L : LinExt α, if IsBaseline T L then 0 else
                    signOf L (σ i).1 (σ j).1) / (Fintype.card (LinExt α) : ℝ))) =
                  w i j * ((Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
                    (∑ L : LinExt α, if IsBaseline T L then 0 else signOf L (σ i).1 (σ j).1)) := by
                field_simp [hN_pos.ne']
              rw [hcancel, hnonbase_avg i j hij, Finset.mul_sum]
              refine Finset.sum_congr rfl fun L _ => ?_
              split_ifs <;> ring
            · simp
          rw [Finset.sum_congr rfl fun i _ => hstep i]
          trans ∑ i : Fin m, ∑ L : LinExt α, ∑ j : Fin m, if IsBaseline T L then 0 else
            if i < j then w i j * ∑ π : Equiv.Perm (Fin q),
              signOf (act π L) (σ i).1 (σ j).1 else 0
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ => ?_
            by_cases hB : IsBaseline T L
            · simp [hB]
            · simp [hB]
        rw [hL_eq]
        have hperL : ∀ L : LinExt α,
            (if IsBaseline T L then 0 else
              ∑ i : Fin m, ∑ j : Fin m, if i < j then
                w i j * ∑ π : Equiv.Perm (Fin q), signOf (act π L) (σ i).1 (σ j).1 else 0) ≤
            if IsBaseline T L then 0 else
              (Fintype.card (Equiv.Perm (Fin q)) : ℝ) * (W / 3) := by
          intro L
          split_ifs with hB
          · exact le_rfl
          · have h1 : (∑ i : Fin m, ∑ j : Fin m, if i < j then
                w i j * ∑ π : Equiv.Perm (Fin q), signOf (act π L) (σ i).1 (σ j).1 else 0) ≤
                ∑ i : Fin m, ∑ j : Fin m, if i < j then
                  w i j * ((Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
                    sortedPerimSign (frontFin L) (rearFin L) i j) else 0 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              split_ifs with hij
              · exact mul_le_mul_of_nonneg_left (havg_pair L i j hij) (hw_nonneg i j hij)
              · exact le_rfl
            have h2 : (∑ i : Fin m, ∑ j : Fin m, if i < j then
                w i j * ((Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
                  sortedPerimSign (frontFin L) (rearFin L) i j) else 0) =
                (Fintype.card (Equiv.Perm (Fin q)) : ℝ) *
                  (∑ i : Fin m, ∑ j : Fin m, if i < j then
                    w i j * sortedPerimSign (frontFin L) (rearFin L) i j else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
            obtain ⟨hd, hf, hr'⟩ := hFR_props L
            exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (hscore _ _ hd hf hr') hP_pos.le)
        refine (Finset.sum_le_sum fun L _ => hperL L).trans ?_
        have hnb_cnt : (∑ L : LinExt α, if IsBaseline T L then (0 : ℝ) else 1) =
            (Fintype.card (LinExt α) : ℝ) * (1 - β) := by
          dsimp only [β]
          rw [prob_eq_sum_indicator (IsBaseline T)]
          have h1 : (∑ L : LinExt α, if IsBaseline T L then (0 : ℝ) else 1) +
              (∑ L : LinExt α, if IsBaseline T L then (1 : ℝ) else 0) =
              (Fintype.card (LinExt α) : ℝ) := by
            rw [← Finset.sum_add_distrib]
            have : ∀ L : LinExt α, (if IsBaseline T L then (0 : ℝ) else 1) +
                (if IsBaseline T L then (1 : ℝ) else 0) = 1 := fun L => by split_ifs <;> ring
            simp [this]
          field_simp [hN_pos.ne']
          linarith
        have hconst_sum : (∑ L : LinExt α, if IsBaseline T L then (0 : ℝ) else
              (Fintype.card (Equiv.Perm (Fin q)) : ℝ) * (W / 3)) =
            (∑ L : LinExt α, if IsBaseline T L then (0 : ℝ) else 1) *
              ((Fintype.card (Equiv.Perm (Fin q)) : ℝ) * (W / 3)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun L _ => ?_
          split_ifs <;> ring
        rw [hconst_sum, hnb_cnt]
        dsimp only [θ]
        linarith
      exact le_of_mul_le_mul_left hmain (mul_pos hP_pos hN_pos)
    linarith

end ExchangeableMiddle

section ConcretePerimeterTheorems

variable {α : Type*} [PartialOrder α] [Fintype α]

/-- Adjacent-path score for any `f : α → α → ℝ` along a list. -/
def pathScore {β : Type*} (f : β → β → ℝ) : List β → ℝ
  | a :: b :: tail => f a b + pathScore f (b :: tail)
  | _ => 0

theorem pathScore_insert_le {β : Type*} (f : β → β → ℝ) (x : β) (c : ℝ) (p q : List β)
    (hc : -1 ≤ c ∧ c ≤ 1) (hbound : ∀ a b, -1 ≤ f a b)
    (hp : ∀ a ∈ p, f a x = c) (hq : ∀ b ∈ q, f x b = -c) :
    pathScore f (p ++ x :: q) ≤ 1 + pathScore f (p ++ q) := by
  induction p with
  | nil =>
    cases q with
    | nil => simp [pathScore]
    | cons b q =>
      have hb := hq b (by simp)
      simp only [List.nil_append, pathScore]
      linarith [hc.1]
  | cons a p ih =>
    cases p with
    | nil =>
      have ha := hp a (by simp)
      cases q with
      | nil =>
        simp only [List.cons_append, List.nil_append, pathScore]
        linarith [hc.2]
      | cons b q =>
        have hb := hq b (by simp)
        simp only [List.cons_append, List.nil_append, pathScore]
        linarith [hbound a b]
    | cons b p =>
      have h := ih (fun z hz => hp z (List.mem_cons_of_mem _ hz))
      change f a b + pathScore f ((b :: p) ++ x :: q) ≤
        1 + (f a b + pathScore f ((b :: p) ++ q))
      linarith

/-- For any disjoint `F, R ⊆ Fin m`, the adjacent-edge sorted-perimeter sum is at most
`F.card + R.card`. -/
theorem adjacent_sortedPerimSign_le {m : ℕ} (F R : Finset (Fin m)) (_hdisj : Disjoint F R) :
    (∑ i : Fin m, ∑ j : Fin m,
      if i.val + 1 = j.val then sortedPerimSign F R i j else 0) ≤
      (F.card + R.card : ℝ) := by
  classical
  -- Count directly: every adjacent edge `(i, i+1)` with positive sign has `i ∈ F` (at most `|F|`
  -- such edges!) or `i+1 ∈ R` (at most `|R|` such edges!) — wait, check ALL 9 level pairs `(a, b)`!
  -- `sortedPerimSign F R i j = 1` iff `(a < b) ∨ (a = b ∧ a ≠ 1)`, i.e.,
  -- `a = 0` (`i ∈ F`), OR `b = 2` (`j ∈ R`), since if `a ≠ 0` and `b ≠ 2`, then `a ∈ {1, 2}` and
  -- `b ∈ {0, 1}`, so `a ≥ b`, and `a = b` forces `a = b = 1` (sign `0`)!
  -- OH!! WHAT A 5-LINE PROOF!! Every positive term has `i ∈ F ∨ j ∈ R`, so the sum is
  -- `≤ ∑_{i ∈ F} 1 + ∑_{j ∈ R} 1 = F.card + R.card`!!
  have hterm : ∀ i j : Fin m,
      (if i.val + 1 = j.val then sortedPerimSign F R i j else 0) ≤
      (if i.val + 1 = j.val ∧ i ∈ F then (1 : ℝ) else 0) +
      (if i.val + 1 = j.val ∧ j ∈ R then (1 : ℝ) else 0) := by
    intro i j
    by_cases hij : i.val + 1 = j.val
    · simp only [hij, true_and, ↓reduceIte]
      dsimp only [sortedPerimSign, perimLevel]
      by_cases hiF : i ∈ F
      · simp only [hiF, ↓reduceIte]
        split_ifs <;> norm_num
      · by_cases hjR : j ∈ R
        · simp only [hiF, hjR, ↓reduceIte]
          split_ifs <;> norm_num
        · by_cases hiR : i ∈ R <;> by_cases hjF : j ∈ F <;>
            simp [hiF, hiR, hjF, hjR]
    · simp [hij]
  calc (∑ i : Fin m, ∑ j : Fin m,
        if i.val + 1 = j.val then sortedPerimSign F R i j else 0)
      ≤ ∑ i : Fin m, ∑ j : Fin m,
          ((if i.val + 1 = j.val ∧ i ∈ F then (1 : ℝ) else 0) +
           (if i.val + 1 = j.val ∧ j ∈ R then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val ∧ i ∈ F then (1 : ℝ) else 0) +
        (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val ∧ j ∈ R then (1 : ℝ) else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ (F.card : ℝ) + (R.card : ℝ) := by
        apply add_le_add
        · calc (∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val ∧ i ∈ F then (1 : ℝ) else 0)
              ≤ ∑ i : Fin m, if i ∈ F then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hiF : i ∈ F
                · simp only [hiF, and_true, ↓reduceIte]
                  by_cases hlt : i.val + 1 < m
                  · rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
                    · simp
                    · intro j _ hne; simp [show i.val + 1 ≠ j.val from fun h =>
                        hne (Fin.ext h.symm)]
                    · intro h; exact False.elim (h (Finset.mem_univ _))
                  · have h0 : ∀ j : Fin m, i.val + 1 ≠ j.val := fun j h =>
                      hlt (h ▸ j.isLt)
                    simp [h0]
                · simp [hiF]
            _ = (F.card : ℝ) := by simp
        · rw [Finset.sum_comm]
          calc (∑ j : Fin m, ∑ i : Fin m, if i.val + 1 = j.val ∧ j ∈ R then (1 : ℝ) else 0)
              ≤ ∑ j : Fin m, if j ∈ R then (1 : ℝ) else 0 := by
                refine Finset.sum_le_sum fun j _ => ?_
                by_cases hjR : j ∈ R
                · simp only [hjR, and_true, ↓reduceIte]
                  by_cases hpos : 0 < j.val
                  · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
                    · simp [show j.val - 1 + 1 = j.val by omega]
                    · intro i _ hne
                      simp [show i.val + 1 ≠ j.val from fun h =>
                        hne (Fin.ext (by dsimp only; omega))]
                    · intro h; exact False.elim (h (Finset.mem_univ _))
                  · have h0 : ∀ i : Fin m, i.val + 1 ≠ j.val := fun i h => by omega
                    simp [h0]
                · simp [hjR]
            _ = (R.card : ℝ) := by simp
    _ = (F.card + R.card : ℝ) := rfl

/-- **Sparse Outsider Perimeter Theorem (`balance-sparse-outsider-perimeter.md`)**:
if `T` is an `m`-element designated antichain with `HasSideCaps T ℓ r`, `m ≥ 3(ℓ + r) + 1`, and
`m ≥ 2`, then `T` has a pair with balance margin `1/3 + 1/(6 n^(ℓ + r))`. -/
theorem sparse_perimeter_balance {T : Finset α} (hT : IsDesignatedAntichain T) {ℓ r : ℕ}
    (hcaps : HasSideCaps T ℓ r) (hsize : 3 * (ℓ + r) + 1 ≤ T.card) (hm2 : 2 ≤ T.card) :
    HasBalanceMargin T (1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ (ℓ + r))) := by
  classical
  have hcard : ℓ + r < T.card := by omega
  let m := T.card
  let w : Fin m → Fin m → ℝ := fun i j => if i.val + 1 = j.val then 1 else 0
  have hW_eq : (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j else 0) = (m - 1 : ℝ) := by
    have h1 : ∀ i : Fin m, (∑ j : Fin m, if i < j then w i j else 0) =
        if i.val + 1 < m then (1 : ℝ) else 0 := by
      intro i
      by_cases hlt : i.val + 1 < m
      · rw [ite_eq_left hlt, Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
        · simp [w, Fin.lt_def]
        · intro j _ hne
          have hne' : i.val + 1 ≠ j.val := fun h => hne (Fin.ext h.symm)
          simp [w, hne']
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [ite_eq_right hlt]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne' : i.val + 1 ≠ j.val := fun h => hlt (h ▸ j.isLt)
        simp [w, hne']
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    have hcnt : (Finset.univ.filter fun i : Fin m => i.val + 1 < m).card = m - 1 := by
      have heq : Finset.univ.filter (fun i : Fin m => i.val + 1 < m) =
          (Finset.range (m - 1)).attach.image fun k =>
            ⟨k.1, lt_of_lt_of_le (Finset.mem_range.1 k.2) (by omega)⟩ := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
          mem_range, true_and]
        exact ⟨fun hi => ⟨i.1, by omega, Fin.ext rfl⟩,
               fun ⟨k, hk, hki⟩ => by have : k = i.1 := congrArg Fin.val hki; omega⟩
      rw [heq, card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    rw [Finset.sum_boole, hcnt, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hW_pos : 0 < ∑ i : Fin m, ∑ j : Fin m, if i < j then w i j else 0 := by
    rw [hW_eq]; have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have hscore : ∀ F R : Finset (Fin m), Disjoint F R → F.card = ℓ → R.card = r →
      (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j * sortedPerimSign F R i j else 0) ≤
      (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j else 0) / 3 := by
    intro F R hd hf hr'
    rw [hW_eq]
    have heq : (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j * sortedPerimSign F R i j else 0) =
        ∑ i : Fin m, ∑ j : Fin m,
          if i.val + 1 = j.val then sortedPerimSign F R i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w]
      by_cases h1 : i.val + 1 = j.val
      · have hij : i < j := by rw [Fin.lt_def]; omega
        simp [h1, hij]
      · simp [h1]
    rw [heq]
    have hadj := adjacent_sortedPerimSign_le F R hd
    rw [hf, hr'] at hadj
    have hle : (ℓ + r : ℝ) ≤ (m - 1 : ℝ) / 3 := by
      have : (3 * (ℓ + r) + 1 : ℝ) ≤ m := by exact_mod_cast hsize
      linarith
    exact hadj.trans hle
  have hmain := weighted_perimeter_balance hT hcaps hcard w
    (fun i j _ => by dsimp only [w]; split_ifs <;> norm_num) hW_pos hscore
  have hbase := baseline_prob_ge_pow hT hcaps hcard
  obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := hmain
  have hmargin : 1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ (ℓ + r)) ≤
      1 / 3 + prob (IsBaseline T) / 6 := by
    have hdiv : 1 / (6 * (Fintype.card α : ℝ) ^ (ℓ + r)) =
        (1 / (Fintype.card α : ℝ) ^ (ℓ + r)) / 6 := by ring
    linarith
  exact ⟨x, hx, y, hy, hne, hmargin.trans h1, hmargin.trans h2⟩

/-- **One-Sided Sharp Exchangeable-Perimeter Theorem (`balance-exchangeable-perimeter-sharp.md`)**:
for any `k ≥ 1`, a designated antichain `T` with `HasSideCaps T k 0` and `|T| ≥ 2k + 1` has
`HasBalanceMargin T (1 / 3 + 1 / (6 n^k))`. -/
theorem cap_one_sided_lower_balance {T : Finset α} (hT : IsDesignatedAntichain T) {k : ℕ}
    (hk : 1 ≤ k) (hcaps : HasSideCaps T k 0) (hsize : 2 * k + 1 ≤ T.card) :
    HasBalanceMargin T (1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ k)) := by
  classical
  -- Restrict to a subset `S ⊆ T` of exact cardinality `2 * k + 1`:
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hsize
  have hS : IsDesignatedAntichain S := hT.subset hST
  have hScaps : HasSideCaps S k 0 := hcaps.subset hT hST
  let m := S.card
  have hm : m = 2 * k + 1 := hScard
  let hIdx : Fin m := ⟨2 * k - 2, by omega⟩
  let gIdx : Fin m := ⟨2 * k - 1, by omega⟩
  let fIdx : Fin m := ⟨2 * k, by omega⟩
  let w : Fin m → Fin m → ℝ := fun i j =>
    if i.val < 2 * k - 2 ∧ j = hIdx then 1
    else if i = hIdx ∧ j = gIdx then (k : ℝ)
    else if i = gIdx ∧ j = fIdx then 2
    else 0
  have hw_nonneg : ∀ i j : Fin m, i < j → 0 ≤ w i j := by
    intro i j _; dsimp only [w]; split_ifs <;> positivity
  have hW_eq : (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j else 0) = 3 * (k : ℝ) := by
    have hsplit : ∀ i : Fin m, (∑ j : Fin m, if i < j then w i j else 0) =
        if i.val < 2 * k - 2 then 1
        else if i = hIdx then (k : ℝ)
        else if i = gIdx then 2
        else 0 := by
      intro i
      by_cases h1 : i.val < 2 * k - 2
      · simp only [h1, ↓reduceIte]
        rw [Finset.sum_eq_single hIdx]
        · have hij : i < hIdx := Fin.lt_def.2 (show i.val < 2 * k - 2 from h1)
          simp [w, h1, hij]
        · intro j _ hne
          have hne_i : i ≠ hIdx := fun h => by
            have := congrArg Fin.val h; dsimp [hIdx] at this; omega
          have hne_g : i ≠ gIdx := fun h => by
            have := congrArg Fin.val h; dsimp [gIdx] at this; omega
          simp [w, hne, hne_i, hne_g]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · by_cases h2 : i = hIdx
        · simp only [h1, ↓reduceIte]
          subst h2
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single gIdx]
          · have hij : hIdx < gIdx := Fin.lt_def.2 (show 2 * k - 2 < 2 * k - 1 by omega)
            simp [w, hIdx, hij]
          · intro j _ hne
            have hne_g : hIdx ≠ gIdx := fun h => by
              have := congrArg Fin.val h; dsimp [hIdx, gIdx] at this; omega
            simp [w, hIdx, hne, hne_g]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · by_cases h3 : i = gIdx
          · simp only [h1, h2, ↓reduceIte]
            subst h3
            simp only [↓reduceIte]
            rw [Finset.sum_eq_single fIdx]
            · have hij : gIdx < fIdx := Fin.lt_def.2 (show 2 * k - 1 < 2 * k by omega)
              have hnot1 : ¬ (2 * k - 1 < 2 * k - 2) := by omega
              have hne_gh : gIdx ≠ hIdx := fun h => by
                have := congrArg Fin.val h; dsimp [gIdx, hIdx] at this; omega
              simp [w, gIdx, hij, hnot1, hne_gh]
            · intro j _ hne
              have hnot1 : ¬ (2 * k - 1 < 2 * k - 2) := by omega
              have hne_gh : gIdx ≠ hIdx := fun h => by
                have := congrArg Fin.val h; dsimp [gIdx, hIdx] at this; omega
              simp [w, gIdx, hne, hnot1, hne_gh]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · simp only [h1, h2, h3, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [w, h1, h2, h3]
    rw [Finset.sum_congr rfl fun i _ => hsplit i]
    have hsum1 :
        (∑ i : Fin m, if i.val < 2 * k - 2 then (1 : ℝ) else 0) = ((2 * k - 2 : ℕ) : ℝ) := by
      rw [Finset.sum_boole]
      have hcnt : (Finset.univ.filter fun i : Fin m => i.val < 2 * k - 2).card = 2 * k - 2 := by
        have heq : Finset.univ.filter (fun i : Fin m => i.val < 2 * k - 2) =
            (Finset.range (2 * k - 2)).attach.image fun a =>
              ⟨a.1, lt_of_lt_of_le (Finset.mem_range.1 a.2) (by omega)⟩ := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
            mem_range, true_and]
          exact ⟨fun hi => ⟨i.1, hi, Fin.ext rfl⟩,
                 fun ⟨a, ha, hia⟩ => by have : a = i.1 := congrArg Fin.val hia; omega⟩
        rw [heq, card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      rw [hcnt]
    have hcomb : ∀ i : Fin m,
        (if i.val < 2 * k - 2 then (1 : ℝ)
          else if i = hIdx then (k : ℝ)
          else if i = gIdx then 2 else 0) =
        (if i.val < 2 * k - 2 then (1 : ℝ) else 0) +
        (if i = hIdx then (k : ℝ) else 0) +
        (if i = gIdx then (2 : ℝ) else 0) := by
      intro i
      by_cases h1 : i.val < 2 * k - 2
      · have h2 : i ≠ hIdx := fun h => by have := congrArg Fin.val h; dsimp [hIdx] at this; omega
        have h3 : i ≠ gIdx := fun h => by have := congrArg Fin.val h; dsimp [gIdx] at this; omega
        simp [h1, h2, h3]
      · by_cases h2 : i = hIdx
        · have h3 : hIdx ≠ gIdx := fun h => by
            have := congrArg Fin.val h; dsimp [hIdx, gIdx] at this; omega
          simp only [h1, ↓reduceIte]
          subst h2
          simp [h3]
        · by_cases h3 : i = gIdx
          · simp only [h1, h2, ↓reduceIte]
            subst h3
            simp
          · simp [h1, h2, h3]
    rw [Finset.sum_congr rfl fun i _ => hcomb i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsum1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2k : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; ring
    linarith
  have hW_pos : 0 < ∑ i : Fin m, ∑ j : Fin m, if i < j then w i j else 0 := by
    rw [hW_eq]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hscore : ∀ F R : Finset (Fin m), Disjoint F R → F.card = k → R.card = 0 →
      (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j * sortedPerimSign F R i j else 0) ≤
      (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j else 0) / 3 := by
    intro F R _ hFk hR0
    have hR : R = ∅ := Finset.card_eq_zero.1 hR0
    subst hR
    rw [hW_eq]
    have hsign0 : ∀ i j : Fin m, sortedPerimSign F ∅ i j =
        if i ∈ F then 1 else if j ∈ F then -1 else 0 := by
      intro i j
      dsimp only [sortedPerimSign, perimLevel]
      by_cases hi : i ∈ F <;> by_cases hj : j ∈ F <;> simp [hi, hj]
    -- Evaluate the weighted sum explicitly in terms of `p = (F.filter (·.val < 2*k-2)).card` and
    -- membership of `hIdx`, `gIdx`, `fIdx` in `F`!
    let p : ℕ := (F.filter fun i : Fin m => i.val < 2 * k - 2).card
    have hF_split : p + (if hIdx ∈ F then 1 else 0) + (if gIdx ∈ F then 1 else 0) +
        (if fIdx ∈ F then 1 else 0) = k := by
      have hunion : F = (F.filter fun i : Fin m => i.val < 2 * k - 2) ∪
          (F.filter fun i : Fin m => i = hIdx) ∪
          (F.filter fun i : Fin m => i = gIdx) ∪
          (F.filter fun i : Fin m => i = fIdx) := by
        ext i; simp only [mem_union, mem_filter]
        constructor
        · intro hiF
          have hil : i.val < 2 * k + 1 := hm ▸ i.isLt
          by_cases h1 : i.val < 2 * k - 2
          · exact Or.inl (Or.inl (Or.inl ⟨hiF, h1⟩))
          · by_cases h2 : i.val = 2 * k - 2
            · exact Or.inl (Or.inl (Or.inr ⟨hiF, Fin.ext h2⟩))
            · by_cases h3 : i.val = 2 * k - 1
              · exact Or.inl (Or.inr ⟨hiF, Fin.ext h3⟩)
              · exact Or.inr ⟨hiF, Fin.ext (show i.val = 2 * k by omega)⟩
        · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hcard_f : ∀ z : Fin m, (F.filter fun i => i = z).card = if z ∈ F then 1 else 0 := by
        intro z
        by_cases hz : z ∈ F
        · simp only [hz, ↓reduceIte]
          have : F.filter (fun i => i = z) = {z} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hz, h⟩⟩
          rw [this, card_singleton]
        · simp only [hz, ↓reduceIte]
          have : F.filter (fun i => i = z) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            exact fun hi h => hz (h ▸ hi)
          rw [this, card_empty]
      have hd1 : Disjoint (F.filter fun i : Fin m => i.val < 2 * k - 2)
          (F.filter fun i : Fin m => i = hIdx) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := congrArg Fin.val (mem_filter.1 h2).2
        have := (mem_filter.1 h1).2; dsimp [hIdx] at *; omega
      have hd2 : Disjoint ((F.filter fun i : Fin m => i.val < 2 * k - 2) ∪
          (F.filter fun i : Fin m => i = hIdx)) (F.filter fun i : Fin m => i = gIdx) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have hg := congrArg Fin.val (mem_filter.1 h2).2
        rcases mem_union.1 h1 with ha | hb
        · have := (mem_filter.1 ha).2; dsimp [gIdx] at *; omega
        · have := congrArg Fin.val (mem_filter.1 hb).2; dsimp [hIdx, gIdx] at *; omega
      have hd3 : Disjoint (((F.filter fun i : Fin m => i.val < 2 * k - 2) ∪
          (F.filter fun i : Fin m => i = hIdx)) ∪ (F.filter fun i : Fin m => i = gIdx))
          (F.filter fun i : Fin m => i = fIdx) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have hf := congrArg Fin.val (mem_filter.1 h2).2
        rcases mem_union.1 h1 with h12 | hc
        · rcases mem_union.1 h12 with ha | hb
          · have := (mem_filter.1 ha).2; dsimp [fIdx] at *; omega
          · have := congrArg Fin.val (mem_filter.1 hb).2; dsimp [hIdx, fIdx] at *; omega
        · have := congrArg Fin.val (mem_filter.1 hc).2; dsimp [gIdx, fIdx] at *; omega
      have htot := congrArg Finset.card hunion
      rw [hFk, card_union_of_disjoint hd3, card_union_of_disjoint hd2,
        card_union_of_disjoint hd1, hcard_f, hcard_f, hcard_f] at htot
      exact htot.symm
    have hsum_eval : (∑ i : Fin m, ∑ j : Fin m,
          if i < j then w i j * sortedPerimSign F ∅ i j else 0) =
        (if hIdx ∈ F then 2 * (p : ℝ) - (2 * (k : ℝ) - 2) else (p : ℝ)) +
        (if hIdx ∈ F then (k : ℝ) else if gIdx ∈ F then -(k : ℝ) else 0) +
        (if gIdx ∈ F then (2 : ℝ) else if fIdx ∈ F then -2 else 0) := by
      have hrow : ∀ i : Fin m, (∑ j : Fin m, if i < j then w i j * sortedPerimSign F ∅ i j else 0) =
          (if i.val < 2 * k - 2 then sortedPerimSign F ∅ i hIdx else 0) +
          (if i = hIdx then (k : ℝ) * sortedPerimSign F ∅ hIdx gIdx else 0) +
          (if i = gIdx then 2 * sortedPerimSign F ∅ gIdx fIdx else 0) := by
        intro i
        by_cases h1 : i.val < 2 * k - 2
        · have hne_h : i ≠ hIdx := fun h => by
            have := congrArg Fin.val h; dsimp [hIdx] at this; omega
          have hne_g : i ≠ gIdx := fun h => by
            have := congrArg Fin.val h; dsimp [gIdx] at this; omega
          simp only [h1, hne_h, hne_g, ↓reduceIte, add_zero]
          rw [Finset.sum_eq_single hIdx]
          · have hij : i < hIdx := Fin.lt_def.2 (show i.val < 2 * k - 2 from h1)
            simp [w, h1, hij]
          · intro j _ hne; simp [w, hne, hne_h, hne_g]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · by_cases h2 : i = hIdx
          · have hne_g : hIdx ≠ gIdx := fun h => by
              have := congrArg Fin.val h; dsimp [hIdx, gIdx] at this; omega
            simp only [h1, ↓reduceIte]
            subst h2
            simp only [hne_g, ↓reduceIte, zero_add, add_zero]
            rw [Finset.sum_eq_single gIdx]
            · have hij : hIdx < gIdx := Fin.lt_def.2 (show 2 * k - 2 < 2 * k - 1 by omega)
              simp [w, hIdx, hij]
            · intro j _ hne
              simp [w, hIdx, hne, hne_g]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · by_cases h3 : i = gIdx
            · have hne_gh : gIdx ≠ hIdx := fun h => by
                have := congrArg Fin.val h; dsimp [gIdx, hIdx] at this; omega
              simp only [h1, h2, ↓reduceIte]
              subst h3
              simp only [↓reduceIte, zero_add]
              rw [Finset.sum_eq_single fIdx]
              · have hij : gIdx < fIdx := Fin.lt_def.2 (show 2 * k - 1 < 2 * k by omega)
                have hnot1 : ¬ (2 * k - 1 < 2 * k - 2) := by omega
                simp [w, gIdx, hij, hnot1, hne_gh]
              · intro j _ hne
                have hnot1 : ¬ (2 * k - 1 < 2 * k - 2) := by omega
                simp [w, gIdx, hne, hnot1, hne_gh]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            · simp only [h1, h2, h3, ↓reduceIte, zero_add]
              refine Finset.sum_eq_zero fun j _ => ?_
              simp [w, h1, h2, h3]
      rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsign0]
      have hstar : (∑ i : Fin m, if i.val < 2 * k - 2 then
            (if i ∈ F then (1 : ℝ) else if hIdx ∈ F then -1 else 0) else 0) =
          if hIdx ∈ F then 2 * (p : ℝ) - (2 * (k : ℝ) - 2) else (p : ℝ) := by
        have hcnt_lt :
            (Finset.univ.filter fun i : Fin m => i.val < 2 * k - 2).card = 2 * k - 2 := by
          have heq : Finset.univ.filter (fun i : Fin m => i.val < 2 * k - 2) =
              (Finset.range (2 * k - 2)).attach.image fun a =>
                ⟨a.1, lt_of_lt_of_le (Finset.mem_range.1 a.2) (by omega)⟩ := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
              mem_range, true_and]
            exact ⟨fun hi => ⟨i.1, hi, Fin.ext rfl⟩,
                   fun ⟨a, ha, hia⟩ => by have : a = i.1 := congrArg Fin.val hia; omega⟩
          rw [heq, card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        have hp_eq : (∑ i : Fin m, if i.val < 2 * k - 2 ∧ i ∈ F then (1 : ℝ) else 0) = (p : ℝ) := by
          rw [Finset.sum_boole]
          exact_mod_cast congrArg Finset.card (show (Finset.univ.filter fun i : Fin m =>
            i.val < 2 * k - 2 ∧ i ∈ F) = F.filter fun i : Fin m => i.val < 2 * k - 2 by
              ext i; simp [and_comm])
        by_cases hh : hIdx ∈ F
        · rw [ite_eq_left hh]
          have hrew : ∀ i : Fin m, (if i.val < 2 * k - 2 then
                (if i ∈ F then (1 : ℝ) else -1) else 0) =
              2 * (if i.val < 2 * k - 2 ∧ i ∈ F then (1 : ℝ) else 0) -
              (if i.val < 2 * k - 2 then (1 : ℝ) else 0) := by
            intro i; by_cases h1 : i.val < 2 * k - 2 <;> by_cases h2 : i ∈ F <;> simp [h1, h2]
            ring
          simp only [hh, ↓reduceIte]
          rw [Finset.sum_congr rfl fun i _ => hrew i, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hp_eq, Finset.sum_boole, hcnt_lt]
          rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; ring
        · simp only [hh, ↓reduceIte]
          have hrew : ∀ i : Fin m, (if i.val < 2 * k - 2 then
                (if i ∈ F then (1 : ℝ) else 0) else 0) =
              if i.val < 2 * k - 2 ∧ i ∈ F then (1 : ℝ) else 0 := by
            intro i; by_cases h1 : i.val < 2 * k - 2 <;> by_cases h2 : i ∈ F <;> simp [h1, h2]
          rw [Finset.sum_congr rfl fun i _ => hrew i, hp_eq]
      rw [hstar]
      congr 1
      · by_cases hh : hIdx ∈ F <;> by_cases hg : gIdx ∈ F <;> simp [hh, hg]
      · by_cases hg : gIdx ∈ F <;> by_cases hf : fIdx ∈ F <;> simp [hg, hf]
    rw [hsum_eval]
    have hF_real : (p : ℝ) + (if hIdx ∈ F then 1 else 0) + (if gIdx ∈ F then 1 else 0) +
        (if fIdx ∈ F then 1 else 0) = k := by exact_mod_cast hF_split
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hp_real : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    by_cases hh : hIdx ∈ F <;> by_cases hg : gIdx ∈ F <;> by_cases hf : fIdx ∈ F <;>
      simp only [hh, hg, hf, ↓reduceIte] at hF_real ⊢ <;> linarith
  have hmain := weighted_perimeter_balance hS hScaps (by omega) w hw_nonneg hW_pos hscore
  have hbase := baseline_prob_ge_pow hS hScaps (by omega)
  simp only [Nat.add_zero] at hbase
  obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := hmain
  have hmargin : 1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ k) ≤ 1 / 3 + prob (IsBaseline S) / 6 := by
    have hdiv : 1 / (6 * (Fintype.card α : ℝ) ^ k) = (1 / (Fintype.card α : ℝ) ^ k) / 6 := by ring
    linarith
  exact ⟨x, hST hx, y, hST hy, hne, hmargin.trans h1, hmargin.trans h2⟩

/-- Dual one-sided upper theorem: `HasSideCaps T 0 k`, `1 ≤ k`, `2k + 1 ≤ T.card`. -/
theorem cap_one_sided_upper_balance {T : Finset α} (hT : IsDesignatedAntichain T) {k : ℕ}
    (hk : 1 ≤ k) (hcaps : HasSideCaps T 0 k) (hsize : 2 * k + 1 ≤ T.card) :
    HasBalanceMargin T (1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ k)) := by
  apply hasBalanceMargin_of_dual
  have hcard : (T.map OrderDual.toDual.toEmbedding).card = T.card := Finset.card_map _
  have h := cap_one_sided_lower_balance (isDesignatedAntichain_dual hT) hk (hasSideCaps_dual hcaps)
    (by omega)
  simpa [Fintype.card_orderDual] using h

/-- Concrete corollary: one-sided cap-1 triple (`HasSideCaps T 1 0`, `3 ≤ T.card`). -/
theorem cap_one_sided_triple_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 1 0) (hsize : 3 ≤ T.card) :
    HasBalanceMargin T (1 / 3 + 1 / (6 * (Fintype.card α : ℝ))) := by
  simpa using cap_one_sided_lower_balance hT (k := 1) le_rfl hcaps hsize

/-! ### Finite integer weight certificates for `(2, 2)` at `m = 10` and `(2, 1)` at `m = 7` -/

private def intPerimSign {m : ℕ} (F R : List (Fin m)) (i j : Fin m) : ℤ :=
  let a : ℕ := if i ∈ F then 0 else if i ∈ R then 2 else 1
  let b : ℕ := if j ∈ F then 0 else if j ∈ R then 2 else 1
  if a < b ∨ (a = b ∧ a ≠ 1) then 1 else if b < a then -1 else 0

private def W10List : List (Fin 10 × Fin 10 × ℤ) :=
  [(0,1,1),(0,2,1),(1,2,2),(1,3,1),(2,3,1),(2,4,3),(3,4,3),(3,5,1),
   (4,5,5),(4,6,1),(5,6,3),(5,7,3),(6,7,1),(6,8,1),(7,8,2),(7,9,1),(8,9,1)]

private def W7List : List (Fin 7 × Fin 7 × ℤ) :=
  [(0,2,2),(1,2,1),(1,3,2),(2,3,4),(3,4,6),(4,5,4),(5,6,2)]

private def score10 (p q r s : Fin 10) : ℤ :=
  W10List.foldl (fun acc t => acc + t.2.2 * intPerimSign [p, q] [r, s] t.1 t.2.1) 0

private def check10ForP (p : Fin 10) : Bool :=
  (List.finRange 10).all fun q =>
    if p < q then
      (List.finRange 10).all fun r =>
        if r ≠ p ∧ r ≠ q then
          (List.finRange 10).all fun s =>
            if r < s ∧ s ≠ p ∧ s ≠ q then decide (score10 p q r s ≤ 10) else true
        else true
    else true

private theorem check10_0 : check10ForP 0 = true := by decide
private theorem check10_1 : check10ForP 1 = true := by decide
private theorem check10_2 : check10ForP 2 = true := by decide
private theorem check10_3 : check10ForP 3 = true := by decide
private theorem check10_4 : check10ForP 4 = true := by decide
private theorem check10_5 : check10ForP 5 = true := by decide
private theorem check10_6 : check10ForP 6 = true := by decide
private theorem check10_7 : check10ForP 7 = true := by decide
private theorem check10_8 : check10ForP 8 = true := by decide
private theorem check10_9 : check10ForP 9 = true := by decide

private theorem score10_le_ten (p q r s : Fin 10) (hpq : p < q) (hrs : r < s)
    (hpr : r ≠ p) (hqr : r ≠ q) (hps : s ≠ p) (hqs : s ≠ q) :
    score10 p q r s ≤ 10 := by
  have hP : check10ForP p = true := by
    fin_cases p
    · exact check10_0
    · exact check10_1
    · exact check10_2
    · exact check10_3
    · exact check10_4
    · exact check10_5
    · exact check10_6
    · exact check10_7
    · exact check10_8
    · exact check10_9
  have hq := List.all_eq_true.1 hP q (List.mem_finRange q)
  simp only [hpq, ↓reduceIte] at hq
  have hr := List.all_eq_true.1 hq r (List.mem_finRange r)
  rw [ite_eq_left ⟨hpr, hqr⟩] at hr
  have hs := List.all_eq_true.1 hr s (List.mem_finRange s)
  rw [ite_eq_left ⟨hrs, hps, hqs⟩] at hs
  exact of_decide_eq_true hs

private def score7 (p q r : Fin 7) : ℤ :=
  W7List.foldl (fun acc t => acc + t.2.2 * intPerimSign [p, q] [r] t.1 t.2.1) 0

private def check7All : Bool :=
  (List.finRange 7).all fun p =>
    (List.finRange 7).all fun q =>
      if p < q then
        (List.finRange 7).all fun r =>
          if r ≠ p ∧ r ≠ q then decide (score7 p q r ≤ 7) else true
      else true

private theorem check7_ok : check7All = true := by decide

private theorem score7_le_seven (p q r : Fin 7) (hpq : p < q) (hpr : r ≠ p) (hqr : r ≠ q) :
    score7 p q r ≤ 7 := by
  have hp := List.all_eq_true.1 check7_ok p (List.mem_finRange p)
  have hq := List.all_eq_true.1 hp q (List.mem_finRange q)
  simp only [hpq, ↓reduceIte] at hq
  have hr := List.all_eq_true.1 hq r (List.mem_finRange r)
  rw [ite_eq_left ⟨hpr, hqr⟩] at hr
  exact of_decide_eq_true hr

private lemma foldl_add_eq_sum {β : Type*} (l : List β) (g : β → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + g x) init = init + (l.map g).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma weightOfList_sum {m : ℕ} (L : List (Fin m × Fin m × ℤ))
    (hnd : (L.map fun t => (t.1, t.2.1)).Nodup)
    (hlt : ∀ t ∈ L, t.1 < t.2.1) (f : Fin m → Fin m → ℝ) :
    let w : Fin m → Fin m → ℝ := fun i j =>
      ((L.filter fun t => t.1 == i && t.2.1 == j).map fun t => (t.2.2 : ℝ)).sum
    (∑ i : Fin m, ∑ j : Fin m, if i < j then w i j * f i j else 0) =
      (L.map fun t => (t.2.2 : ℝ) * f t.1 t.2.1).sum := by
  classical
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hlt_a : a.1 < a.2.1 := hlt a (List.mem_cons_self ..)
    have hlt_t : ∀ x ∈ t, x.1 < x.2.1 := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have ih' := ih hnd.2 hlt_t
    dsimp only at ih' ⊢
    have hsplit : ∀ i j : Fin m,
        (if i < j then
          (((a :: t).filter fun x => x.1 == i && x.2.1 == j).map fun x => (x.2.2 : ℝ)).sum * f i j
        else 0) =
        (if i = a.1 ∧ j = a.2.1 then (a.2.2 : ℝ) * f a.1 a.2.1 else 0) +
        (if i < j then
          ((t.filter fun x => x.1 == i && x.2.1 == j).map fun x => (x.2.2 : ℝ)).sum * f i j
        else 0) := by
      intro i j
      by_cases hEq : i = a.1 ∧ j = a.2.1
      · rcases hEq with ⟨rfl, rfl⟩
        simp [hlt_a, add_mul]
      · have hbf : (a.1 == i && a.2.1 == j) = false := by
          cases h1 : (a.1 == i) <;> cases h2 : (a.2.1 == j)
          · rfl
          · rfl
          · rfl
          · exfalso; exact hEq ⟨(beq_iff_eq.1 h1).symm, (beq_iff_eq.1 h2).symm⟩
        simp [hbf, hEq]
    simp_rw [hsplit, Finset.sum_add_distrib, ih']
    rw [List.map_cons, List.sum_cons]
    congr 1
    rw [Finset.sum_eq_single a.1]
    · rw [Finset.sum_eq_single a.2.1]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma exists_pair_of_card_two {m : ℕ} {S : Finset (Fin m)} (h : S.card = 2) :
    ∃ p q : Fin m, p < q ∧ S = {p, q} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, rfl⟩
  · exact ⟨b, a, hgt, Finset.pair_comm a b⟩

/-- **Sharp Two-Plus-Two Weighted Perimeter Theorem (`balance-exchangeable-perimeter-sharp.md`)**:
any designated antichain `T` with `HasSideCaps T 2 2` and `|T| ≥ 10` has
`HasBalanceMargin T (1 / 3 + 1 / (6 * n^4))`. -/
theorem cap_two_two_ten_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hsize : 10 ≤ T.card) :
    HasBalanceMargin T (1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ 4)) := by
  classical
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hsize
  have hS : IsDesignatedAntichain S := hT.subset hST
  have hScaps : HasSideCaps S 2 2 := hcaps.subset hT hST
  let e : Fin S.card ≃ Fin 10 := finCongr hScard
  let w : Fin S.card → Fin S.card → ℝ := fun i j =>
    ((W10List.filter fun t => t.1 == e i && t.2.1 == e j).map fun t => (t.2.2 : ℝ)).sum
  have hnd : (W10List.map fun t => (t.1, t.2.1)).Nodup := by decide
  have hlt : ∀ t ∈ W10List, t.1 < t.2.1 := by decide
  have hpos_entries : ∀ t ∈ W10List, (0 : ℤ) ≤ t.2.2 := by decide
  have hw_nonneg : ∀ i j : Fin S.card, i < j → 0 ≤ w i j := by
    intro i j _
    apply List.sum_nonneg
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    exact_mod_cast hpos_entries t (List.mem_filter.1 ht).1
  have hsum_transfer : ∀ (f : Fin S.card → Fin S.card → ℝ),
      (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j * f i j else 0) =
      (W10List.map fun t => (t.2.2 : ℝ) * f (e.symm t.1) (e.symm t.2.1)).sum := by
    intro f
    have h1 : (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j * f i j else 0) =
        ∑ i : Fin 10, ∑ j : Fin 10,
          if i < j then
            ((W10List.filter fun t => t.1 == i && t.2.1 == j).map fun t => (t.2.2 : ℝ)).sum *
              f (e.symm i) (e.symm j)
          else 0 := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hlt_iff : i < j ↔ e i < e j := by rw [Fin.lt_def, Fin.lt_def]; simp [e]
      simp only [w, hlt_iff, Equiv.symm_apply_apply]
    rw [h1]
    exact weightOfList_sum W10List hnd hlt (fun i j => f (e.symm i) (e.symm j))
  have hW_eq : (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j else 0) = 31 := by
    have h1 := hsum_transfer (fun _ _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    have h31 : (W10List.map fun t => t.2.2).sum = 31 := by decide
    have hcast : (W10List.map fun t => (t.2.2 : ℝ)).sum =
        (((W10List.map fun t => t.2.2).sum : ℤ) : ℝ) := by
      have hmap : (W10List.map fun t => (t.2.2 : ℝ)) =
          (W10List.map fun t => t.2.2).map (Int.cast : ℤ → ℝ) := by
        rw [List.map_map]; rfl
      rw [hmap, ← Int.cast_list_sum]
    rw [hcast, h31]; norm_num
  have hscore : ∀ F R : Finset (Fin S.card), Disjoint F R → F.card = 2 → R.card = 2 →
      (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j * sortedPerimSign F R i j else 0) ≤
      (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j else 0) / 3 := by
    intro F R hd hF hR
    rw [hW_eq, hsum_transfer]
    let F' : Finset (Fin 10) := F.map e.toEmbedding
    let R' : Finset (Fin 10) := R.map e.toEmbedding
    obtain ⟨p, q, hpq, hF'⟩ := exists_pair_of_card_two (show F'.card = 2 by simp [F', hF])
    obtain ⟨r, s, hrs, hR'⟩ := exists_pair_of_card_two (show R'.card = 2 by simp [R', hR])
    have hd' : Disjoint F' R' := Finset.disjoint_map e.toEmbedding |>.2 hd
    rw [hF', hR'] at hd'
    have hdisj := Finset.disjoint_left.1 hd'
    have hpr : r ≠ p := fun h => hdisj (show p ∈ ({p, q} : Finset _) by simp) (by simp [h])
    have hqr : r ≠ q := fun h => hdisj (show q ∈ ({p, q} : Finset _) by simp) (by simp [h])
    have hps : s ≠ p := fun h => hdisj (show p ∈ ({p, q} : Finset _) by simp) (by simp [h])
    have hqs : s ≠ q := fun h => hdisj (show q ∈ ({p, q} : Finset _) by simp) (by simp [h])
    have hsign_eq : ∀ i j : Fin 10,
        sortedPerimSign F R (e.symm i) (e.symm j) = (intPerimSign [p, q] [r, s] i j : ℝ) := by
      intro i j
      have hmemF : ∀ x : Fin 10, e.symm x ∈ F ↔ x ∈ ([p, q] : List (Fin 10)) := by
        intro x
        have : e.symm x ∈ F ↔ x ∈ F' := by
          simp only [F', Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun h => ⟨e.symm x, h, e.apply_symm_apply x⟩,
                 fun ⟨y, hy, hyx⟩ => by rwa [← hyx, e.symm_apply_apply]⟩
        rw [this, hF']; simp
      have hmemR : ∀ x : Fin 10, e.symm x ∈ R ↔ x ∈ ([r, s] : List (Fin 10)) := by
        intro x
        have : e.symm x ∈ R ↔ x ∈ R' := by
          simp only [R', Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun h => ⟨e.symm x, h, e.apply_symm_apply x⟩,
                 fun ⟨y, hy, hyx⟩ => by rwa [← hyx, e.symm_apply_apply]⟩
        rw [this, hR']; simp
      dsimp only [sortedPerimSign, intPerimSign, perimLevel]
      simp only [hmemF, hmemR]
      split_ifs <;> norm_num
    have hcast :
        (W10List.map fun t => (t.2.2 : ℝ) * sortedPerimSign F R (e.symm t.1) (e.symm t.2.1)).sum =
        ((score10 p q r s : ℤ) : ℝ) := by
      dsimp only [score10]
      rw [foldl_add_eq_sum, zero_add]
      have hmap :
          (W10List.map fun t => (t.2.2 : ℝ) * sortedPerimSign F R (e.symm t.1) (e.symm t.2.1)) =
          (W10List.map fun t => t.2.2 * intPerimSign [p, q] [r, s] t.1 t.2.1).map
            (Int.cast : ℤ → ℝ) := by
        rw [List.map_map]
        refine List.map_congr_left fun t _ => ?_
        simp [hsign_eq]
      rw [hmap]; simp
    rw [hcast]
    have hle10 : (score10 p q r s : ℝ) ≤ 10 := by
      exact_mod_cast score10_le_ten p q r s hpq hrs hpr hqr hps hqs
    linarith
  have hmain := weighted_perimeter_balance hS hScaps (by omega) w hw_nonneg
    (by rw [hW_eq]; norm_num) hscore
  have hbase := baseline_prob_ge_pow hS hScaps (by omega)
  obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := hmain
  have hmargin : 1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ 4) ≤ 1 / 3 + prob (IsBaseline S) / 6 := by
    have hdiv : 1 / (6 * (Fintype.card α : ℝ) ^ 4) = (1 / (Fintype.card α : ℝ) ^ 4) / 6 := by ring
    linarith
  exact ⟨x, hST hx, y, hST hy, hne, hmargin.trans h1, hmargin.trans h2⟩

/-- **Asymmetric Two-Plus-One Weighted Perimeter Theorem**
(`balance-exchangeable-perimeter-sharp.md`):
any designated antichain `T` with `HasSideCaps T 2 1` and `|T| ≥ 7` has
`HasBalanceMargin T (1 / 3 + 1 / (6 * n^3))`. -/
theorem cap_two_one_seven_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 1) (hsize : 7 ≤ T.card) :
    HasBalanceMargin T (1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ 3)) := by
  classical
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hsize
  have hS : IsDesignatedAntichain S := hT.subset hST
  have hScaps : HasSideCaps S 2 1 := hcaps.subset hT hST
  let e : Fin S.card ≃ Fin 7 := finCongr hScard
  let w : Fin S.card → Fin S.card → ℝ := fun i j =>
    ((W7List.filter fun t => t.1 == e i && t.2.1 == e j).map fun t => (t.2.2 : ℝ)).sum
  have hnd : (W7List.map fun t => (t.1, t.2.1)).Nodup := by decide
  have hlt : ∀ t ∈ W7List, t.1 < t.2.1 := by decide
  have hpos_entries : ∀ t ∈ W7List, (0 : ℤ) ≤ t.2.2 := by decide
  have hw_nonneg : ∀ i j : Fin S.card, i < j → 0 ≤ w i j := by
    intro i j _
    apply List.sum_nonneg
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
    exact_mod_cast hpos_entries t (List.mem_filter.1 ht).1
  have hsum_transfer : ∀ (f : Fin S.card → Fin S.card → ℝ),
      (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j * f i j else 0) =
      (W7List.map fun t => (t.2.2 : ℝ) * f (e.symm t.1) (e.symm t.2.1)).sum := by
    intro f
    have h1 : (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j * f i j else 0) =
        ∑ i : Fin 7, ∑ j : Fin 7,
          if i < j then
            ((W7List.filter fun t => t.1 == i && t.2.1 == j).map fun t => (t.2.2 : ℝ)).sum *
              f (e.symm i) (e.symm j)
          else 0 := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hlt_iff : i < j ↔ e i < e j := by rw [Fin.lt_def, Fin.lt_def]; simp [e]
      simp only [w, hlt_iff, Equiv.symm_apply_apply]
    rw [h1]
    exact weightOfList_sum W7List hnd hlt (fun i j => f (e.symm i) (e.symm j))
  have hW_eq : (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j else 0) = 21 := by
    have h1 := hsum_transfer (fun _ _ => 1)
    simp only [mul_one] at h1
    rw [h1]
    have h21 : (W7List.map fun t => t.2.2).sum = 21 := by decide
    have hcast : (W7List.map fun t => (t.2.2 : ℝ)).sum =
        (((W7List.map fun t => t.2.2).sum : ℤ) : ℝ) := by
      have hmap : (W7List.map fun t => (t.2.2 : ℝ)) =
          (W7List.map fun t => t.2.2).map (Int.cast : ℤ → ℝ) := by
        rw [List.map_map]; rfl
      rw [hmap, ← Int.cast_list_sum]
    rw [hcast, h21]; norm_num
  have hscore : ∀ F R : Finset (Fin S.card), Disjoint F R → F.card = 2 → R.card = 1 →
      (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j * sortedPerimSign F R i j else 0) ≤
      (∑ i : Fin S.card, ∑ j : Fin S.card, if i < j then w i j else 0) / 3 := by
    intro F R hd hF hR
    rw [hW_eq, hsum_transfer]
    let F' : Finset (Fin 7) := F.map e.toEmbedding
    let R' : Finset (Fin 7) := R.map e.toEmbedding
    obtain ⟨p, q, hpq, hF'⟩ := exists_pair_of_card_two (show F'.card = 2 by simp [F', hF])
    obtain ⟨r, hR'⟩ := Finset.card_eq_one.1 (show R'.card = 1 by simp [R', hR])
    have hd' : Disjoint F' R' := Finset.disjoint_map e.toEmbedding |>.2 hd
    rw [hF', hR'] at hd'
    have hdisj := Finset.disjoint_left.1 hd'
    have hpr : r ≠ p := fun h => hdisj (show p ∈ ({p, q} : Finset _) by simp) (by simp [h])
    have hqr : r ≠ q := fun h => hdisj (show q ∈ ({p, q} : Finset _) by simp) (by simp [h])
    have hsign_eq : ∀ i j : Fin 7,
        sortedPerimSign F R (e.symm i) (e.symm j) = (intPerimSign [p, q] [r] i j : ℝ) := by
      intro i j
      have hmemF : ∀ x : Fin 7, e.symm x ∈ F ↔ x ∈ ([p, q] : List (Fin 7)) := by
        intro x
        have : e.symm x ∈ F ↔ x ∈ F' := by
          simp only [F', Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun h => ⟨e.symm x, h, e.apply_symm_apply x⟩,
                 fun ⟨y, hy, hyx⟩ => by rwa [← hyx, e.symm_apply_apply]⟩
        rw [this, hF']; simp
      have hmemR : ∀ x : Fin 7, e.symm x ∈ R ↔ x ∈ ([r] : List (Fin 7)) := by
        intro x
        have : e.symm x ∈ R ↔ x ∈ R' := by
          simp only [R', Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun h => ⟨e.symm x, h, e.apply_symm_apply x⟩,
                 fun ⟨y, hy, hyx⟩ => by rwa [← hyx, e.symm_apply_apply]⟩
        rw [this, hR']; simp
      dsimp only [sortedPerimSign, intPerimSign, perimLevel]
      simp only [hmemF, hmemR]
      split_ifs <;> norm_num
    have hcast :
        (W7List.map fun t => (t.2.2 : ℝ) * sortedPerimSign F R (e.symm t.1) (e.symm t.2.1)).sum =
        ((score7 p q r : ℤ) : ℝ) := by
      dsimp only [score7]
      rw [foldl_add_eq_sum, zero_add]
      have hmap :
          (W7List.map fun t => (t.2.2 : ℝ) * sortedPerimSign F R (e.symm t.1) (e.symm t.2.1)) =
          (W7List.map fun t => t.2.2 * intPerimSign [p, q] [r] t.1 t.2.1).map
            (Int.cast : ℤ → ℝ) := by
        rw [List.map_map]
        refine List.map_congr_left fun t _ => ?_
        simp [hsign_eq]
      rw [hmap]; simp
    rw [hcast]
    have hle7 : (score7 p q r : ℝ) ≤ 7 := by exact_mod_cast score7_le_seven p q r hpq hpr hqr
    linarith
  have hmain := weighted_perimeter_balance hS hScaps (by omega) w hw_nonneg
    (by rw [hW_eq]; norm_num) hscore
  have hbase := baseline_prob_ge_pow hS hScaps (by omega)
  obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := hmain
  have hmargin : 1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ 3) ≤ 1 / 3 + prob (IsBaseline S) / 6 := by
    have hdiv : 1 / (6 * (Fintype.card α : ℝ) ^ 3) = (1 / (Fintype.card α : ℝ) ^ 3) / 6 := by ring
    linarith
  exact ⟨x, hST hx, y, hST hy, hne, hmargin.trans h1, hmargin.trans h2⟩

/-- Dual `(1, 2)` weighted perimeter theorem at `|T| ≥ 7`. -/
theorem cap_one_two_seven_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 1 2) (hsize : 7 ≤ T.card) :
    HasBalanceMargin T (1 / 3 + 1 / (6 * (Fintype.card α : ℝ) ^ 3)) := by
  apply hasBalanceMargin_of_dual
  have hcard : (T.map OrderDual.toDual.toEmbedding).card = T.card := Finset.card_map _
  have h := cap_two_one_seven_balance (isDesignatedAntichain_dual hT) (hasSideCaps_dual hcaps)
    (by omega)
  simpa [Fintype.card_orderDual] using h

end ConcretePerimeterTheorems

section RelaxedSharpness

/-- 16-pattern integer mixture on `9` labels showing `m = 10` is sharp for the abstract
exchangeable-middle relaxation (all canonical biases `≥ 42 / 116 = 21 / 58`, and still `> 1 / 3`
after 5% uniform contamination). -/
def relaxedNineMixture : List (Fin 9 × Fin 9 × Fin 9 × Fin 9 × ℤ) :=
  [(0,1,4,5,8),(0,1,5,6,14),(0,1,6,7,12),(0,1,7,8,6),
   (0,2,7,8,13),(0,6,4,5,5),(1,2,6,8,13),(1,2,7,8,2),
   (1,6,4,5,1),(2,3,6,7,3),(2,3,7,8,11),(3,4,2,7,1),
   (3,4,2,8,5),(3,4,7,8,8),(4,5,2,3,7),(5,6,3,4,7)]

theorem relaxed_nine_obstruction :
    (relaxedNineMixture.map fun t => t.2.2.2.2).sum = 116 ∧
    (relaxedNineMixture.all fun (p, q, r, s, z) =>
      decide (p < q ∧ r < s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ 0 < z)) = true ∧
    (∀ i j : Fin 9, i < j →
      42 ≤ (relaxedNineMixture.map fun (p, q, r, s, z) =>
        z * intPerimSign [p, q] [r, s] i j).sum) ∧
    (∃ i j : Fin 9, i < j ∧
      (relaxedNineMixture.map fun (p, q, r, s, z) =>
        z * intPerimSign [p, q] [r, s] i j).sum = 42) ∧
    (1 : ℚ) / 3 < (19 / 20 : ℚ) * (42 / 116) := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num⟩

/-- Arithmetic for the one-sided relaxed threshold. The extremal mixture and dual
bound are proved in `RelaxedFront`. -/
theorem relaxed_one_sided_sharp (k : ℤ) (hk : 2 ≤ k) :
    (2 * k - 2) + k = 3 * k - 2 ∧ k ≤ 2 * k - 2 ∧
    (2 * k - 2) + (2 - k) = k ∧ (3 * k - 2 : ℚ) < 3 * k := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have : (2 : ℚ) ≤ k := by exact_mod_cast hk
  linarith

/-- The 24 words on a four-element antichain, in lexicographic order. -/
def fourTiltWords : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
   (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
   (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
   (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]

/-- The weight depends only on the first and last letters, numbered from zero. -/
def fourTiltWeight (a d : Fin 4) : ℕ :=
  if a = 0 ∧ d = 3 then 49 else
  if (a = 0 ∧ d = 2) ∨ (a = 1 ∧ d = 3) then 25 else 1

/-- Weighted number of words in which i precedes j. -/
def fourTiltBefore (i j : Fin 4) : ℕ :=
  (fourTiltWords.map fun (a,b,c,d) =>
    if [a,b,c,d].idxOf i < [a,b,c,d].idxOf j then fourTiltWeight a d else 0).sum

/-- Sharpness for two-endpoint tilts. Verify the whole sample space, the normalizing
constant and all six comparisons directly from the positive endpoint weights. -/
theorem abstract_four_twin_tilt_obstruction :
    fourTiltWords.Nodup ∧
    (∀ a b c d : Fin 4, (a,b,c,d) ∈ fourTiltWords ↔ [a,b,c,d].Nodup) ∧
    (∀ a d, 0 < fourTiltWeight a d) ∧
    (fourTiltWords.map fun (a,_,_,d) => fourTiltWeight a d).sum = 216 ∧
    ([(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)].map
      fun p => fourTiltBefore p.1 p.2) = [156, 180, 204, 156, 180, 156] ∧
    ∀ i j : Fin 4, i < j → 2 * 216 < 3 * fourTiltBefore i j := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end RelaxedSharpness

end DesignatedAntichainBalance
