import MathProofs.FranklHeightSix.Band.ExceptionalPair
import MathProofs.FranklHeightSix.Band.OneOne.Scalar

/-!
# Size bands: the case `(p, q) = (1, 1)` (`s4/ONE-EXCEPTION.md`, `s5/S5-ONE-EXCEPTION.md`, `q = 1`)

Here `|F| = 4n + 2k`, `N11 = n`, `N10 = n + k`, `N01 = n + k - 1` and `N00 = n + 1`, and the
members containing both coordinates are the staircase and one more member `E`, which misses a set
`B` of `b ≥ 3` points (`OneOne`). The facts that do not depend on the cell sizes are in
`Band/ExceptionalPair.lean`. Write `R = n + k - 1`, `T00 = ⋃ F00` for the top of `F00` (a member
of `F00`), `o = |E ∩ T00|`, `h0 = |T00 \ E|`, and `u`, `v`, `d` for the members of `F10`, `F01`,
`F00` inside `E`.

* **The first trim** (`OneOne.avg_one`): `F10` without `C_y`, and `F01`, have `R` members each,
  and `f00(z) + R ≤ 1 + [z ∉ E] + a_z + b_z` on `T00` (`OneOne.point`). Averaging over `T00`
  gives `R W_t + 2u'v ≤ u'v h0 + 2R² + R(o + 2h0)`, with `u'` the members of `F10` other than `C_y`
  inside `E`.
* **A member of `F10` inside `E`** (`OneOne.exists_inside`): otherwise `u' = 0`, and Vaughan's
  weight bound `12n + o + h0 ≤ 3W_t` fails for `n ≥ 13` and `k ≤ 4`.
* **The second trim** (`OneOne.avg_two`, "A second trimming test for q=1" in
  `s4/ONE-EXCEPTION.md`): delete also `C_x` from `F01` and a member `A` of `F10` inside `E`,
  leaving `R - 1` members each, with rectangle sides `u - 1` and `v`; on `T00` only `A` can remove a
  miss count (`OneOne.point_two`). Averaging over `T00` and over `E ∩ T00` gives
  `(R - 1)W_t + 2(u - 1)v ≤ h0(u - 1)v + 2(R - 1)² + (R - 1)(o + 2h0)` and
  `(R - 1)W + 2(u - 1)v ≤ 2(R - 1)² + (R - 1)o`. The dossier averages over the same sets, but
  where these have `h0` and `o` it has `b` and a support bound `P`: the points of `E ∩ T00` missing
  `A` lie in the union of the complements of the rows on `A`'s side, which is disjoint from the
  other side's. Here `o` also counts towards `W` (`LargeCross.wout_ge_top`), so it cancels and
  no support bound is needed.
* **Quotas** (`OneOne.quota`): projection with `|F10 \ R10| = R + 1 - u` and `|F01 \ R01| = R - v`
  makes each member of `F00` not inside `E` meet `E` once if `2(u + v) > 2R + 1`, and twice if
  `6(u + v) > 7R + 4`.

`OneOne.bounds_of_inside` collects these facts, with the height of `D00`, incidence, traces and the
split of `Band/ExceptionalPair.lean`, as `OneOneBounds`, which `one_one_case_absurd` refutes for
`n ≥ 13` and `k = 3, 4`. If `E` misses at most two points, the first trim and the top weight close
the case (`BandPair.one_one_small`). `CriticalPair.card_add_le_of_le` combines the two: a critical
pair of the band `k = 3, 4` on `n ≥ 13` points with `N11 ≤ n` has `N11 + N00 ≤ 2n`, given at most
two three-element members through each point.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

/-- `∑_V (1 + [z ∉ E]) = |V| + |V \ E|`. -/
theorem sum_one_add_ite (V E : Finset α) :
    ∑ z ∈ V, (1 + if z ∈ E then 0 else 1) = V.card + (V \ E).card := by
  rw [sum_add_distrib, sum_ite, sum_const_zero, zero_add, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, sdiff_eq_filter]

/-- The frequencies in `F00` vanish off its top `T00 = ⋃ F00`. -/
theorem sum_freq_top {x y : α} : ∑ z ∈ ground F₀₀, freq F₀₀ z = ∑ z ∈ ground F, freq F₀₀ z :=
  sum_subset ground_cell00_subset fun _ _ hz =>
    Nat.eq_zero_of_not_pos fun hpos => hz (freq_pos_mem_ground hpos)

/-- The frequencies in `F00` vanish off its top `T00 = ⋃ F00`, on `E`. -/
theorem sum_freq_top_inter {x y : α} (E : Finset α) :
    ∑ z ∈ E ∩ ground F₀₀, freq F₀₀ z = ∑ z ∈ E, freq F₀₀ z :=
  sum_subset inter_subset_left fun _ hzE hz =>
    Nat.eq_zero_of_not_pos fun hpos => hz (mem_inter.2 ⟨hzE, freq_pos_mem_ground hpos⟩)

/-- The case `(p, q) = (1, 1)` of the band `|F| = 4n + 2k`: `N10 = n + k`, `N01 = n + k - 1`,
`N00 = n + 1`, and the members containing both coordinates are the staircase and one more member
`E`, which misses at least three points. -/
structure OneOne (F : Finset (Finset α)) (x y : α) (E : Finset α) (k : ℕ) : Prop
    extends ExceptionalPair F x y E k where
  c10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k
  c01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card + 1 = (ground F).card + k
  c00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card + 1

namespace OneOne

variable {x y : α} {E : Finset α} {k : ℕ}

/-! ### The two trims -/

/-- **The first trim** at a point of a member avoiding `x` and `y`:
`f00(z) + R ≤ 1 + [z ∉ E] + a_z + b_z`, with `a_z` counted in `F10` without `C_y` and `b_z` in
`F01`, of `R = n + k - 1` members each. -/
theorem point (he : OneOne F x y E k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) {z : α} (hz : 0 < freq F₀₀ z) :
    freq F₀₀ z + R ≤
      (1 + if z ∈ E then 0 else 1) + ((P₁₀).filter (z ∉ ·)).card + ((F₀₁).filter (z ∉ ·)).card := by
  have hzg : z ∈ ground F := avoidTop_subset_ground x (mem_avoidTop_of_freq_pos hz).1
  rw [trim_cell10 hz]
  have h1 := he.point_cells hF hzg
  rw [he.c10] at h1
  have h2 := he.c01
  split_ifs at h1 ⊢ <;> omega

/-- **The second trim**: deleting also `C_x` from `F01` and a member `A` from `F10` without `C_y`
leaves `R - 1 = n + k - 2` members each, and only `A` can remove a miss count:
`f00(z) + R - 1 ≤ 1 + [z ∉ E] + a_z + b_z`. -/
theorem point_two (he : OneOne F x y E k) (hF : IsMinimum h F) {R' : ℕ}
    (hR : R' + 2 = (ground F).card + k) (A : Finset α) {z : α} (hz : 0 < freq F₀₀ z) :
    freq F₀₀ z + R' ≤ (1 + if z ∈ E then 0 else 1) + (((P₁₀).erase A).filter (z ∉ ·)).card +
      ((P₀₁).filter (z ∉ ·)).card := by
  have h1 := he.point hF (R := R' + 1) (by omega) hz
  rw [← trim_cell01 hz] at h1
  have h2 : ((P₁₀).filter (z ∉ ·)).card ≤ (((P₁₀).erase A).filter (z ∉ ·)).card + 1 := by
    refine (card_le_card fun B hB => ?_).trans (card_insert_le A _)
    obtain ⟨hBP, hzB⟩ := mem_filter.1 hB
    by_cases hBA : B = A
    · rw [hBA]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.2 ⟨mem_erase.2 ⟨hBA, hBP⟩, hzB⟩)
  split_ifs at h1 ⊢ <;> omega

theorem card_P10 (he : OneOne F x y E k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) : (P₁₀).card = R := by
  have := card_erase_add_one (he.toBandPair.cy_mem hF); rw [he.c10] at this; omega

theorem card_F01 (he : OneOne F x y E k) {R : ℕ} (hR : R + 1 = (ground F).card + k) :
    (F₀₁).card = R := by
  have := he.c01; omega

theorem card_P01 (he : OneOne F x y E k) (hF : IsMinimum h F) {R' : ℕ}
    (hR : R' + 2 = (ground F).card + k) : (P₀₁).card = R' := by
  have := card_erase_add_one (he.toBandPair.cx_mem hF); have := he.c01; omega

/-- **The first trim, averaged over `T00`**: with `u'` the members of `F10` other than `C_y` inside
`E`, `R W_t + 2u'v ≤ u'v |T00 \ E| + 2R² + R(|T00| + |T00 \ E|)`. -/
theorem avg_one (he : OneOne F x y E k) (hF : IsMinimum 6 F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) :
    R * ∑ z ∈ ground F, freq F₀₀ z + ((P₁₀).filter (fun A => A ⊆ E)).card * (R₀₁).card * 2 ≤
      ((P₁₀).filter (fun A => A ⊆ E)).card * (R₀₁).card * (ground F₀₀ \ E).card + R * R * 2 +
        R * ((ground F₀₀).card + (ground F₀₀ \ E).card) := by
  have h1 := (he.toLargeCross hF).avg_le (erase_subset _ _) subset_rfl (he.card_P10 hF hR)
    (he.card_F01 hR)
    (V := ground F₀₀) ground_cell00_subset (fun z => 1 + if z ∈ E then 0 else 1)
    fun z _ hz => he.point hF hR hz
  rwa [sum_freq_top, sum_one_add_ite] at h1

/-- **The second trim, averaged** over `T00` and over `E ∩ T00`, for a member `X₀` of `F10` other
than `C_y`: with `u''`, `v''` the members of the trimmed cells inside `E`,
`(R - 1) W_t + 2u''v'' ≤ u''v'' |T00 \ E| + 2(R - 1)² + (R - 1)(|T00| + |T00 \ E|)` and
`(R - 1) W + 2u''v'' ≤ 2(R - 1)² + (R - 1)|E ∩ T00|`. -/
theorem avg_two (he : OneOne F x y E k) (hF : IsMinimum 6 F) {X₀ : Finset α} (hX₀ : X₀ ∈ P₁₀)
    {R' : ℕ} (hR : R' + 2 = (ground F).card + k) :
    R' * ∑ z ∈ ground F, freq F₀₀ z +
        (((P₁₀).erase X₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card *
          2 ≤
      (((P₁₀).erase X₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card *
          (ground F₀₀ \ E).card + R' * R' * 2 +
        R' * ((ground F₀₀).card + (ground F₀₀ \ E).card) ∧
    R' * ∑ z ∈ E, freq F₀₀ z +
        (((P₁₀).erase X₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card *
          2 ≤
      R' * R' * 2 + R' * (E ∩ ground F₀₀).card := by
  have hPc : ((P₁₀).erase X₀).card = R' := by
    rw [card_erase_of_mem hX₀, he.card_P10 hF (R := R' + 1) (by omega), Nat.add_sub_cancel]
  have hP : (P₁₀).erase X₀ ⊆ F₁₀ := (erase_subset _ _).trans (erase_subset _ _)
  have hc := he.toLargeCross hF
  have h1 := hc.avg_le hP (erase_subset _ _) hPc (he.card_P01 hF hR) (V := ground F₀₀)
    ground_cell00_subset (fun z => 1 + if z ∈ E then 0 else 1)
    fun z _ hz => he.point_two hF hR X₀ hz
  have h2 := hc.avg_le hP (erase_subset _ _) hPc (he.card_P01 hF hR)
    (V := E ∩ ground F₀₀) (inter_subset_left.trans he.E_subset)
    (fun z => 1 + if z ∈ E then 0 else 1)
    fun z _ hz => he.point_two hF hR X₀ hz
  rw [sum_freq_top, sum_one_add_ite] at h1
  rw [sum_freq_top_inter, sum_one_add_ite, sdiff_eq_empty_iff_subset.2 inter_subset_left,
    card_empty, mul_zero, zero_add, add_zero] at h2
  exact ⟨h1, h2⟩

/-- **A member of `F10` inside `E`**, for `k ≤ 4` on `n ≥ 13` points with at most two
three-element members through each point: otherwise the first trim gives
`W_t ≤ 2R + |T00| + |T00 \ E|`, below Vaughan's weight bound `3W_t ≥ 12n + |T00|`. -/
theorem exists_inside (he : OneOne F x y E k) (hF : IsMinimum 6 F) (hk : k ≤ 4)
    (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) : ∃ X₀ ∈ F₁₀, X₀ ⊆ E := by
  by_contra hno
  have h1 := he.avg_one hF (R := (ground F).card + k - 1) (by omega)
  have h0 : ((P₁₀).filter (fun A => A ⊆ E)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro X hX hXE
    exact hno ⟨X, mem_of_mem_erase hX, hXE⟩
  simp only [h0, zero_mul, add_zero, zero_add] at h1
  have hle : ∑ z ∈ ground F, freq F₀₀ z ≤
      2 * ((ground F).card + k - 1) + ((ground F₀₀).card + (ground F₀₀ \ E).card) := by
    refine Nat.le_of_mul_le_mul_left (c := (ground F).card + k - 1) ?_ (by omega)
    linarith
  have hV := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [he.c00]; omega)
  rw [he.c00] at hV
  have hm := card_ground_cell00_add_two_le he.x_mem he.y_mem he.ne
  have hh := card_le_card (sdiff_subset (s := ground F₀₀) (t := E))
  omega

/-! ### Quotas -/

/-- **Quotas.** A member `G ∈ F00` with `G ⊄ E` meets `E` if `2(u + v) > 2R + 1`, and meets it
twice if `6(u + v) > 7R + 4`, for `R = n + k - 1`. -/
theorem quota (he : OneOne F x y E k) (hF : IsMinimum 6 F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) {G : Finset α} (hG : G ∈ F₀₀) (hGE : ¬ G ⊆ E) :
    (2 * R + 1 < 2 * ((R₁₀).card + (R₀₁).card) → 1 ≤ (E ∩ G).card) ∧
      (7 * R + 4 < 6 * ((R₁₀).card + (R₀₁).card) → 2 ≤ (E ∩ G).card) := by
  obtain ⟨g₁, g₂, hg, h1, h2⟩ := (he.toLargeCross hF).proj hF hG hGE
  have c1 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have c2 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  rw [he.c10] at c1
  have c01 := he.c01
  rw [show ((F₁₀).filter (fun A => ¬ A ⊆ E)).card = R + 1 - (R₁₀).card by omega] at h1
  rw [show ((F₀₁).filter (fun A => ¬ A ⊆ E)).card = R - (R₀₁).card by omega] at h2
  constructor
  · intro hlt
    by_contra h0
    obtain rfl : g₁ = 0 := by omega
    obtain rfl : g₂ = 0 := by omega
    have := proj_quota_zero h1 h2
    omega
  · intro hlt
    by_contra h0
    have := proj_quota_one h1 h2 (by omega)
    omega

/-! ### The scalar facts -/

/-- **The case `(1, 1)` in integers**, given a member `X₀ ∈ F10` inside `E` and at most two
three-element members through each point: the structural lemmas give the facts `OneOneBounds` with
`R = n + k - 1`, for the top `T00` of `F00`, the trace `W` of `F00` on `E`, its total size `W_t`
and the number `T` of members of `F10 ∪ F01 ∪ F00` not inside `E`. -/
theorem bounds_of_inside (he : OneOne F x y E k) (hF : IsMinimum 6 F)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) {X₀ : Finset α}
    (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) {R : ℕ} (hR : R + 1 = (ground F).card + k) :
    OneOneBounds (ground F).card R (ground F \ E).card (D₀₀).card (R₁₀).card (R₀₁).card
      (E ∩ ground F₀₀).card (ground F₀₀ \ E).card (∑ G ∈ D₀₀, G.card) (∑ z ∈ E, freq F₀₀ z)
      (∑ z ∈ ground F, freq F₀₀ z)
      (((F₁₀).filter (fun G => ¬ G ⊆ E)).card + ((F₀₁).filter (fun G => ¬ G ⊆ E)).card +
        ((F₀₀).filter (fun G => ¬ G ⊆ E)).card) := by
  have h8 := he.eight_le
  have hb3 := he.three_le
  -- `D00` has height two, so `d ≤ n - b - 1`, and `C_y, C_x ⊄ E`
  have hc := he.toLargeCross hF
  have hh := hc.heightLE_D00_two hF hX₀ hX₀E
  have hd := hc.card_D00_le hF hh
  have hsq := sq_le_sum_card_of_heightLE_two (LargeCross.unionClosed_D00 hF) hh
  have hlt : (D₀₀).card < (F₀₀).card := by rw [he.c00]; omega
  have e1 := LargeCross.filter_P10 (x := x) (LargeCross.not_cy_subset_of_lt hlt)
  have e2 := LargeCross.filter_P01 (y := y) (LargeCross.not_cx_subset_of_lt hlt)
  -- the cells split by `E`
  have c1 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have c2 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have c3 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  rw [he.c10] at c1
  rw [he.c00] at c3
  have c01 := he.c01
  -- the top `T00` is a member of `F00` not inside `E`
  have hT : ground F₀₀ ∈ F₀₀ :=
    hF.unionClosed_cell00.ground_mem (card_pos.1 (by rw [he.c00]; omega))
  have hTE : ¬ ground F₀₀ ⊆ E := by
    intro hsub
    have heq : D₀₀ = F₀₀ := filter_true_of_mem fun G hG => (subset_ground hG).trans hsub
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hm := card_sdiff_add_card_inter (ground F₀₀) E
  rw [inter_comm] at hm
  -- the two trims
  have hs1 := he.avg_one hF hR
  rw [e1, ← hm] at hs1
  have hX₀P : X₀ ∈ P₁₀ := mem_erase.2 ⟨fun e => LargeCross.not_cy_subset_of_lt hlt
    (e ▸ hX₀E), hX₀⟩
  have e3 : (((P₁₀).erase X₀).filter (fun A => A ⊆ E)).card = (R₁₀).card - 1 := by
    rw [filter_erase (p := fun A => A ⊆ E) X₀ P₁₀, e1,
      card_erase_of_mem (mem_filter.2 ⟨hX₀, hX₀E⟩)]
  obtain ⟨hs2, hs3⟩ := he.avg_two hF hX₀P (R' := R - 1) (by omega)
  rw [e3, e2, ← hm] at hs2
  rw [e3, e2] at hs3
  -- Vaughan's weight bound
  have hV := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [he.c00]; omega)
  rw [he.c00] at hV
  -- principal complements and incidence
  have hinc := he.incidence_total hF (he.principal_le_two hF hX₀ hX₀E)
  have hR3 : (ground F).card + 2 + k = R + 3 := by omega
  rw [hR3] at hinc
  -- the trace of `F00` on `E`: `D00`, the top and the quotas
  have hw : ∀ c, (∀ G ∈ F₀₀, ¬ G ⊆ E → G ≠ ground F₀₀ → c ≤ (E ∩ G).card) →
      ∑ G ∈ D₀₀, G.card + (E ∩ ground F₀₀).card + c * ((ground F).card - (D₀₀).card) ≤
        ∑ z ∈ E, freq F₀₀ z := by
    intro c hcq
    have := LargeCross.wout_ge_top hT hTE hcq
    rwa [show ((F₀₀).filter (fun G => ¬ G ⊆ E)).card - 1 = (ground F).card - (D₀₀).card by
      omega] at this
  have hw0 := hw 0 fun _ _ _ _ => Nat.zero_le _
  have hwd := card_nsmul_le_sum D₀₀ (fun G => G.card) 3 fun G hG =>
    hF.counterexample.three_le_card (mem_filter.1 (mem_filter.1 hG).1).1
  rw [smul_eq_mul] at hwd
  -- `T00` avoids `x` and `y`, and its points outside `E` lie outside `E`
  have ho : (E ∩ ground F₀₀).card + (ground F \ E).card + 2 ≤ (ground F).card := by
    have hsub : E ∩ ground F₀₀ ⊆ (E.erase x).erase y := by
      intro z hz
      obtain ⟨hzE, hzT⟩ := mem_inter.1 hz
      obtain ⟨A, hA, hzA⟩ := mem_ground.1 hzT
      obtain ⟨-, hxA, hyA⟩ := mem_filter.1 hA
      exact mem_erase.2 ⟨fun e => hyA (e ▸ hzA), mem_erase.2 ⟨fun e => hxA (e ▸ hzA), hzE⟩⟩
    have h2 := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨he.ne.symm, he.y_mem_E⟩),
      card_erase_of_mem he.x_mem_E] at h2
    have := he.card_E
    have := he.two_le_card_E
    omega
  have hh0 : (ground F₀₀ \ E).card ≤ (ground F \ E).card :=
    card_le_card (sdiff_subset_sdiff ground_cell00_subset subset_rfl)
  refine ⟨hb3, hd, ho, hh0, card_pos.2 ⟨X₀, mem_filter.2 ⟨hX₀, hX₀E⟩⟩, by omega,
    by linarith, by linarith, hs3, by omega, hsq, by omega, fun hlt' => ?_, fun hlt' => ?_,
    by omega, hinc, ?_⟩
  · have := hw 1 fun G hG hGE _ => (he.quota hF hR hG hGE).1 hlt'
    omega
  · exact hw 2 fun G hG hGE _ => (he.quota hF hR hG hGE).2 hlt'
  · rcases hc.split hF hX₀ hX₀E with h' | h'
    · exact Or.inl h'
    · have h1 := he.incidence_total hF h'
      have h2 := he.trace_weight hF h'
      have h3 := he.trace hF h' (mem_filter.1 hT).1 hTE
      rw [hR3] at h1
      rw [show ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + 1 - (D₀₀).card by
        omega] at h2
      have h4 := card_sdiff_add_card_inter (ground F \ E) (ground F₀₀)
      have h5 : ((ground F \ E) ∩ ground F₀₀).card ≤ (ground F₀₀ \ E).card :=
        card_le_card fun z hz =>
          mem_sdiff.2 ⟨(mem_inter.1 hz).2, (mem_sdiff.1 (mem_inter.1 hz).1).2⟩
      exact Or.inr ⟨h1, h2, by omega⟩

end OneOne

namespace BandPair

variable {x y : α} {k : ℕ}

/-- **The case `(p, q) = (1, 1)` with `E` missing at most two points**: averaging over `F10`
without `C_y`, and `F01`, on the top `T00` gives `W_t ≤ 2(n + k - 1) + |T00| + 2`, as every pair
leaves at most two points uncovered, against the top weight `W_t ≥ 3n + |T00|` when `2k < n`. -/
theorem one_one_small (hp : BandPair F x y k) (hF : IsMinimum 6 F) (hk : 2 * k < (ground F).card)
    {E : Finset α} (hEn : E ∉ stair F x y)
    (hboth : F.filter (fun A => x ∈ A ∧ y ∈ A) = insert E (stair F x y))
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card + 1 = (ground F).card + k)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card + 1)
    (hb : (ground F \ E).card ≤ 2) : False := by
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hx01 : 0 < (F₀₁).card := card_pos.2 ⟨_, hp.cx_mem hF⟩
  have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ (ground F).card + 3 := by
    rw [hboth, card_insert_of_notMem hEn]
    have := hF.card_stair hp.x_mem hp.y_mem hp.ne
    omega
  have hW := avg_bound (V := ground F₀₀) (c := 2) (P := P₁₀) (Q := F₀₁)
    (r := (ground F).card + k - 1) (freq F₀₀) (fun z => 1 + if z ∈ E then 0 else 1)
    (by omega) (by omega) (by omega)
    (fun z _ hpos => by
      rw [trim_cell10 hpos]
      have := hp.point_miss hF (avoidTop_subset_ground x (mem_avoidTop_of_freq_pos hpos).1)
      rw [hboth, freq_insert hEn] at this
      split_ifs at this ⊢ <;> omega)
    (fun X hX Y hY => by
      rcases mem_insert.1 (hboth ▸ union_mem_both hF (mem_of_mem_erase hX) hY) with h' | h'
      · refine le_trans (card_le_card fun z hz => ?_) hb
        obtain ⟨hzT, hz1, hz2⟩ := mem_filter.1 hz
        refine mem_sdiff.2 ⟨ground_cell00_subset hzT, fun hzE => ?_⟩
        rw [← h'] at hzE
        rcases mem_union.1 hzE with h'' | h''
        · exact hz1 h''
        · exact hz2 h''
      · refine le_trans (card_le_card fun z hz => ?_)
          (hp.pair_le_two hF h11 (mem_of_mem_erase hX) h')
        obtain ⟨hzT, hz⟩ := mem_filter.1 hz
        exact mem_filter.2 ⟨ground_cell00_subset hzT, hz⟩)
  rw [sum_one_add_ite] at hW
  have htop := hF.cell00_top_weight (x := x) (y := y) (by omega)
  rw [h00] at htop
  have hTE : (ground F₀₀ \ E).card ≤ (ground F \ E).card :=
    card_le_card (sdiff_subset_sdiff ground_cell00_subset subset_rfl)
  omega

/-- **The case `(p, q) = (1, 1)`** (`s4/ONE-EXCEPTION.md`, `s5/S5-ONE-EXCEPTION.md`, `q = 1`) of
the bands `k = 3, 4` is impossible on `n ≥ 13` points with at most two three-element members
through each point. -/
theorem one_one_absurd (hp : BandPair F x y k) (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card = (ground F).card)
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card + 1 = (ground F).card + k)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card + 1) : False := by
  obtain ⟨E, hEn, hboth⟩ := hp.exists_both_eq_insert hF h11
  rcases Nat.lt_or_ge (ground F \ E).card 3 with hb | hb
  · exact hp.one_one_small hF (by omega) hEn hboth h10 h01 h00 (by omega)
  · have he : OneOne F x y E k := ⟨⟨hp, hboth, hEn, hb, by omega⟩, h10, h01, h00⟩
    obtain ⟨X₀, hX₀, hX₀E⟩ := he.exists_inside hF hk4 h13 htri
    exact one_one_case_absurd h13 (by omega) (by omega)
      (he.bounds_of_inside hF htri hX₀ hX₀E (R := (ground F).card + k - 1) (by omega))

end BandPair

/-- **The case `(p, q) = (1, 1)` for a critical pair**: in the bands `k = 3, 4`, on `n ≥ 13`
points with at most two three-element members through each point, a critical pair with `N11 ≤ n`
has `N11 + N00 ≤ 2n`. As `y` lies in at most half of the members, `N11 ≤ N00`, and the majority
of `y` among the members avoiding `x` gives `N00 ≤ n + 1`; so `N11 + N00 > 2n` would force
`N11 = n`, `N00 = n + 1`, the case `(1, 1)`. -/
theorem CriticalPair.card_add_le_of_le {x y : α} {k : ℕ} (hc : CriticalPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ (ground F).card) :
    (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card ≤
      2 * (ground F).card := by
  have hcrit := hc.critical
  have hmaj := hc.majority
  have havoid := hc.avoid_cells
  have hy := freq_eq_cells F x y
  have hyt := hF.counterexample.noMajority y
  have hcard := hc.card
  by_contra hgt
  exact hc.toBandPair.one_one_absurd hF hk3 hk4 h13 htri (by omega) (by omega) (by omega)
    (by omega)

end FranklHeightSix
