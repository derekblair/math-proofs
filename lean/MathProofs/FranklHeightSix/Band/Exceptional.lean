import MathProofs.FranklHeightSix.Band.ExceptionalPair

/-!
# Size bands: the exceptional case `N10 = N01` (`EXCLUDE-NEXT.md`, `EXCLUDE-S3.md`, realized block)

Here `|F| = 4n + 2k`, `N10 = N01 = n + k`, `N00 = n`, and the members containing both coordinates
are the staircase and one more member `E`, which misses a set `B` of `b ≥ 3` points (`Exceptional`,
the case `(p, q) = (1, 0)`). The facts that do not depend on the cell sizes are in
`Band/ExceptionalPair.lean`. Write `R = n + k - 1` for the trimmed fibre size, `R10`, `R01` for the
members of `F10`, `F01` inside `E` (sizes `u`, `v`), `D00` for the members of `F00` inside `E`
(size `d`), `W` for the trace of `F00` on `E` and `W_t` for its total size.

* **Averaging** (`Exceptional.sum_bounds`), over the fibres trimmed of `C_y` and `C_x`, with
  `u'`, `v'` their members inside `E`: `R W_t + 2u'v' ≤ b u'v' + 2R² + Rb` and
  `R W + 2u'v' ≤ 2R²`.
* **A member of `F10` inside `E`** (`Exceptional.exists_inside_of_weight`), from the first bound
  whenever `W_t > 2R + b`: for `k ≤ 3` by the low weight `W_t ≥ 3n + 4`
  (`Exceptional.exists_inside`), for `k = 4` by Vaughan's weight bound (`SixthBand.lean`).
* With it `D00` has height two (`ExceptionalPair.heightLE_D00`), so `d ≤ n - b - 1` and the weight
  of `D00` is at least `(d - 1)²`. It follows that `C_y, C_x ⊄ E` (`Exceptional.not_cy_subset`), so
  `u' = u` and `v' = v`.
* **Quotas** (`Exceptional.quota`): projection (`ExceptionalPair.proj`) with
  `|F10 \ R10| = n + k - u` and `|F01 \ R01| = n + k - v` makes each member of `F00` not inside `E`
  meet `E` once if `u + v > n + k`, and twice if `6(u + v) > 7(n + k)`.

`Exceptional.bounds_of_inside` collects these facts, with the traces, incidence and split of
`Band/ExceptionalPair.lean`, as integer inequalities (`ExceptionalBounds`), given a member of
`F10` inside `E`; `Exceptional.bounds` supplies one for `k ≤ 3`. The arithmetic that ends the case
depends on the band: `hard_case_absurd` for `k = 1` (`ThirdBand.lean`), `fourth_case_absurd` for
`k = 2` (`FourthBand.lean`), `fifth_case_absurd` for `k = 3` and `n ≥ 13` (`FifthBand.lean`), and
`sixth_case_absurd` for `k = 4`, `n ≥ 13` and Vaughan's weight bound (`SixthBand.lean`).
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

/-- Two projection bounds `u ≤ (m - u) 2^{g₁}`, `v ≤ (m - v) 2^{g₂}` with `g₁ + g₂ ≤ 1` give
`6(u + v) ≤ 7m`. -/
theorem proj_sum_le {m u v g₁ g₂ : ℕ} (hu : u ≤ (m - u) * 2 ^ g₁) (hv : v ≤ (m - v) * 2 ^ g₂)
    (hg : g₁ + g₂ ≤ 1) : 6 * (u + v) ≤ 7 * m := by
  have hum : u ≤ m := by
    by_contra h; rw [not_le] at h; rw [Nat.sub_eq_zero_of_le h.le, zero_mul] at hu; omega
  have hvm : v ≤ m := by
    by_contra h; rw [not_le] at h; rw [Nat.sub_eq_zero_of_le h.le, zero_mul] at hv; omega
  rcases Nat.lt_or_ge g₁ 1 with h1 | h1
  · obtain rfl : g₁ = 0 := by omega
    rcases Nat.lt_or_ge g₂ 1 with h2 | h2
    · obtain rfl : g₂ = 0 := by omega
      simp at hu hv; omega
    · obtain rfl : g₂ = 1 := by omega
      simp at hu hv; omega
  · obtain rfl : g₁ = 1 := by omega
    obtain rfl : g₂ = 0 := by omega
    simp at hu hv; omega

/-- With both projection exponents zero, `u + v ≤ m`. -/
theorem proj_sum_le_zero {m u v : ℕ} (hu : u ≤ (m - u) * 2 ^ 0) (hv : v ≤ (m - v) * 2 ^ 0) :
    u + v ≤ m := by
  simp at hu hv; omega

/-- The integer facts of the exceptional case (`Exceptional.bounds`): `n` is the universe size,
`R = n + k - 1` the trimmed fibre size, `b = |U \ E|`, `d = |D00|`, `u`, `v` the rectangle sides,
`W` the trace of `F00` on `E`, `Wt` the total size of `F00`, and `T` the number of members of
`F10 ∪ F01 ∪ F00` not inside `E`. -/
structure ExceptionalBounds (n R b d u v W Wt T : ℕ) : Prop where
  eight_le : 8 ≤ n
  three_le : 3 ≤ b
  d_le : d + b + 1 ≤ n
  u_le : u ≤ R
  v_le : v ≤ R
  avg_total : R * Wt + u * v * 2 ≤ u * v * b + R * R * 2 + R * b
  weight_gt : 3 * n + 3 < Wt
  avg_inside : R * W + u * v * 2 ≤ R * R * 2
  quota_two : 7 * (R + 1) < 6 * (u + v) → 2 * n + d ≤ W
  quota_one : R + 1 < u + v → n + 2 * d ≤ W
  sq_le : (d - 1) ^ 2 ≤ W
  outside : T + (u + v + d) = n + 2 * (R + 1)
  incidence : (b - 2) * T ≤ b * (R + 3)
  trace : W + (b - 2) * (n - d) ≤ Wt
  split : (u + v + b ≤ n ∧ d ≤ 1) ∨ ((b - 1) * T ≤ b * (R + 3) ∧ W + (b - 1) * (n - d) ≤ Wt)

/-- The exceptional case of the band `|F| = 4n + 2k` with `N10 = N01`: `N10 = N01 = n + k`,
`N00 = n`, and the members containing both coordinates are the staircase and one more member `E`,
which misses at least three points. -/
structure Exceptional (F : Finset (Finset α)) (x y : α) (E : Finset α) (k : ℕ) : Prop
    extends ExceptionalPair F x y E k where
  c10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k
  c01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + k
  c00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card

open scoped PairCells

namespace Exceptional

variable {x y : α} {E : Finset α} {k : ℕ}

/-! ### The trimmed cells and the averaged sums -/

/-- At a coordinate of a member avoiding `x` and `y`:
`f00(z) + R ≤ [z ∉ E] + a_z + b_z`, miss counts in the trimmed cells of size `R = n + k - 1`. -/
theorem point (he : Exceptional F x y E k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) {z : α} (hz : 0 < freq F₀₀ z) :
    freq F₀₀ z + R ≤
      (if z ∈ E then 0 else 1) + ((P₁₀).filter (z ∉ ·)).card + ((P₀₁).filter (z ∉ ·)).card := by
  have hzg : z ∈ ground F := avoidTop_subset_ground x (mem_avoidTop_of_freq_pos hz).1
  rw [trim_cell10 hz, trim_cell01 hz]
  have := he.point_cells hF hzg
  rw [he.c10, he.c01] at this
  split_ifs at this ⊢ <;> omega

theorem card_P10 (he : Exceptional F x y E k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) : (P₁₀).card = R := by
  have := card_erase_add_one (he.toBandPair.cy_mem hF); rw [he.c10] at this; omega

theorem card_P01 (he : Exceptional F x y E k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) : (P₀₁).card = R := by
  have := card_erase_add_one (he.toBandPair.cx_mem hF); rw [he.c01] at this; omega

/-- The pair sum over the trimmed cells: the `u'v'` pairs inside `E` leave `V \ E` uncovered, the
others at most two points. -/
theorem pair_sum (he : Exceptional F x y E k) (hF : IsMinimum 6 F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) {V : Finset α} (hV : V ⊆ ground F) :
    ∑ p ∈ P₁₀ ×ˢ P₀₁, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        ((P₁₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card * 2 ≤
      ((P₁₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card * (V \ E).card +
        R * R * 2 :=
  he.pair_sum_le hF (erase_subset _ _) (erase_subset _ _) (he.card_P10 hF hR)
    (he.card_P01 hF hR) hV

/-- **Averaged sums.** With `u'`, `v'` the trimmed members inside `E`:
`R W_t + 2u'v' ≤ b u'v' + 2R² + Rb`, and on `E`, `R W + 2u'v' ≤ 2R²`. -/
theorem sum_bounds (he : Exceptional F x y E k) (hF : IsMinimum 6 F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) :
    R * ∑ z ∈ ground F, freq F₀₀ z +
        ((P₁₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card * 2 ≤
      ((P₁₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card *
          (ground F \ E).card + R * R * 2 + R * (ground F \ E).card ∧
    R * ∑ z ∈ E, freq F₀₀ z +
        ((P₁₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card * 2 ≤
      R * R * 2 := by
  have hP := he.card_P10 hF hR
  have hQ := he.card_P01 hF hR
  have h1 := he.avg_le hF (erase_subset _ _) (erase_subset _ _) hP hQ (subset_refl _)
    (fun z => if z ∈ E then 0 else 1) fun z _ hz => he.point hF hR hz
  have h2 := he.avg_le hF (erase_subset _ _) (erase_subset _ _) hP hQ he.E_subset
    (fun z => if z ∈ E then 0 else 1) fun z _ hz => he.point hF hR hz
  have e1 : ∑ z ∈ ground F, (if z ∈ E then 0 else 1) = (ground F \ E).card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  have e2 : ∑ z ∈ E, (if z ∈ E then 0 else 1) = 0 := sum_eq_zero fun z hz => ite_eq_left hz
  rw [e1] at h1
  rw [e2, mul_zero, add_zero, Finset.sdiff_self, card_empty, mul_zero, zero_add] at h2
  exact ⟨by omega, by omega⟩

/-- Some member of `F10` lies inside `E` when `F00` is heavy, `W_t > 2R + b`: otherwise the
averaged bound gives `W_t ≤ 2R + b`. -/
theorem exists_inside_of_weight (he : Exceptional F x y E k) (hF : IsMinimum 6 F)
    (hW : 2 * ((ground F).card + k - 1) + (ground F \ E).card < ∑ z ∈ ground F, freq F₀₀ z) :
    ∃ X₀ ∈ F₁₀, X₀ ⊆ E := by
  obtain ⟨hs1, -⟩ := he.sum_bounds hF (R := (ground F).card + k - 1) (by have := he.eight_le; omega)
  by_contra hno
  have h0 : ((P₁₀).filter (fun A => A ⊆ E)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro X hX hXE
    exact hno ⟨X, mem_of_mem_erase hX, hXE⟩
  simp only [h0, zero_mul, add_zero, zero_add] at hs1
  have := he.eight_le
  have hle : ∑ z ∈ ground F, freq F₀₀ z ≤
      2 * ((ground F).card + k - 1) + (ground F \ E).card := by
    refine Nat.le_of_mul_le_mul_left (c := (ground F).card + k - 1) ?_ (by omega)
    linarith
  omega

/-- Some member of `F10` lies inside `E` when `k ≤ 3`: `2R + b ≤ 3n + 2k - 4` is below the low
weight `W_t ≥ 3n + 4`. -/
theorem exists_inside (he : Exceptional F x y E k) (hF : IsMinimum 6 F) (hk : k ≤ 3) :
    ∃ X₀ ∈ F₁₀, X₀ ⊆ E := by
  refine he.exists_inside_of_weight hF ?_
  have hgt := hF.cell00_weight_gt (x := x) (y := y) (by rw [he.c00]; have := he.eight_le; omega)
  rw [he.c00] at hgt
  have hE2 : (ground F \ E).card + 2 ≤ (ground F).card := by
    have := he.card_E; have := he.two_le_card_E; omega
  omega

/-! ### Members inside `E` -/

/-- `C_y ⊄ E`: otherwise every member avoiding `y` lies inside `E` and `d = n`. -/
theorem not_cy_subset (he : Exceptional F x y E k)
    (hd : (D₀₀).card + (ground F \ E).card + 1 ≤ (ground F).card) : ¬ avoidTop F y ⊆ E :=
  ExceptionalPair.not_cy_subset_of_lt (by rw [he.c00]; omega)

/-- `C_x ⊄ E`, likewise. -/
theorem not_cx_subset (he : Exceptional F x y E k)
    (hd : (D₀₀).card + (ground F \ E).card + 1 ≤ (ground F).card) : ¬ avoidTop F x ⊆ E :=
  ExceptionalPair.not_cx_subset_of_lt (by rw [he.c00]; omega)

/-! ### Projection quotas -/

/-- **Quotas.** A member `G ∈ F00` with `G ⊄ E` meets `E` if `u + v > n + k`, and meets it twice
if `6(u + v) > 7(n + k)`. -/
theorem quota (he : Exceptional F x y E k) (hF : IsMinimum 6 F) {G : Finset α} (hG : G ∈ F₀₀)
    (hGE : ¬ G ⊆ E) :
    ((ground F).card + k < (R₁₀).card + (R₀₁).card → 1 ≤ (E ∩ G).card) ∧
      (7 * ((ground F).card + k) < 6 * ((R₁₀).card + (R₀₁).card) → 2 ≤ (E ∩ G).card) := by
  obtain ⟨g₁, g₂, hg, h1, h2⟩ := he.proj hF hG hGE
  have c1 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have c2 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  rw [he.c10] at c1
  rw [he.c01] at c2
  rw [show ((F₁₀).filter (fun A => ¬ A ⊆ E)).card = (ground F).card + k - (R₁₀).card by omega] at h1
  rw [show ((F₀₁).filter (fun A => ¬ A ⊆ E)).card = (ground F).card + k - (R₀₁).card by omega] at h2
  constructor
  · intro hlt
    by_contra h0
    obtain rfl : g₁ = 0 := by omega
    obtain rfl : g₂ = 0 := by omega
    have := proj_sum_le_zero h1 h2
    omega
  · intro hlt
    by_contra h0
    have := proj_sum_le h1 h2 (by omega)
    omega

/-! ### The scalar facts -/

/-- **The exceptional case in integers**, given a member `X₀ ∈ F10` inside `E`: the structural
lemmas give the facts `ExceptionalBounds` with `R = n + k - 1`, for the trace `W` of `F00` on `E`,
its total size `W_t` and the number `T` of members of `F10 ∪ F01 ∪ F00` not inside `E`. -/
theorem bounds_of_inside (he : Exceptional F x y E k) (hF : IsMinimum 6 F) {X₀ : Finset α}
    (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) {R : ℕ} (hR : R + 1 = (ground F).card + k) :
    ExceptionalBounds (ground F).card R (ground F \ E).card (D₀₀).card (R₁₀).card (R₀₁).card
      (∑ z ∈ E, freq F₀₀ z) (∑ z ∈ ground F, freq F₀₀ z)
      (((F₁₀).filter (fun G => ¬ G ⊆ E)).card + ((F₀₁).filter (fun G => ¬ G ⊆ E)).card +
        ((F₀₀).filter (fun G => ¬ G ⊆ E)).card) := by
  have h8 := he.eight_le
  have hb3 := he.three_le
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  -- `D00` has height two
  obtain ⟨a, ha⟩ : (ground F \ E).Nonempty := by rw [← card_pos]; omega
  have haC : avoidTop F a ⊂ ground F := Finset.ssubset_iff_subset_ne.2
    ⟨avoidTop_subset_ground a, avoidTop_ne_ground (mem_sdiff.1 ha).1⟩
  have hbelow := he.heightLE_below hF [avoidTop F a, ground F] (m := 3) rfl
    (by
      intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact hF.avoidTop_mem a
      · exact hF.counterexample.closed.ground_mem hF.counterexample.nonempty)
    (by
      intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact he.ssubset_avoidTop ha
      · exact (he.ssubset_avoidTop ha).trans haC)
    (List.pairwise_cons.2 ⟨by
        intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rw [hB]; exact haC, List.pairwise_singleton _ _⟩)
  have hh := he.heightLE_D00 hF hbelow hX₀ hX₀E
  have hd := he.card_D00_le hF hh
  have hsq := sq_le_sum_card_of_heightLE_two (ExceptionalPair.unionClosed_D00 hF) hh
  -- trimming changes nothing inside `E`
  have e1 := ExceptionalPair.filter_P10 (x := x) (he.not_cy_subset hd)
  have e2 := ExceptionalPair.filter_P01 (y := y) (he.not_cx_subset hd)
  obtain ⟨hs1, hs2⟩ := he.sum_bounds hF hR
  rw [e1, e2] at hs1 hs2
  have hgt := hF.cell00_weight_gt (x := x) (y := y) (by rw [he.c00]; omega)
  rw [he.c00] at hgt
  have hu : (R₁₀).card ≤ R := by
    rw [← e1]; exact (card_filter_le _ _).trans (he.card_P10 hF hR).le
  have hv : (R₀₁).card ≤ R := by
    rw [← e2]; exact (card_filter_le _ _).trans (he.card_P01 hF hR).le
  -- principal complements: `κ = 2`
  have hκ2 : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ 2 := by
    intro a ha
    obtain ⟨haU, haE⟩ := mem_sdiff.1 ha
    exact hF.principal_card_le he.x_mem he.y_mem he.ne he.x_undom he.y_undom
      (by rw [he.card_both hF]; omega) haU (fun e => haE (e ▸ he.y_mem_E)) hX₀F hxX₀ hyX₀
      (fun h' => haE (hX₀E h'))
  have hinc := he.incidence_total hF hκ2
  have htr := he.trace_weight hF hκ2
  -- the cells split by `E`
  have c1 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have c2 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have c3 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  rw [he.c10] at c1
  rw [he.c01] at c2
  rw [he.c00] at c3
  -- quotas on the trace of `F00` on `E`
  have hq1 : R + 1 < (R₁₀).card + (R₀₁).card →
      (ground F).card + 2 * (D₀₀).card ≤ ∑ z ∈ E, freq F₀₀ z := fun hlt => by
    have := ExceptionalPair.wout_ge hF (c := 1) fun G hG hGE => (he.quota hF hG hGE).1 (by omega)
    omega
  have hq2 : 7 * (R + 1) < 6 * ((R₁₀).card + (R₀₁).card) →
      2 * (ground F).card + (D₀₀).card ≤ ∑ z ∈ E, freq F₀₀ z := fun hlt => by
    have := ExceptionalPair.wout_ge hF (c := 2) fun G hG hGE => (he.quota hF hG hGE).2 (by omega)
    omega
  have hsq' : ((D₀₀).card - 1) ^ 2 ≤ ∑ z ∈ E, freq F₀₀ z :=
    hsq.trans (by rw [ExceptionalPair.wout_split]; exact Nat.le_add_right _ _)
  have hR3 : (ground F).card + 2 + k = R + 3 := by omega
  rw [hR3] at hinc
  rw [show ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card - (D₀₀).card by omega] at htr
  refine ⟨h8, hb3, hd, hu, hv, hs1, hgt, hs2, hq2, hq1, hsq', by omega, hinc, htr, ?_⟩
  rcases he.split hF hX₀ hX₀E with h' | h'
  · exact Or.inl h'
  · have h1 := he.incidence_total hF h'
    have h2 := he.trace_weight hF h'
    rw [hR3] at h1
    rw [show ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card - (D₀₀).card by omega] at h2
    exact Or.inr ⟨h1, h2⟩

/-- **The exceptional case in integers.** For `k ≤ 3` the structural lemmas give the facts
`ExceptionalBounds` with `R = n + k - 1`. -/
theorem bounds (he : Exceptional F x y E k) (hF : IsMinimum 6 F) (hk : k ≤ 3) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) :
    ∃ d u v W Wt T, ExceptionalBounds (ground F).card R (ground F \ E).card d u v W Wt T := by
  obtain ⟨X₀, hX₀, hX₀E⟩ := he.exists_inside hF hk
  exact ⟨_, _, _, _, _, _, he.bounds_of_inside hF hX₀ hX₀E hR⟩

end Exceptional

end FranklHeightSix
