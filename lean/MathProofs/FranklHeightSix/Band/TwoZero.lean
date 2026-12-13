import MathProofs.FranklHeightSix.Band.ExceptionalPair
import MathProofs.FranklHeightSix.Band.TwoZero.Scalar

/-!
# Size bands: the case `(p, q) = (2, 0)` (`s4/EXCLUDE-S4.md`, `s5/EXCLUDE-S5.md`, case `p = 2`)

Here `|F| = 4n + 2k`, `N10 = N01 = n + k - 1`, `N00 = n + 1`, and the members containing both
coordinates are the staircase and two more members `E ≠ E'` (`TwoZero`). Then `x` and `y` are both
critical. `TwoZero` also records the *local caps*: no point lies in `n + k` members avoiding `x`,
nor in `n + k` members avoiding `y`. In the bands `k = 3, 4` they hold because every critical pair
there has `N11 > n` (`IsMinimum.freq_avoid_lt` in `LastBands.lean`). Write `R = n + k - 2` for the
trimmed fibre size and `e(z) = [z ∉ E] + [z ∉ E']`. A *cross union* is a union `X ∪ Y` with
`X ∈ F10` and `Y ∈ F01`. It is *large* if it leaves at least three points uncovered. It contains
`x` and `y`, so it is `E`, `E'` or a staircase member, and staircase members are not large
(`BandPair.pair_le_two`).

* **Deficit cancellation** (`TwoZero.point`): at a point `z` of a member of `F00`,
  `f00(z) + R ≤ e(z) + a_z + b_z`. Here `a_z` and `b_z` count the members missing `z` in the cells
  trimmed of `C_y` and `C_x`, which have `R` members each. The caps give `f00(z) ≤ a_z` and
  `f00(z) ≤ b_z` (`TwoZero.cap_P10`, `TwoZero.cap_P01`).
* **Averaging with the caps** (`TwoZero.avg`, `avg_sum_caps`):
  `R ∑_V f00 ≤ ∑_{(X,Y)} |V \ (X ∪ Y)| + ∑_V f00 e`.
* **Some cross union is large** (`TwoZero.exists_large`; in `s4/ONE-LARGE-REALIZED.md`, "no
  actual cross complement has size≥3"): otherwise the averaging over `U` gives
  `R W_t ≤ 2R² + 2W_t`, against the low weight `W_t ≥ 3n + 7` (`two_zero_small_absurd`).
* **Not only one cross union is large** (`TwoZero.not_only_large`; in
  `s4/ONE-LARGE-REALIZED.md`, "B is the unique actual large complement"). Suppose
  `E = X₀ ∪ Y₀` is the only large cross union (`LargeCross`). Then the integer facts
  `TwoZeroBounds` hold (`TwoZero.bounds`), and `two_zero_case_absurd` refutes them for `n ≥ 13`.
  The facts are the averaging over `U` and over `E`, the low weight, the projection quota
  (`TwoZero.quota`), and the traces of `F00` outside `E`. Each member `G` of `F00` not inside `E`
  misses at most two points outside `E`, since `(G ∪ X₀) ∪ Y₀ = G ∪ E` is a cross union other
  than `E` (`LargeCross.trace_le_two`). It misses at most one if every `C_a` with `a ∉ E` misses
  only `a` and `E ⊄ E'`, since `G ∪ E` is then a staircase member (`TwoZero.trace_le_one`).
  Otherwise one of the chains `E ⊂ C_a ⊂ C_z ⊂ U` (`LargeCross.split`) and `E ⊂ E' ⊂ C_a ⊂ U`
  (`TwoZero.heightLE_of_subset`) gives `u + v + b ≤ n` and `d ≤ 1`.

So two distinct cross unions are large (`TwoZero.two_large`), and these are `E` and `E'`. Nested
gaps of at least five are excluded in `Band/NestedGap.lean`; incomparable pairs and nested gaps of
at most four are not formalized here.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

/-- The points a pair `X`, `Y` leaves uncovered. -/
theorem filter_not_mem_and (U X Y : Finset α) :
    U.filter (fun z => z ∉ X ∧ z ∉ Y) = U \ (X ∪ Y) := by
  ext z
  simp only [mem_filter, mem_sdiff, mem_union, not_or]

/-- The members avoiding `y` through `z`, split by `x`: `f10(z) + f00(z)`. -/
theorem freq_avoid_right (x y z : α) :
    freq (F.filter (fun A => x ∈ A ∧ y ∉ A)) z + freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z =
      freq (F.filter (y ∉ ·)) z := by
  have h := card_filter_add_card_filter_not (s := (F.filter (y ∉ ·)).filter (z ∈ ·)) (x ∈ ·)
  unfold freq
  rw [← h]
  congr 2 <;> ext A <;> simp only [mem_filter] <;> tauto

/-- The members avoiding `x` through `z`, split by `y`: `f01(z) + f00(z)`. -/
theorem freq_avoid_left (x y z : α) :
    freq (F.filter (fun A => x ∉ A ∧ y ∈ A)) z + freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z =
      freq (F.filter (x ∉ ·)) z := by
  have h := card_filter_add_card_filter_not (s := (F.filter (x ∉ ·)).filter (z ∈ ·)) (y ∈ ·)
  unfold freq
  rw [← h]
  congr 2 <;> ext A <;> simp only [mem_filter] <;> tauto

/-- With `N11 = n + 1` the members containing both coordinates are the staircase and two more
members. -/
theorem BandPair.exists_both_eq_insert_two {x y : α} {k : ℕ} (hp : BandPair F x y k)
    (hF : IsMinimum h F) (h11 : (F₁₁).card = (ground F).card + 1) :
    ∃ E E', E ≠ E' ∧ E ∉ stair F x y ∧ E' ∉ stair F x y ∧
      F₁₁ = insert E (insert E' (stair F x y)) := by
  have hsub := hp.stair_subset_both hF
  have hS := hF.card_stair hp.x_mem hp.y_mem hp.ne
  have hc := card_sdiff_add_card_eq_card hsub
  obtain ⟨E, E', hne, hE⟩ := card_eq_two.1 (show (F₁₁ \ stair F x y).card = 2 by omega)
  have hEm : E ∈ F₁₁ \ stair F x y := by rw [hE]; exact mem_insert_self _ _
  have hE'm : E' ∈ F₁₁ \ stair F x y := by
    rw [hE]; exact mem_insert_of_mem (mem_singleton_self _)
  refine ⟨E, E', hne, (mem_sdiff.1 hEm).2, (mem_sdiff.1 hE'm).2, ?_⟩
  ext A
  rw [mem_insert, mem_insert]
  constructor
  · intro hA
    by_cases hAS : A ∈ stair F x y
    · exact Or.inr (Or.inr hAS)
    · have : A ∈ F₁₁ \ stair F x y := mem_sdiff.2 ⟨hA, hAS⟩
      rw [hE, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | hA)
    · exact (mem_sdiff.1 hEm).1
    · exact (mem_sdiff.1 hE'm).1
    · exact hsub hA

/-- The case `(p, q) = (2, 0)` of the band `|F| = 4n + 2k`: `N10 = N01 = n + k - 1`,
`N00 = n + 1`, the members containing both coordinates are the staircase and two more members
`E ≠ E'`, and no point lies in `n + k` members avoiding `x`, nor in `n + k` members avoiding `y`
(the local caps). -/
structure TwoZero (F : Finset (Finset α)) (x y : α) (E E' : Finset α) (k : ℕ) : Prop
    extends BandPair F x y k where
  both : F₁₁ = insert E (insert E' (stair F x y))
  ne_extra : E ≠ E'
  not_stair : E ∉ stair F x y
  not_stair' : E' ∉ stair F x y
  c10 : (F₁₀).card + 1 = (ground F).card + k
  c01 : (F₀₁).card + 1 = (ground F).card + k
  c00 : (F₀₀).card = (ground F).card + 1
  cap_x : ∀ z, freq (F.filter (x ∉ ·)) z < (ground F).card + k
  cap_y : ∀ z, freq (F.filter (y ∉ ·)) z < (ground F).card + k

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-! ### The two extra members -/

theorem mem_both' (ht : TwoZero F x y E E' k) : E' ∈ F₁₁ := by
  rw [ht.both]; exact mem_insert_of_mem (mem_insert_self _ _)

theorem not_mem_insert (ht : TwoZero F x y E E' k) : E ∉ insert E' (stair F x y) := fun hm =>
  (mem_insert.1 hm).elim ht.ne_extra ht.not_stair

theorem card_both (ht : TwoZero F x y E E' k) (hF : IsMinimum h F) :
    (F₁₁).card = (ground F).card + 1 := by
  rw [ht.both, card_insert_of_notMem ht.not_mem_insert, card_insert_of_notMem ht.not_stair']
  have := hF.card_stair ht.x_mem ht.y_mem ht.ne
  omega

/-- The two extra members play symmetric roles. -/
theorem swap (ht : TwoZero F x y E E' k) : TwoZero F x y E' E k where
  toBandPair := ht.toBandPair
  both := by rw [ht.both, insert_comm]
  ne_extra := ht.ne_extra.symm
  not_stair := ht.not_stair'
  not_stair' := ht.not_stair
  c10 := ht.c10
  c01 := ht.c01
  c00 := ht.c00
  cap_x := ht.cap_x
  cap_y := ht.cap_y

/-! ### Deficit cancellation, the caps and the averaging -/

/-- **Deficit cancellation** at a point of a member avoiding `x` and `y`:
`f00(z) + R ≤ e(z) + a_z + b_z`, with `e(z) = [z ∉ E] + [z ∉ E']` and the miss counts in the
trimmed cells of `R = n + k - 2` members. -/
theorem point (ht : TwoZero F x y E E' k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 2 = (ground F).card + k) {z : α} (hz : 0 < freq F₀₀ z) :
    freq F₀₀ z + R ≤ ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) +
      ((P₁₀).filter (z ∉ ·)).card + ((P₀₁).filter (z ∉ ·)).card := by
  have hzg : z ∈ ground F := avoidTop_subset_ground x (mem_avoidTop_of_freq_pos hz).1
  rw [trim_cell10 hz, trim_cell01 hz]
  have h1 := ht.toBandPair.point_miss hF hzg
  rw [ht.both, freq_insert ht.not_mem_insert, freq_insert ht.not_stair'] at h1
  have := ht.c10
  have := ht.c01
  split_ifs at h1 ⊢ <;> omega

theorem card_P10 (ht : TwoZero F x y E E' k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 2 = (ground F).card + k) : (P₁₀).card = R := by
  have := card_erase_add_one (ht.toBandPair.cy_mem hF); have := ht.c10; omega

theorem card_P01 (ht : TwoZero F x y E E' k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 2 = (ground F).card + k) : (P₀₁).card = R := by
  have := card_erase_add_one (ht.toBandPair.cx_mem hF); have := ht.c01; omega

/-- **The cap on `F10`** at a point of a member of `F00`: `f00(z) ≤ a_z`, since
`f10(z) + f00(z)`, the number of members avoiding `y` through `z`, is at most
`N10 = n + k - 1`. -/
theorem cap_P10 (ht : TwoZero F x y E E' k) {z : α} (hz : 0 < freq F₀₀ z) :
    freq F₀₀ z ≤ ((P₁₀).filter (z ∉ ·)).card := by
  rw [trim_cell10 hz]
  have h1 := ht.cap_y z
  rw [← freq_avoid_right x y z] at h1
  have h2 := freq_add_avoid F₁₀ z
  have := ht.c10
  omega

/-- **The cap on `F01`**, likewise: `f00(z) ≤ b_z`. -/
theorem cap_P01 (ht : TwoZero F x y E E' k) {z : α} (hz : 0 < freq F₀₀ z) :
    freq F₀₀ z ≤ ((P₀₁).filter (z ∉ ·)).card := by
  rw [trim_cell01 hz]
  have h1 := ht.cap_x z
  rw [← freq_avoid_left x y z] at h1
  have h2 := freq_add_avoid F₀₁ z
  have := ht.c01
  omega

/-- **Averaging with the caps** over `V`, with the trimmed cells of `R = n + k - 2` members:
`R ∑_V f00 ≤ ∑_{(X,Y)} |V \ (X ∪ Y)| + ∑_V f00 e`. -/
theorem avg (ht : TwoZero F x y E E' k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 2 = (ground F).card + k) (V : Finset α) :
    R * ∑ z ∈ V, freq F₀₀ z ≤
      ∑ p ∈ P₁₀ ×ˢ P₀₁, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        ∑ z ∈ V, freq F₀₀ z * ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) :=
  avg_sum_caps (freq F₀₀) (fun z => (if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)
    fun _ _ hz => ⟨ht.point hF hR hz, ht.cap_P10 hz, ht.cap_P01 hz⟩

/-! ### Case (A): some cross union is large -/

/-- **Some cross union is large** (`s4/ONE-LARGE-REALIZED.md`, "If no actual cross complement has
size≥3"). Otherwise every pair of the trimmed cells leaves at most two points uncovered, and
averaging over `U` gives `R W_t ≤ 2R² + 2W_t`, against the low weight, for `k = 3, 4` and
`n ≥ 6`. -/
theorem exists_large (ht : TwoZero F x y E E' k) (hF : IsMinimum h F) (hk3 : 3 ≤ k)
    (hk4 : k ≤ 4) (h6 : 6 ≤ (ground F).card) :
    ∃ X ∈ F₁₀, ∃ Y ∈ F₀₁, 3 ≤ (ground F \ (X ∪ Y)).card := by
  by_contra hno
  push Not at hno
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  have havg := ht.avg hF hR (ground F)
  have hpair : ∑ p ∈ P₁₀ ×ˢ P₀₁, ((ground F).filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card ≤
      R * R * 2 := by
    have := sum_le_card_nsmul (P₁₀ ×ˢ P₀₁)
      (fun p => ((ground F).filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card) 2 fun p hp => by
        obtain ⟨h1, h2⟩ := mem_product.1 hp
        have := hno p.1 (mem_of_mem_erase h1) p.2 (mem_of_mem_erase h2)
        rw [filter_not_mem_and]
        omega
    rwa [smul_eq_mul, card_product, ht.card_P10 hF hR, ht.card_P01 hF hR] at this
  have he : ∑ z ∈ ground F, freq F₀₀ z * ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) ≤
      ∑ z ∈ ground F, freq F₀₀ z * 2 :=
    sum_le_sum fun z _ => Nat.mul_le_mul_left _ (by split_ifs <;> norm_num)
  rw [← sum_mul] at he
  have hlow := hF.cell00_weight_gt (x := x) (y := y) (by rw [ht.c00]; omega)
  rw [ht.c00] at hlow
  exact two_zero_small_absurd (R := R) h6 (by omega) (by linarith) hlow

/-! ### Case (B): one large cross union -/

/-- **The quota**: if `u + v > R + 1`, every member `G ∈ F00` not inside `E` meets `E`. Otherwise
projection (`LargeCross.proj`) gives `2u ≤ N10` and `2v ≤ N01`. -/
theorem quota (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F) (hc : LargeCross F x y E k)
    {R : ℕ} (hR : R + 2 = (ground F).card + k) {G : Finset α} (hG : G ∈ F₀₀) (hGE : ¬ G ⊆ E)
    (hlt : R + 1 < (R₁₀).card + (R₀₁).card) : 1 ≤ (E ∩ G).card := by
  obtain ⟨g₁, g₂, hg, h1, h2⟩ := hc.proj hF hG hGE
  by_contra h0
  obtain rfl : g₁ = 0 := by omega
  obtain rfl : g₂ = 0 := by omega
  have c1 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have c2 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have := ht.c10
  have := ht.c01
  rw [pow_zero, mul_one] at h1 h2
  omega

/-- **Traces, atomic and not nested**: suppose every `C_a` with `a ∉ E` misses only `a`, and
`E ⊄ E'`. Then a member `G ⊄ E` misses at most one point outside `E`. Indeed `E ∪ G` contains
`x` and `y` and is neither `E` nor `E'`, so it is a staircase member
(`trace_le_of_mem_stair`). -/
theorem trace_le_one (ht : TwoZero F x y E E' k) (hF : IsMinimum h F)
    (hc : LargeCross F x y E k) (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ 1)
    (hEE : ¬ E ⊆ E') {G : Finset α} (hG : G ∈ F) (hGE : ¬ G ⊆ E) :
    ((ground F \ E) \ G).card ≤ 1 := by
  have hEG : E ∪ G ∈ F₁₁ := mem_filter.2 ⟨hF.counterexample.closed _ hc.E_mem _ hG,
    mem_union_left _ hc.x_mem_E, mem_union_left _ hc.y_mem_E⟩
  rw [ht.both] at hEG
  rcases mem_insert.1 hEG with h' | h'
  · exact (hGE fun z hz => h' ▸ mem_union_right _ hz).elim
  rcases mem_insert.1 h' with h'' | h''
  · exact (hEE fun z hz => h'' ▸ mem_union_left _ hz).elim
  · exact trace_le_of_mem_stair hκ h''

/-- **Nested extra members**: if `E ⊆ E'`, the chain `E ⊂ E' ⊂ C_a ⊂ U`, for a point `a ∉ E'`,
gives the members strictly inside `E` height two. -/
theorem heightLE_of_subset (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hc : LargeCross F x y E k) (hEE : E ⊆ E') : HeightLE (F.filter (· ⊂ E)) 2 := by
  obtain ⟨hE'F, hxE', hyE'⟩ := mem_filter.1 ht.mem_both'
  obtain ⟨a, haU, haE'⟩ : ∃ a ∈ ground F, a ∉ E' := by
    by_contra hall
    push Not at hall
    refine ht.not_stair' ?_
    rw [subset_antisymm (subset_ground hE'F) hall]
    unfold stair
    exact mem_insert_self _ _
  have hC : E' ⊂ avoidTop F a := Finset.ssubset_iff_subset_ne.2
    ⟨subset_avoidTop hE'F haE', fun heq => ht.not_stair' (by
      rw [heq]
      unfold stair
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.2 ⟨fun e => haE' (e ▸ hyE'),
        mem_erase.2 ⟨fun e => haE' (e ▸ hxE'), haU⟩⟩)))⟩
  exact hc.heightLE_of_chain hF hE'F (hF.avoidTop_mem a)
    (Finset.ssubset_iff_subset_ne.2 ⟨hEE, ht.ne_extra⟩) hC
    (Finset.ssubset_iff_subset_ne.2 ⟨avoidTop_subset_ground a, avoidTop_ne_ground haU⟩)

/-- **One large cross union in integers**: if `E = X₀ ∪ Y₀` is the only large cross union, the
structural lemmas give the facts `TwoZeroBounds` with `R = n + k - 2`, for `b = |U \ E|`,
`d = |D00|`, `u = |R10|`, `v = |R01|` and the traces `W`, `W_B` of `F00` on `E` and outside
`E`. -/
theorem bounds (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F) (hc : LargeCross F x y E k)
    {X₀ Y₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hY₀ : Y₀ ∈ F₀₁) (hE : X₀ ∪ Y₀ = E)
    (h6 : 6 ≤ (ground F).card) {R : ℕ} (hR : R + 2 = (ground F).card + k) :
    TwoZeroBounds (ground F).card R (ground F \ E).card (D₀₀).card (R₁₀).card (R₀₁).card
      (∑ z ∈ E, freq F₀₀ z) (∑ z ∈ ground F \ E, freq F₀₀ z) := by
  have hX₀E : X₀ ⊆ E := fun z hz => hE ▸ mem_union_left _ hz
  -- `D00` has height two, so `d ≤ n - b - 1` and `C_y, C_x ⊄ E`
  have hd := hc.card_D00_le hF (hc.heightLE_D00_two hF hX₀ hX₀E)
  have hlt : (D₀₀).card < (F₀₀).card := by rw [ht.c00]; omega
  have e1 := LargeCross.filter_P10 (x := x) (LargeCross.not_cy_subset_of_lt hlt)
  have e2 := LargeCross.filter_P01 (y := y) (LargeCross.not_cx_subset_of_lt hlt)
  have hP := ht.card_P10 hF hR
  have hQ := ht.card_P01 hF hR
  -- the averaging over `U` and over `E`
  have hs := sum_sdiff (f := freq F₀₀) hc.E_subset
  have a1 := ht.avg hF hR (ground F)
  have a2 := ht.avg hF hR E
  rw [← hs] at a1
  have p1 := hc.pair_sum_le (erase_subset _ _) (erase_subset _ _) hP hQ (subset_refl _)
  have p2 := hc.pair_sum_le (erase_subset _ _) (erase_subset _ _) hP hQ hc.E_subset
  rw [e1, e2] at p1 p2
  rw [Finset.sdiff_self, card_empty, mul_zero, zero_add] at p2
  have s1 : ∑ z ∈ ground F, freq F₀₀ z * ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) ≤
      2 * ∑ z ∈ ground F \ E, freq F₀₀ z + ∑ z ∈ E, freq F₀₀ z := by
    rw [← sum_sdiff hc.E_subset, mul_sum]
    refine add_le_add (sum_le_sum fun z hz => ?_) (sum_le_sum fun z hz => ?_)
    · rw [ite_eq_right (mem_sdiff.1 hz).2]
      split_ifs <;> omega
    · rw [ite_eq_left hz]
      split_ifs <;> omega
  have s2 : ∑ z ∈ E, freq F₀₀ z * ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) ≤
      ∑ z ∈ E, freq F₀₀ z :=
    sum_le_sum fun z hz => by
      rw [ite_eq_left hz]
      split_ifs <;> omega
  -- the low weight, `W ≥ 3d` and the quota
  have hlow := hF.cell00_weight_gt (x := x) (y := y) (by rw [ht.c00]; omega)
  rw [ht.c00, ← hs] at hlow
  have c3 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  rw [ht.c00] at c3
  have h3d := LargeCross.wout_ge (x := x) (y := y) (E := E) hF (c := 0) fun _ _ _ => Nat.zero_le _
  have hquota : R + 1 < (R₁₀).card + (R₀₁).card →
      (ground F).card + 1 + 2 * (D₀₀).card ≤ ∑ z ∈ E, freq F₀₀ z := fun hlt' => by
    have := LargeCross.wout_ge (E := E) hF (c := 1) fun G hG hGE =>
      ht.quota hF hc hR hG hGE hlt'
    omega
  -- the traces of `F00` outside `E`
  have hm : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + 1 - (D₀₀).card := by
    omega
  have htr2 := incidence_of_trace (T := F₀₀) (E := E) (κ := 2) fun G hG hGE =>
    hc.trace_le_two hF hX₀ hY₀ hE hG hGE
  rw [hm] at htr2
  refine ⟨hc.three_le, by omega, by linarith, by linarith, by omega, by omega, hquota, ?_⟩
  by_cases hEE : E ⊆ E'
  · have hbelow := ht.heightLE_of_subset hF hc hEE
    exact Or.inr ⟨htr2, hc.sides_le hF hbelow, card_le_one_of_heightLE_one
      (LargeCross.unionClosed_D00 hF) (hc.heightLE_D00 hF hbelow hX₀ hX₀E)⟩
  · rcases hc.split hF hX₀ hX₀E with ⟨h1, h2⟩ | hat
    · exact Or.inr ⟨htr2, h1, h2⟩
    · left
      have htr1 := incidence_of_trace (T := F₀₀) (E := E) (κ := 1) fun G hG hGE =>
        ht.trace_le_one hF hc hat hEE (mem_filter.1 hG).1 hGE
      rwa [hm] at htr1

/-- **Not only one cross union is large** (`s4/ONE-LARGE-REALIZED.md`, "Suppose B is the unique
actual large complement"), for `k = 3, 4` and `n ≥ 13`. Suppose a cross union `X₀ ∪ Y₀` is large
and every other cross union is not. Then `X₀ ∪ Y₀` is not a staircase member, so it is `E` or
`E'`, it satisfies `LargeCross`, and `TwoZero.bounds` gives facts that `two_zero_case_absurd`
refutes. -/
theorem not_only_large (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F) (hk3 : 3 ≤ k)
    (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card) {X₀ Y₀ : Finset α} (hX₀ : X₀ ∈ F₁₀)
    (hY₀ : Y₀ ∈ F₀₁) (h3 : 3 ≤ (ground F \ (X₀ ∪ Y₀)).card)
    (honly : ∀ X ∈ F₁₀, ∀ Y ∈ F₀₁, 3 ≤ (ground F \ (X ∪ Y)).card → X ∪ Y = X₀ ∪ Y₀) :
    False := by
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  have hR' : R = (ground F).card + 1 ∨ R = (ground F).card + 2 := by omega
  have hmem := union_mem_both hF hX₀ hY₀
  have hns : X₀ ∪ Y₀ ∉ stair F x y := fun hS => by
    have := ht.toBandPair.pair_le_two hF (by rw [ht.card_both hF]; omega) hX₀ hS
    rw [filter_not_mem_and] at this
    omega
  have hc : LargeCross F x y (X₀ ∪ Y₀) k :=
    { toBandPair := ht.toBandPair
      mem_both := hmem
      not_stair := hns
      three_le := h3
      small := fun X hX Y hY hne => by
        rw [filter_not_mem_and]
        by_contra hgt
        exact hne (honly X hX Y hY (by omega)) }
  rw [ht.both] at hmem
  rcases mem_insert.1 hmem with h' | h'
  · rw [h'] at hc
    exact two_zero_case_absurd h13 hR' (ht.bounds hF hc hX₀ hY₀ h' (by omega) hR)
  · rcases mem_insert.1 h' with h'' | h''
    · rw [h''] at hc
      exact two_zero_case_absurd h13 hR' (ht.swap.bounds hF hc hX₀ hY₀ h'' (by omega) hR)
    · exact hns h''

/-- **Two large cross unions** in the case `(2, 0)`, for `k = 3, 4` and `n ≥ 13`: some cross
union is large (`TwoZero.exists_large`), and not only one (`TwoZero.not_only_large`). -/
theorem two_large (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (h13 : 13 ≤ (ground F).card) :
    ∃ X₁ ∈ F₁₀, ∃ Y₁ ∈ F₀₁, ∃ X₂ ∈ F₁₀, ∃ Y₂ ∈ F₀₁, X₁ ∪ Y₁ ≠ X₂ ∪ Y₂ ∧
      3 ≤ (ground F \ (X₁ ∪ Y₁)).card ∧ 3 ≤ (ground F \ (X₂ ∪ Y₂)).card := by
  obtain ⟨X₀, hX₀, Y₀, hY₀, h3⟩ := ht.exists_large hF hk3 hk4 (by omega)
  by_contra hno
  refine ht.not_only_large hF hk3 hk4 h13 hX₀ hY₀ h3 fun X hX Y hY hXY => ?_
  by_contra hne
  exact hno ⟨X, hX, Y, hY, X₀, hX₀, Y₀, hY₀, hne, hXY, h3⟩

end TwoZero

end FranklHeightSix
