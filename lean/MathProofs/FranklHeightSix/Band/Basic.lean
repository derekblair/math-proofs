import MathProofs.FranklHeightSix.Trim
import MathProofs.FranklHeightSix.Vaughan

/-!
# Size bands above the floor: setting (`EXCLUDE-NEXT.md`, `EXCLUDE-S3.md`, `s4/`, `s5/`)

The band `|F| = 4n + 2k` is `t = 2n + k`: `k = 1, 2, 3, 4` are the third to sixth bands. Take
`x` critical and `y` its partner (`IsMinimum.exists_bandPair`, `CriticalPair`). The cells satisfy
`N11 + N10 = N01 + N00 = 2n + k` (`x` is critical), `2 N01 > 2n + k` (the partner),
`N11 + N01 ≤ 2n + k` (no majority) and `N11 ≥ n - 1` (the staircase). Writing
`N11 = n - 1 + p` and `N00 = n - 1 + p + q`, this leaves `p, q ≥ 0` with `2(p + q) < k + 2`:
`p + q ≤ 1` for `k ≤ 2` and `p + q ≤ 2` for `k = 3, 4`.

Tools shared by the cases:

* deficit cancellation at a coordinate `z`, `f10 + f01 + f00 + f11 ≤ n + 2 + k + f_S`
  (`BandPair.point`), and the same with the singly-containing cells written through their miss
  counts (`BandPair.point_miss`);
* at a coordinate of a member avoiding `x` and `y`, deleting the maxima `C_y` of `F10` and `C_x`
  of `F01` changes no miss count (`trim_cell10`, `trim_cell01`);
* a pair `(X, Y)` whose union is a staircase member leaves at most two points uncovered
  (`BandPair.pair_le_two`);
* the low-weight finish: with at least seven members avoiding `x` and `y`, their total size
  exceeds `3 N00 + 3` (`IsMinimum.cell00_weight_gt`);
* the top of `F00`: with `T00 = ⋃ F00`, the total size of `F00` is at least `3 N00 + |T00| - 3`
  (`IsMinimum.cell00_top_weight`); if each point lies in at most two three-element members
  (Vaughan's theorem), three times it is at least `12 N00 + |T00| - 12`
  (`IsMinimum.cell00_triple_weight`).
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

/-- Adding a new member adds one to the frequency of each of its points. -/
theorem freq_insert {S : Finset (Finset α)} {E : Finset α} (hE : E ∉ S) (z : α) :
    freq (insert E S) z = freq S z + if z ∈ E then 1 else 0 := by
  unfold freq
  rw [filter_insert]
  split_ifs with hz
  · rw [card_insert_of_notMem fun hm => hE (mem_filter.1 hm).1]
  · rfl

/-- A critical coordinate `x` and its partner `y` in the band `|F| = 4n + 2k`. -/
structure BandPair (F : Finset (Finset α)) (x y : α) (k : ℕ) : Prop where
  x_mem : x ∈ ground F
  y_mem : y ∈ ground F
  ne : x ≠ y
  x_undom : Undominated F x
  y_undom : Undominated F y
  card : F.card = 4 * (ground F).card + 2 * k

/-- The cell sizes of a critical coordinate and its partner in the band `|F| = 4n + 2k`. -/
theorem IsMinimum.exists_bandPair (hF : IsMinimum h F) {k : ℕ}
    (hcard : F.card = 4 * (ground F).card + 2 * k) :
    ∃ x y, BandPair F x y k ∧
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∈ A ∧ y ∉ A)).card =
        2 * (ground F).card + k ∧
      (F.filter (fun A => x ∉ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card =
        2 * (ground F).card + k ∧
      2 * (ground F).card + k < 2 * (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ∧
      (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∈ A)).card ≤
        2 * (ground F).card + k ∧
      (ground F).card ≤ (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 := by
  obtain ⟨x, hx⟩ := hF.exists_critical
  have h2 := hF.two_le_card
  have hxg : x ∈ ground F := freq_pos_mem_ground (by omega)
  obtain ⟨y, hy, hyx, huy, hmaj⟩ := hF.exists_partner hx
  have hux := hF.undominated_of_critical hx hxg
  have hS := hF.card_stair hxg hy hyx.symm
  have c1 := card_filter_split F (x ∈ ·) (y ∈ ·)
  have c2 := card_filter_split F (x ∉ ·) (y ∈ ·)
  have c3 := freq_eq_cells F x y
  have hfx : freq F x = (F.filter (x ∈ ·)).card := rfl
  have hB : (F.filter (x ∉ ·)).card + freq F x = F.card := by
    have := freq_add_avoid F x; omega
  have hBy : freq (F.filter (x ∉ ·)) y = (F.filter (fun A => x ∉ A ∧ y ∈ A)).card := by
    unfold freq; rw [filter_filter]
  have hsub : stair F x y ⊆ F.filter (fun A => x ∈ A ∧ y ∈ A) := fun A hA =>
    mem_filter.2 ⟨hF.stair_subset hA, mem_of_mem_stair hxg hy hux huy hA⟩
  have h11 := card_le_card hsub
  have hyt := hF.counterexample.noMajority y
  exact ⟨x, y, ⟨hxg, hy, hyx.symm, hux, huy, hcard⟩, by omega, by omega, by omega, by omega,
    by omega⟩

/-- A critical pair of the band `|F| = 4n + 2k`: a band pair in which `x` is critical
(`N11 + N10 = 2n + k`) and `y` lies in more than half of the members avoiding `x`
(`2n + k < 2 N01`), as `IsMinimum.exists_bandPair` provides. The cases of the last two bands that
are not formalized are stated for these pairs (`FifthBandRest`, `SixthBandRest`, `BandRest`). -/
structure CriticalPair (F : Finset (Finset α)) (x y : α) (k : ℕ) : Prop
    extends BandPair F x y k where
  critical : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∈ A ∧ y ∉ A)).card =
    2 * (ground F).card + k
  majority : 2 * (ground F).card + k < 2 * (F.filter (fun A => x ∉ A ∧ y ∈ A)).card

/-- In a critical pair, the members avoiding `x` are the other half: `N01 + N00 = 2n + k`. -/
theorem CriticalPair.avoid_cells {x y : α} {k : ℕ} (hc : CriticalPair F x y k) :
    (F.filter (fun A => x ∉ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card =
      2 * (ground F).card + k := by
  have c1 := card_filter_split F (x ∈ ·) (y ∈ ·)
  have c2 := card_filter_split F (x ∉ ·) (y ∈ ·)
  have hB := freq_add_avoid F x
  have := hc.critical
  have := hc.card
  unfold freq at hB
  omega

/-- At a coordinate of a member avoiding `x` and `y`, deleting `C_y` from `F10` changes no miss
count. -/
theorem trim_cell10 {x y z : α} (hz : 0 < freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z) :
    ((F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y)).filter (z ∉ ·) =
      (F.filter (fun A => x ∈ A ∧ y ∉ A)).filter (z ∉ ·) :=
  filter_erase_not_mem (mem_avoidTop_of_freq_pos hz).2

/-- At a coordinate of a member avoiding `x` and `y`, deleting `C_x` from `F01` changes no miss
count. -/
theorem trim_cell01 {x y z : α} (hz : 0 < freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z) :
    ((F.filter (fun A => x ∉ A ∧ y ∈ A)).erase (avoidTop F x)).filter (z ∉ ·) =
      (F.filter (fun A => x ∉ A ∧ y ∈ A)).filter (z ∉ ·) :=
  filter_erase_not_mem (mem_avoidTop_of_freq_pos hz).1

/-- The union of a member of `F10` and a member of `F01` contains both coordinates. -/
theorem union_mem_both (hF : IsMinimum h F) {x y : α} {X Y : Finset α}
    (hX : X ∈ F.filter (fun A => x ∈ A ∧ y ∉ A)) (hY : Y ∈ F.filter (fun A => x ∉ A ∧ y ∈ A)) :
    X ∪ Y ∈ F.filter (fun A => x ∈ A ∧ y ∈ A) := by
  obtain ⟨hXF, hxX, -⟩ := mem_filter.1 hX
  obtain ⟨hYF, -, hyY⟩ := mem_filter.1 hY
  exact mem_filter.2 ⟨hF.counterexample.closed _ hXF _ hYF, mem_union_left _ hxX,
    mem_union_right _ hyY⟩

/-- The members avoiding `x` and `y` are closed under union. -/
theorem IsMinimum.unionClosed_cell00 (hF : IsMinimum h F) {x y : α} :
    UnionClosed (F.filter (fun A => x ∉ A ∧ y ∉ A)) :=
  hF.counterexample.closed.mono_filter _ fun A B hA hB => by
    simp only [mem_union, not_or]; exact ⟨⟨hA.1, hB.1⟩, hA.2, hB.2⟩

/-- **Low-weight finish.** With at least seven members avoiding `x` and `y`, their total size
exceeds `3 N00 + 3` (otherwise the low-weight lemma bounds `N00 ≤ 6`). -/
theorem IsMinimum.cell00_weight_gt (hF : IsMinimum h F) {x y : α}
    (h7 : 7 ≤ (F.filter (fun A => x ∉ A ∧ y ∉ A)).card) :
    3 * (F.filter (fun A => x ∉ A ∧ y ∉ A)).card + 3 <
      ∑ z ∈ ground F, freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z := by
  have hcl := hF.unionClosed_cell00 (x := x) (y := y)
  have hne : (F.filter (fun A => x ∉ A ∧ y ∉ A)).Nonempty := by rw [← card_pos]; omega
  have h3 : ∀ D ∈ F.filter (fun A => x ∉ A ∧ y ∉ A), 3 ≤ D.card := fun D hD =>
    hF.counterexample.three_le_card (mem_filter.1 hD).1
  rw [← sum_card_eq_sum_freq fun D hD => subset_ground (mem_filter.1 hD).1]
  by_contra hle
  have := card_le_six_of_low_weight hcl hne h3 (by omega)
  omega

/-- `⋃ F00 ⊆ ⋃ F`. -/
theorem ground_cell00_subset {x y : α} :
    ground (F.filter (fun A => x ∉ A ∧ y ∉ A)) ⊆ ground F := fun z hz => by
  obtain ⟨A, hA, hzA⟩ := mem_ground.1 hz
  exact mem_ground.2 ⟨A, (mem_filter.1 hA).1, hzA⟩

/-- The members avoiding `x` and `y` live on the other `n - 2` points. -/
theorem card_ground_cell00_add_two_le {x y : α} (hx : x ∈ ground F) (hy : y ∈ ground F)
    (hxy : x ≠ y) : (ground (F.filter (fun A => x ∉ A ∧ y ∉ A))).card + 2 ≤ (ground F).card := by
  have hsub : ground (F.filter (fun A => x ∉ A ∧ y ∉ A)) ⊆ ((ground F).erase x).erase y := by
    intro z hz
    obtain ⟨A, hA, hzA⟩ := mem_ground.1 hz
    obtain ⟨hAF, hxA, hyA⟩ := mem_filter.1 hA
    exact mem_erase.2 ⟨fun e => hyA (e ▸ hzA),
      mem_erase.2 ⟨fun e => hxA (e ▸ hzA), mem_ground.2 ⟨A, hAF, hzA⟩⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_erase_add_one (mem_erase.2 ⟨hxy.symm, hy⟩)
  have h3 := card_erase_add_one hx
  omega

/-- **The top of `F00`.** With `T00 = ⋃ F00`, the total size of `F00` is at least
`3 N00 + |T00| - 3` (`top_weight`). -/
theorem IsMinimum.cell00_top_weight (hF : IsMinimum h F) {x y : α}
    (hne : 0 < (F.filter (fun A => x ∉ A ∧ y ∉ A)).card) :
    3 * (F.filter (fun A => x ∉ A ∧ y ∉ A)).card +
        (ground (F.filter (fun A => x ∉ A ∧ y ∉ A))).card ≤
      ∑ z ∈ ground (F.filter (fun A => x ∉ A ∧ y ∉ A)),
        freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z + 3 := by
  rw [← sum_card_eq_sum_freq fun D hD => subset_ground hD]
  exact top_weight hF.unionClosed_cell00 (card_pos.1 hne) fun D hD =>
    hF.counterexample.three_le_card (mem_filter.1 hD).1

/-- **The top of `F00` with sparse triples** (`top_weight_of_triples`): if each point lies in at
most two three-element members of `F` (Vaughan's theorem), the total size `W` of `F00` satisfies
`12 N00 + |T00| ≤ 3W + 12`. -/
theorem IsMinimum.cell00_triple_weight (hF : IsMinimum h F) {x y : α}
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hne : 0 < (F.filter (fun A => x ∉ A ∧ y ∉ A)).card) :
    12 * (F.filter (fun A => x ∉ A ∧ y ∉ A)).card +
        (ground (F.filter (fun A => x ∉ A ∧ y ∉ A))).card ≤
      3 * ∑ z ∈ ground F, freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z + 12 := by
  rw [← sum_card_eq_sum_freq fun D hD => subset_ground (mem_filter.1 hD).1]
  exact top_weight_of_triples hF.unionClosed_cell00 (card_pos.1 hne)
    (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1)
    fun a => (card_le_card (filter_subset_filter _ (filter_subset _ F))).trans (htri a)

/-- With at least two members avoiding `x` and `y`, with sparse triples, the total size `W` of
`F00` satisfies `12 N00 ≤ 3W + 8`: `T00` has at least four points. -/
theorem IsMinimum.cell00_triple_weight_four (hF : IsMinimum h F) {x y : α}
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (h2 : 2 ≤ (F.filter (fun A => x ∉ A ∧ y ∉ A)).card) :
    12 * (F.filter (fun A => x ∉ A ∧ y ∉ A)).card ≤
      3 * ∑ z ∈ ground F, freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z + 8 := by
  have h4 := four_le_card_ground (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1)
    h2
  have := hF.cell00_triple_weight (x := x) (y := y) htri (by omega)
  omega

namespace BandPair

variable {x y : α} {k : ℕ}

/-- Deficit cancellation at `z`: `f10 + f01 + f00 + f11 ≤ n + 2 + k + f_S`. -/
theorem point (hp : BandPair F x y k) (hF : IsMinimum h F) {z : α} (hz : z ∈ ground F) :
    freq (F.filter (fun A => x ∈ A ∧ y ∉ A)) z + freq (F.filter (fun A => x ∉ A ∧ y ∈ A)) z +
        freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z + freq (F.filter (fun A => x ∈ A ∧ y ∈ A)) z ≤
      (ground F).card + 2 + k + freq (stair F x y) z := by
  have := hF.cells_deficit hp.x_mem hp.y_mem hp.ne hz
  have := hp.card
  omega

/-- `BandPair.point` with the singly-containing cells written through their miss counts:
`f00 + N10 + N01 + f11 ≤ n + 2 + k + f_S + a_z + b_z`. -/
theorem point_miss (hp : BandPair F x y k) (hF : IsMinimum h F) {z : α} (hz : z ∈ ground F) :
    freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z + (F.filter (fun A => x ∈ A ∧ y ∉ A)).card +
        (F.filter (fun A => x ∉ A ∧ y ∈ A)).card + freq (F.filter (fun A => x ∈ A ∧ y ∈ A)) z ≤
      (ground F).card + 2 + k + freq (stair F x y) z +
        ((F.filter (fun A => x ∈ A ∧ y ∉ A)).filter (z ∉ ·)).card +
        ((F.filter (fun A => x ∉ A ∧ y ∈ A)).filter (z ∉ ·)).card := by
  have := hp.point hF hz
  have := freq_add_avoid (F.filter (fun A => x ∈ A ∧ y ∉ A)) z
  have := freq_add_avoid (F.filter (fun A => x ∉ A ∧ y ∈ A)) z
  omega

/-- `C_y` is the maximum of `F10`. -/
theorem cy_mem (hp : BandPair F x y k) (hF : IsMinimum h F) :
    avoidTop F y ∈ F.filter (fun A => x ∈ A ∧ y ∉ A) :=
  hF.avoidTop_mem_cell hp.y_mem hp.ne hp.x_undom

/-- `C_x` is the maximum of `F01`. -/
theorem cx_mem (hp : BandPair F x y k) (hF : IsMinimum h F) :
    avoidTop F x ∈ F.filter (fun A => x ∉ A ∧ y ∈ A) :=
  mem_filter.2 ⟨hF.avoidTop_mem x, not_mem_avoidTop x, hp.y_undom x hp.x_mem hp.ne⟩

theorem stair_subset_both (hp : BandPair F x y k) (hF : IsMinimum h F) :
    stair F x y ⊆ F.filter (fun A => x ∈ A ∧ y ∈ A) := fun _ hA =>
  mem_filter.2 ⟨hF.stair_subset hA, mem_of_mem_stair hp.x_mem hp.y_mem hp.x_undom hp.y_undom hA⟩

/-- With `N11 = n - 1` the members containing both coordinates are the staircase. -/
theorem both_eq_stair (hp : BandPair F x y k) (hF : IsMinimum h F)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card) :
    F.filter (fun A => x ∈ A ∧ y ∈ A) = stair F x y := by
  have := hF.card_stair hp.x_mem hp.y_mem hp.ne
  exact (eq_of_subset_of_card_le (hp.stair_subset_both hF) (by omega)).symm

/-- With `N11 = n` the members containing both coordinates are the staircase and one more
member `E`. -/
theorem exists_both_eq_insert (hp : BandPair F x y k) (hF : IsMinimum h F)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card = (ground F).card) :
    ∃ E, E ∉ stair F x y ∧ F.filter (fun A => x ∈ A ∧ y ∈ A) = insert E (stair F x y) := by
  have hsub := hp.stair_subset_both hF
  have hS := hF.card_stair hp.x_mem hp.y_mem hp.ne
  have hc := card_sdiff_add_card_eq_card hsub
  obtain ⟨E, hE⟩ := card_eq_one.1
    (show (F.filter (fun A => x ∈ A ∧ y ∈ A) \ stair F x y).card = 1 by omega)
  have hEm : E ∈ F.filter (fun A => x ∈ A ∧ y ∈ A) \ stair F x y := by
    rw [hE]; exact mem_singleton_self E
  refine ⟨E, (mem_sdiff.1 hEm).2, ?_⟩
  ext A
  rw [mem_insert]
  constructor
  · intro hA
    by_cases hAS : A ∈ stair F x y
    · exact Or.inr hAS
    · left
      have : A ∈ F.filter (fun A => x ∈ A ∧ y ∈ A) \ stair F x y := mem_sdiff.2 ⟨hA, hAS⟩
      rw [hE] at this
      exact mem_singleton.1 this
  · rintro (rfl | hA)
    · exact (mem_sdiff.1 hEm).1
    · exact hsub hA

/-- A pair `(X, Y)`, `X ∈ F10`, whose union is a staircase member leaves at most two points
uncovered (the cross-complement bound). -/
theorem pair_le_two (hp : BandPair F x y k) (hF : IsMinimum 6 F)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ (ground F).card + 3) {X Y : Finset α}
    (hX : X ∈ F.filter (fun A => x ∈ A ∧ y ∉ A)) (hS : X ∪ Y ∈ stair F x y) :
    ((ground F).filter (fun z => z ∉ X ∧ z ∉ Y)).card ≤ 2 := by
  obtain ⟨hXF, hxX, hyX⟩ := mem_filter.1 hX
  refine le_trans (card_le_card fun z hz => ?_)
    (hF.cross_card_le_of_stair hp.x_mem hp.y_mem hp.ne hp.x_undom hp.y_undom h11 hXF hxX hyX hS)
  obtain ⟨hzU, hz1, hz2⟩ := mem_filter.1 hz
  exact mem_sdiff.2 ⟨hzU, by rw [mem_union, not_or]; exact ⟨hz1, hz2⟩⟩

end BandPair

end FranklHeightSix
