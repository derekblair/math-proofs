import MathProofs.FranklHeightSix.Band.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Size bands: the regular cases (`EXCLUDE-NEXT.md`, `EXCLUDE-S3.md`)

For a critical `x` and its partner `y` with `|F| = 4n + 2k`, four of the cases close by averaging
over trimmed fibres and the cross-complement bound. Write `W` for the total size of `F00` and
`T00 = ⋃ F00`, a set of `m ≤ n - 2` points.

* `(N11, N01) = (n - 1, n + k + 1)` (`BandPair.not_caseA`): `F11` is the staircase. Both fibres,
  trimmed to `n + k` members, give `(n + k) f00(z) ≤ a_z b_z`, so `W ≤ 2(n + k) ≤ 3 N00 + 3`
  when `2k ≤ n`, against the low-weight lemma.
* `(N11, N01) = (n - 1, n + k)` (`BandPair.not_caseB`): only `F10` is trimmed, and
  `(n + k) f00(z) ≤ a_z b_z + (n + k)` at the points of `T00` gives `W ≤ 2(n + k) + m`. The top
  `T00` is a member of `F00`, so `W ≥ 3n + m - 3` (`top_weight`), impossible when `2k + 4 ≤ n`.
* `(N11, N01) = (n - 1, n + k - 1)`, so `N00 = n + 1` (`BandPair.not_caseD`, for `k ≤ 3`):
  trimming `C_y` and any other member `A` of `F10` gives `W ≤ 2(n + k - 1) + m + |T00 \ A|`. With
  `W ≥ 3n + m` every such `A` meets `T00` in at most `2k - 4 ≤ 2` points. A member `G` of `F00`
  has three points, so `G ∪ A` is `C_y`. Hence `G ↦ G ∩ A` is injective and `N00 ≤ 4`.
* `(N11, N01) = (n, n + k)` with `F11 = S ∪ {E}` and `|U \ E| ≤ c` (`BandPair.not_caseC`): both
  fibres trimmed to `R = n + k - 1` members, `R f00(z) ≤ a_z b_z + R [z ∉ E]`, and every pair
  leaves at most `c` points uncovered, so `W ≤ cR + |U \ E| ≤ 3 N00 + 3` under the hypothesis
  `harith`, against the low-weight lemma.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x y : α} {k : ℕ}

namespace BandPair

/-- Case `(N11, N01) = (n - 1, n + k + 1)`. -/
theorem not_caseA (hp : BandPair F x y k) (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card)
    (hk : 2 * k ≤ (ground F).card)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card)
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k + 1)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + k + 1)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card + 1 = (ground F).card) : False := by
  have hS := hp.both_eq_stair hF h11
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hx01 := card_erase_add_one (hp.cx_mem hF)
  have hW := avg_bound (V := ground F) (c := 2)
    (P := (F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y))
    (Q := (F.filter (fun A => x ∉ A ∧ y ∈ A)).erase (avoidTop F x)) (r := (ground F).card + k)
    (freq (F.filter (fun A => x ∉ A ∧ y ∉ A))) (fun _ => 0) (by omega) (by omega) (by omega)
    (fun z hz hpos => by
      rw [trim_cell10 hpos, trim_cell01 hpos]
      have := hp.point_miss hF hz
      rw [hS] at this
      omega)
    (fun X hX Y hY => hp.pair_le_two hF (by omega) (mem_of_mem_erase hX)
      (by rw [← hS]; exact union_mem_both hF (mem_of_mem_erase hX) (mem_of_mem_erase hY)))
  have hgt := hF.cell00_weight_gt (x := x) (y := y) (by omega)
  simp only [sum_const_zero, add_zero] at hW
  omega

/-- Case `(N11, N01) = (n - 1, n + k)`, for `2k + 4 ≤ n`. -/
theorem not_caseB (hp : BandPair F x y k) (hF : IsMinimum 6 F) (hk : 2 * k + 4 ≤ (ground F).card)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card)
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k + 1)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + k)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card) : False := by
  have hS := hp.both_eq_stair hF h11
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hW := avg_bound (V := ground (F.filter (fun A => x ∉ A ∧ y ∉ A))) (c := 2)
    (P := (F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y))
    (Q := F.filter (fun A => x ∉ A ∧ y ∈ A)) (r := (ground F).card + k)
    (freq (F.filter (fun A => x ∉ A ∧ y ∉ A))) (fun _ => 1) (by omega) (by omega) (by omega)
    (fun z hz hpos => by
      rw [trim_cell10 hpos]
      have := hp.point_miss hF (ground_cell00_subset hz)
      rw [hS] at this
      omega)
    (fun X hX Y hY => by
      refine le_trans (card_le_card fun z hz => ?_)
        (hp.pair_le_two hF (by omega) (mem_of_mem_erase hX)
          (by rw [← hS]; exact union_mem_both hF (mem_of_mem_erase hX) hY))
      obtain ⟨hzV, hz⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨ground_cell00_subset hzV, hz⟩)
  have htop := hF.cell00_top_weight (x := x) (y := y) (by omega)
  simp only [sum_const, smul_eq_mul, mul_one] at hW
  omega

/-- Case `(N11, N01) = (n - 1, n + k - 1)`, so `N00 = n + 1`, for `k ≤ 3` (`s4/EXCLUDE-S4.md`,
`q = 2`). -/
theorem not_caseD (hp : BandPair F x y k) (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card)
    (hk : k ≤ 3) (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card)
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k + 1)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card + 1 = (ground F).card + k)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card + 1) : False := by
  have hS := hp.both_eq_stair hF h11
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hm := card_ground_cell00_add_two_le (F := F) hp.x_mem hp.y_mem hp.ne
  have htop := hF.cell00_top_weight (x := x) (y := y) (by omega)
  -- every member of `F10` other than `C_y` meets `T00` in at most two points
  have key : ∀ A ∈ (F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y),
      ((ground (F.filter (fun A => x ∉ A ∧ y ∉ A))).filter (· ∈ A)).card ≤ 2 := by
    intro A hA
    have hA1 := card_erase_add_one hA
    have hW := avg_bound (V := ground (F.filter (fun A => x ∉ A ∧ y ∉ A))) (c := 2)
      (P := ((F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y)).erase A)
      (Q := F.filter (fun A => x ∉ A ∧ y ∈ A)) (r := (ground F).card + k - 1)
      (freq (F.filter (fun A => x ∉ A ∧ y ∉ A))) (fun z => if z ∈ A then 1 else 2)
      (by omega) (by omega) (by omega)
      (fun z hz hpos => by
        have := hp.point_miss hF (ground_cell00_subset hz)
        rw [hS] at this
        have hmiss :
            ((((F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y)).erase A).filter
                (z ∉ ·)).card + (if z ∈ A then 0 else 1) =
              ((F.filter (fun A => x ∈ A ∧ y ∉ A)).filter (z ∉ ·)).card := by
          rw [filter_erase, ← trim_cell10 hpos]
          split_ifs with hzA
          · have hA' : A ∉ ((F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y)).filter
                (z ∉ ·) := fun h => (mem_filter.1 h).2 hzA
            rw [erase_eq_of_notMem hA', add_zero]
          · exact card_erase_add_one (mem_filter.2 ⟨hA, hzA⟩)
        split_ifs at hmiss ⊢ <;> omega)
      (fun X hX Y hY => by
        have hX' := mem_of_mem_erase (mem_of_mem_erase hX)
        refine le_trans (card_le_card fun z hz => ?_)
          (hp.pair_le_two hF (by omega) hX' (by rw [← hS]; exact union_mem_both hF hX' hY))
        obtain ⟨hzV, hz⟩ := mem_filter.1 hz
        exact mem_filter.2 ⟨ground_cell00_subset hzV, hz⟩)
    simp only [sum_ite, sum_const, smul_eq_mul, mul_one] at hW
    have hsplit : ((ground (F.filter (fun A => x ∉ A ∧ y ∉ A))).filter (· ∈ A)).card +
        ((ground (F.filter (fun A => x ∉ A ∧ y ∉ A))).filter (fun z => ¬ z ∈ A)).card =
          (ground (F.filter (fun A => x ∉ A ∧ y ∉ A))).card :=
      card_filter_add_card_filter_not _
    omega
  obtain ⟨A₀, hA₀⟩ : ((F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y)).Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨hA₀F, hxA₀, hyA₀⟩ := mem_filter.1 (mem_of_mem_erase hA₀)
  -- so every member avoiding `x` and `y` completes `A₀` to `C_y`
  have hfull : ∀ G ∈ F.filter (fun A => x ∉ A ∧ y ∉ A), G ∪ A₀ = avoidTop F y := by
    intro G hG
    obtain ⟨hGF, -, hyG⟩ := mem_filter.1 hG
    by_contra hne
    have hmem : G ∪ A₀ ∈ (F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y) :=
      mem_erase.2 ⟨hne, mem_filter.2 ⟨hF.counterexample.closed G hGF A₀ hA₀F,
        mem_union_right _ hxA₀, by rw [mem_union, not_or]; exact ⟨hyG, hyA₀⟩⟩⟩
    have h2 := key _ hmem
    have h3 := hF.counterexample.three_le_card hGF
    have := card_le_card (show G ⊆ (ground (F.filter (fun A => x ∉ A ∧ y ∉ A))).filter
        (· ∈ G ∪ A₀) from fun z hz => mem_filter.2 ⟨subset_ground hG hz, mem_union_left _ hz⟩)
    omega
  -- and `G ↦ G ∩ A₀` is injective on `F00`, which therefore has at most four members
  have hinj : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card ≤
      ((ground (F.filter (fun A => x ∉ A ∧ y ∉ A))).filter (· ∈ A₀)).powerset.card := by
    refine card_le_card_of_injOn (fun G => G ∩ A₀) (fun G hG => ?_) fun G hG G' hG' he => ?_
    · rw [mem_coe, mem_powerset]
      intro z hz
      obtain ⟨hzG, hzA⟩ := mem_inter.1 hz
      exact mem_filter.2 ⟨subset_ground (mem_coe.1 hG) hzG, hzA⟩
    · have e1 := hfull G (mem_coe.1 hG)
      have e2 := hfull G' (mem_coe.1 hG')
      ext z
      by_cases hz : z ∈ A₀
      · have := congrArg (z ∈ ·) he
        simp only [mem_inter, hz, and_true, eq_iff_iff] at this
        exact this
      · constructor
        · intro hzG
          have : z ∈ G' ∪ A₀ := by rw [e2, ← e1]; exact mem_union_left _ hzG
          exact (mem_union.1 this).resolve_right hz
        · intro hzG
          have : z ∈ G ∪ A₀ := by rw [e1, ← e2]; exact mem_union_left _ hzG
          exact (mem_union.1 this).resolve_right hz
  rw [card_powerset] at hinj
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (key A₀ hA₀)
  norm_num at this
  omega

/-- Case `(N11, N01) = (n, n + k)` with an extra member `E` missing at most `c` points, `c ≥ 2`,
when `cR + |U \ E| ≤ 3n + 3` for the trimmed size `R = n + k - 1`. -/
theorem not_caseC (hp : BandPair F x y k) (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card)
    {E : Finset α} (hEn : E ∉ stair F x y)
    (hboth : F.filter (fun A => x ∈ A ∧ y ∈ A) = insert E (stair F x y))
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + k)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card)
    {R c : ℕ} (hR : R + 1 = (ground F).card + k) (h2c : 2 ≤ c) (hb : (ground F \ E).card ≤ c)
    (harith : c * R + (ground F \ E).card ≤ 3 * (ground F).card + 3) : False := by
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hx01 := card_erase_add_one (hp.cx_mem hF)
  have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ (ground F).card + 3 := by
    rw [hboth, card_insert_of_notMem hEn]
    have := hF.card_stair hp.x_mem hp.y_mem hp.ne
    omega
  have hW := avg_bound (V := ground F) (c := c)
    (P := (F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y))
    (Q := (F.filter (fun A => x ∉ A ∧ y ∈ A)).erase (avoidTop F x)) (r := R)
    (freq (F.filter (fun A => x ∉ A ∧ y ∉ A))) (fun z => if z ∈ E then 0 else 1)
    (by omega) (by omega) (by omega)
    (fun z hz hpos => by
      rw [trim_cell10 hpos, trim_cell01 hpos]
      have := hp.point_miss hF hz
      rw [hboth, freq_insert hEn] at this
      split_ifs at this ⊢ <;> omega)
    (fun X hX Y hY => by
      rcases mem_insert.1 (hboth ▸ union_mem_both hF (mem_of_mem_erase hX)
          (mem_of_mem_erase hY)) with h | h
      · refine le_trans (card_le_card fun z hz => ?_) hb
        obtain ⟨hzU, hz1, hz2⟩ := mem_filter.1 hz
        refine mem_sdiff.2 ⟨hzU, fun hzE => ?_⟩
        rw [← h] at hzE
        rcases mem_union.1 hzE with h' | h'
        · exact hz1 h'
        · exact hz2 h'
      · exact (hp.pair_le_two hF h11 (mem_of_mem_erase hX) h).trans h2c)
  have hsum : ∑ z ∈ ground F, (if z ∈ E then 0 else 1) = (ground F \ E).card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  rw [hsum] at hW
  have hgt := hF.cell00_weight_gt (x := x) (y := y) (by omega)
  omega

end BandPair

end FranklHeightSix
