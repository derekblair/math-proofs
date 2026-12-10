import MathProofs.FranklHeightSix.Band.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Size bands: the regular cases (`EXCLUDE-NEXT.md`, `EXCLUDE-S3.md`)

For a critical `x` and its partner `y` with `|F| = 4n + 2k`, three of the cases close by averaging
over trimmed fibres, the cross-complement bound and the low-weight lemma. Write `W` for the total
size of `F00`.

* `(N11, N01) = (n - 1, n + k + 1)` (`BandPair.not_caseA`): `F11` is the staircase. Both fibres,
  trimmed to `n + k` members, give `(n + k) f00(z) ≤ a_z b_z`, so `W ≤ 2(n + k) ≤ 3 N00 + 3`
  when `2k ≤ n`.
* `(N11, N01) = (n - 1, n + k)` (`BandPair.not_caseB`): only `F10` is trimmed, and
  `(n + k) f00(z) ≤ a_z b_z + (n + k)` at the `n - 2` points other than `x, y` gives
  `W ≤ 3n + 2k - 2 ≤ 3 N00 + 3` when `k ≤ 2`.
* `(N11, N01) = (n, n + k)` with `F11 = S ∪ {E}` and `|U \ E| ≤ c` (`BandPair.not_caseC`): both
  fibres trimmed to `R = n + k - 1` members, `R f00(z) ≤ a_z b_z + R [z ∉ E]`, and every pair
  leaves at most `c` points uncovered, so `W ≤ cR + |U \ E| ≤ 3 N00 + 3` under the hypothesis
  `harith`.

In each case the low-weight lemma then bounds `N00 ≤ 6`, against `n ≥ 8`.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x y : α} {k : ℕ}

/-- Members avoiding `x` and `y` contain neither. -/
theorem freq_cell00_eq_zero {z : α} (hz : z = x ∨ z = y) :
    freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z = 0 := by
  unfold freq
  rw [card_eq_zero, filter_eq_empty_iff]
  intro A hA hzA
  obtain ⟨-, hxA, hyA⟩ := mem_filter.1 hA
  rcases hz with rfl | rfl
  · exact hxA hzA
  · exact hyA hzA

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

/-- Case `(N11, N01) = (n - 1, n + k)`, for `k ≤ 2`. -/
theorem not_caseB (hp : BandPair F x y k) (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card)
    (hk : k ≤ 2) (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card)
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k + 1)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + k)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card) : False := by
  have hS := hp.both_eq_stair hF h11
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hV : ((ground F).erase x).erase y ⊆ ground F := (erase_subset _ _).trans (erase_subset _ _)
  have hW := avg_bound (V := ((ground F).erase x).erase y) (c := 2)
    (P := (F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y))
    (Q := F.filter (fun A => x ∉ A ∧ y ∈ A)) (r := (ground F).card + k)
    (freq (F.filter (fun A => x ∉ A ∧ y ∉ A))) (fun _ => 1) (by omega) (by omega) (by omega)
    (fun z hz hpos => by
      rw [trim_cell10 hpos]
      have := hp.point_miss hF (hV hz)
      rw [hS] at this
      omega)
    (fun X hX Y hY => by
      refine le_trans (card_le_card fun z hz => ?_)
        (hp.pair_le_two hF (by omega) (mem_of_mem_erase hX)
          (by rw [← hS]; exact union_mem_both hF (mem_of_mem_erase hX) hY))
      obtain ⟨hzV, hz⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨hV hzV, hz⟩)
  have hsum : ∑ z ∈ ((ground F).erase x).erase y, freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z =
      ∑ z ∈ ground F, freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z := by
    refine sum_subset hV fun z hzU hz => freq_cell00_eq_zero ?_
    by_contra hne
    rw [not_or] at hne
    exact hz (mem_erase.2 ⟨hne.2, mem_erase.2 ⟨hne.1, hzU⟩⟩)
  have hcard : (((ground F).erase x).erase y).card + 2 = (ground F).card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hp.ne.symm, hp.y_mem⟩), card_erase_of_mem hp.x_mem]
    omega
  rw [hsum] at hW
  have hgt := hF.cell00_weight_gt (x := x) (y := y) (by omega)
  simp only [sum_const, smul_eq_mul, mul_one] at hW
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
