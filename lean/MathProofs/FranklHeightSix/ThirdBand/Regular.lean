import MathProofs.FranklHeightSix.ThirdBand.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The third band: the regular cases (`EXCLUDE-NEXT.md`)

For a critical `x` and its partner `y` with `|F| = 4n + 2`, three of the cases close by averaging
over trimmed fibres, the cross-complement bound and the low-weight lemma. Write `W` for the total
size of `F00`.

* `(N11, N01) = (n - 1, n + 2)` (`ThirdPair.not_caseA`): `F11` is the staircase. Both fibres,
  trimmed to `n + 1` members, give `(n + 1) f00(z) ≤ a_z b_z`, so `W ≤ 2(n + 1) ≤ 3 N00 + 3`.
* `(N11, N01) = (n - 1, n + 1)` (`ThirdPair.not_caseB`): only `F10` is trimmed, and
  `(n + 1) f00(z) ≤ a_z b_z + (n + 1)` gives `W ≤ 3n + 2 ≤ 3 N00 + 3`.
* `(N11, N01) = (n, n + 1)` with `F11 = S ∪ {E}` and `|U \ E| ≤ 3` (`ThirdPair.not_caseC`): both
  fibres trimmed to `n` members, `n f00(z) ≤ a_z b_z + n [z ∉ E]`, and every pair leaves at most
  three points uncovered, so `W ≤ 3n + 3 = 3 N00 + 3`.

In each case the low-weight lemma then bounds `N00 ≤ 6`, against `n ≥ 8`.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x y : α}

namespace ThirdPair

/-- Case `(N11, N01) = (n - 1, n + 2)`. -/
theorem not_caseA (hp : ThirdPair F x y) (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card)
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + 2)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + 2)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card + 1 = (ground F).card) : False := by
  have hS := hp.both_eq_stair hF h11
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hx01 := card_erase_add_one (hp.cx_mem hF)
  have hW := avg_bound (V := ground F) (c := 2)
    (P := (F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y))
    (Q := (F.filter (fun A => x ∉ A ∧ y ∈ A)).erase (avoidTop F x)) (r := (ground F).card + 1)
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

/-- Case `(N11, N01) = (n - 1, n + 1)`. -/
theorem not_caseB (hp : ThirdPair F x y) (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card)
    (h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + 1 = (ground F).card)
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + 2)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + 1)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card) : False := by
  have hS := hp.both_eq_stair hF h11
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hW := avg_bound (V := ground F) (c := 2)
    (P := (F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y))
    (Q := F.filter (fun A => x ∉ A ∧ y ∈ A)) (r := (ground F).card + 1)
    (freq (F.filter (fun A => x ∉ A ∧ y ∉ A))) (fun _ => 1) (by omega) (by omega) (by omega)
    (fun z hz hpos => by
      rw [trim_cell10 hpos]
      have := hp.point_miss hF hz
      rw [hS] at this
      omega)
    (fun X hX Y hY => hp.pair_le_two hF (by omega) (mem_of_mem_erase hX)
      (by rw [← hS]; exact union_mem_both hF (mem_of_mem_erase hX) hY))
  have hgt := hF.cell00_weight_gt (x := x) (y := y) (by omega)
  simp only [sum_const, smul_eq_mul, mul_one] at hW
  omega

/-- Case `(N11, N01) = (n, n + 1)` with an extra member `E` missing at most three points. -/
theorem not_caseC (hp : ThirdPair F x y) (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card)
    {E : Finset α} (hEn : E ∉ stair F x y)
    (hboth : F.filter (fun A => x ∈ A ∧ y ∈ A) = insert E (stair F x y))
    (h10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + 1)
    (h01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + 1)
    (h00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card)
    (hb : (ground F \ E).card ≤ 3) : False := by
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hx01 := card_erase_add_one (hp.cx_mem hF)
  have h11 : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ (ground F).card + 3 := by
    rw [hboth, card_insert_of_notMem hEn]
    have := hF.card_stair hp.x_mem hp.y_mem hp.ne
    omega
  have hW := avg_bound (V := ground F) (c := 3)
    (P := (F.filter (fun A => x ∈ A ∧ y ∉ A)).erase (avoidTop F y))
    (Q := (F.filter (fun A => x ∉ A ∧ y ∈ A)).erase (avoidTop F x)) (r := (ground F).card)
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
      · exact (hp.pair_le_two hF h11 (mem_of_mem_erase hX) h).trans (by norm_num))
  have hsum : ∑ z ∈ ground F, (if z ∈ E then 0 else 1) = (ground F \ E).card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  rw [hsum] at hW
  have hgt := hF.cell00_weight_gt (x := x) (y := y) (by omega)
  omega

end ThirdPair

end FranklHeightSix
