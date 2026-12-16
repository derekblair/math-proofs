import MathProofs.FranklHeightSix.CrossBound
import MathProofs.FranklHeightSix.LowWeight
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first two size bands (`EXCLUDE-FLOOR.md`)

Assuming the height-five theorem, a minimum counterexample `F` of height at most six on `n`
points has `|F| ≥ 4n + 2`: the two values `|F| = 4n - 2` and `|F| = 4n` left open by Tian's
`|F| ≥ 4n - 2` are excluded.

Suppose `|F| ≤ 4n` and take a floor pair `x, y` (`IsMinimum.exists_floorPair`). Write `r` for
the common size of the cells `F10` (containing `x`, not `y`) and `F01`, and `F00` for the
`n - 1` members avoiding both. For a coordinate `z ≠ x, y` let `a_z`, `b_z` count the members of
`F10`, `F01` missing `z`. The cell identity and deficit cancellation give
`f00(z) + r ≤ 1 + a_z + b_z`, hence `r · f00(z) ≤ a_z b_z + r` (as `(r - a_z)(r - b_z) ≥ 0`).
Double counting over pairs `(X, Y) ∈ F10 × F01` gives `∑ a_z b_z = ∑ |U \ (X ∪ Y)| ≤ 2r²` by the
cross-complement bound. So the total size `W` of `F00` satisfies `W ≤ 2r + n - 2 ≤ 3(n - 1) + 3`,
and the low-weight lemma bounds `n - 1 = |F00| ≤ 6`. But the height-five theorem forces `n ≥ 8`.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-- Double counting: the total size of a family of subsets of `V` is the sum over `V` of the
frequencies. -/
theorem sum_card_eq_sum_freq {G : Finset (Finset α)} {V : Finset α} (hV : ∀ D ∈ G, D ⊆ V) :
    ∑ D ∈ G, D.card = ∑ z ∈ V, freq G z := by
  unfold freq
  rw [show (∑ z ∈ V, (G.filter (z ∈ ·)).card) = ∑ D ∈ G, (V.filter (· ∈ D)).card from
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun z D => z ∈ D)]
  refine sum_congr rfl fun D hD => ?_
  rw [filter_mem_eq_inter, inter_eq_right.2 (hV D hD)]

/-- Double counting: summing over `z` the number of pairs `(X, Y)` both missing `z` counts, for
each pair, the points of `V` it leaves uncovered. -/
theorem sum_mul_avoid_eq (A B : Finset (Finset α)) (V : Finset α) :
    ∑ z ∈ V, (A.filter (z ∉ ·)).card * (B.filter (z ∉ ·)).card =
      ∑ P ∈ A ×ˢ B, (V.filter (fun z => z ∉ P.1 ∧ z ∉ P.2)).card := by
  have h1 : ∀ z, (A.filter (z ∉ ·)).card * (B.filter (z ∉ ·)).card =
      ((A ×ˢ B).filter (fun P => z ∉ P.1 ∧ z ∉ P.2)).card := by
    intro z; rw [← card_product, ← filter_product]
  simp_rw [h1]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun z (P : Finset α × Finset α) => z ∉ P.1 ∧ z ∉ P.2)

/-- `r · f ≤ a b + r` from `f + r ≤ 1 + a + b` with `a, b ≤ r`: the integer form of
`α + β - 1 ≤ αβ` for `α = a/r`, `β = b/r`. -/
theorem mul_le_of_cells {r f a b : ℕ} (h : f + r ≤ 1 + a + b) (ha : a ≤ r) (hb : b ≤ r) :
    r * f ≤ a * b + r := by
  have hab : r * a + r * b ≤ r * r + a * b := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
    have : u * b ≤ u * (a + u) := Nat.mul_le_mul_left u hb
    nlinarith
  have hr : r * (f + r) ≤ r * (1 + a + b) := Nat.mul_le_mul_left r h
  nlinarith

variable (hF : IsMinimum 6 F)
include hF

/-- **Averaging** (`EXCLUDE-FLOOR.md`, first display of "The low-weight contradiction"): for a
floor pair, the members avoiding both `x` and `y` have total size `W ≤ 2r + n - 2`, where `r`
is the size of the cell of members containing `x` but not `y`. -/
theorem IsMinimum.floor_weight {x y : α} (hp : FloorPair F x y) :
    ∑ D ∈ F.filter (fun A => x ∉ A ∧ y ∉ A), D.card + 2 ≤
      2 * (F.filter (fun A => x ∈ A ∧ y ∉ A)).card + (ground F).card := by
  obtain ⟨h01, h00, hcard⟩ := hF.floor_cells hp
  set F10 := F.filter (fun A => x ∈ A ∧ y ∉ A) with hF10
  set F01 := F.filter (fun A => x ∉ A ∧ y ∈ A) with hF01
  set F00 := F.filter (fun A => x ∉ A ∧ y ∉ A) with hF00
  set V := ((ground F).erase x).erase y with hVdef
  have hV : V.card + 2 = (ground F).card := by
    rw [hVdef, card_erase_of_mem (mem_erase.2 ⟨hp.ne.symm, hp.y_mem⟩),
      card_erase_of_mem hp.x_mem]
    have : 2 ≤ (ground F).card := by
      have := card_le_card (show ({x, y} : Finset α) ⊆ ground F by
        intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact hp.x_mem
        · rw [mem_singleton.1 hz]; exact hp.y_mem)
      rwa [card_pair hp.ne] at this
    omega
  -- `W` as a sum of frequencies over `V`
  have hW : ∑ D ∈ F00, D.card = ∑ z ∈ V, freq F00 z := by
    refine sum_card_eq_sum_freq fun D hD => ?_
    obtain ⟨hDF, hxD, hyD⟩ := by simpa [hF00, and_assoc] using hD
    intro z hz
    exact mem_erase.2 ⟨fun e => hyD (e ▸ hz), mem_erase.2 ⟨fun e => hxD (e ▸ hz),
      subset_ground hDF hz⟩⟩
  -- the cross sum is at most `2r²`
  have hcross : ∑ z ∈ V, (F10.filter (z ∉ ·)).card * (F01.filter (z ∉ ·)).card ≤
      (F10 ×ˢ F01).card * 2 := by
    rw [sum_mul_avoid_eq]
    refine (sum_le_card_nsmul _ _ 2 fun P hP => ?_).trans (by rw [smul_eq_mul])
    obtain ⟨hX, hY⟩ := mem_product.1 hP
    obtain ⟨hXF, hxX, hyX⟩ := by simpa [hF10, and_assoc] using hX
    obtain ⟨hYF, -, hyY⟩ := by simpa [hF01, and_assoc] using hY
    refine le_trans (card_le_card fun z hz => ?_) (hF.cross_card_le hp hXF hxX hyX hYF hyY)
    obtain ⟨hzV, hz1, hz2⟩ := mem_filter.1 hz
    exact mem_sdiff.2 ⟨mem_of_mem_erase (mem_of_mem_erase hzV), by
      rw [mem_union, not_or]; exact ⟨hz1, hz2⟩⟩
  rw [card_product, h01] at hcross
  -- the pointwise bound `r · f00(z) ≤ a_z b_z + r`
  have hpt : ∀ z ∈ V, F10.card * freq F00 z ≤
      (F10.filter (z ∉ ·)).card * (F01.filter (z ∉ ·)).card + F10.card := by
    intro z hz
    have hzg : z ∈ ground F := mem_of_mem_erase (mem_of_mem_erase hz)
    -- the cell identity for `z`
    have c4 := card_four_cells (F.filter (z ∈ ·)) x y
    have e11 : ((F.filter (z ∈ ·)).filter (fun A => x ∈ A ∧ y ∈ A)).card =
        freq (stair F x y) z := by unfold freq; rw [filter_comm, hp.both]
    have e10 : ((F.filter (z ∈ ·)).filter (fun A => x ∈ A ∧ y ∉ A)).card = freq F10 z := by
      unfold freq; rw [filter_comm, ← hF10]
    have e01 : ((F.filter (z ∈ ·)).filter (fun A => x ∉ A ∧ y ∈ A)).card = freq F01 z := by
      unfold freq; rw [filter_comm, ← hF01]
    have e00 : ((F.filter (z ∈ ·)).filter (fun A => x ∉ A ∧ y ∉ A)).card = freq F00 z := by
      unfold freq; rw [filter_comm, ← hF00]
    rw [e11, e10, e01, e00] at c4
    have hfz : freq F z = (F.filter (z ∈ ·)).card := rfl
    -- the singly-containing cells, and deficit cancellation at `z`
    have ha := freq_add_avoid F10 z
    have hb := freq_add_avoid F01 z
    have hdef := hF.stair_deficit hp.x_mem hp.y_mem hp.ne hzg
    exact mul_le_of_cells (by omega) (card_filter_le _ _) (by rw [← h01]; exact card_filter_le _ _)
  -- summing
  have hsum : F10.card * ∑ z ∈ V, freq F00 z ≤
      ∑ z ∈ V, (F10.filter (z ∉ ·)).card * (F01.filter (z ∉ ·)).card + V.card * F10.card := by
    rw [mul_sum]
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul]
  rw [← hW] at hsum
  -- divide by `r > 0`
  have htian := hF.tian_bound
  have hr : 0 < F10.card := by omega
  refine Nat.le_of_mul_le_mul_left (a := ∑ D ∈ F00, D.card + 2) ?_ hr
  calc F10.card * (∑ D ∈ F00, D.card + 2)
      = F10.card * ∑ D ∈ F00, D.card + 2 * F10.card := by ring
    _ ≤ F10.card * F10.card * 2 + V.card * F10.card + 2 * F10.card := by omega
    _ = F10.card * (2 * F10.card + (ground F).card) := by rw [← hV]; ring

omit hF in
/-- **Floor exclusion** (`EXCLUDE-FLOOR.md`, Theorem): assuming the height-five theorem, every
minimum counterexample of height at most six on `n` points has at least `4n + 2` members. -/
theorem IsMinimum.four_mul_add_two_le (H5 : HeightFive) {F : Finset (Finset ℕ)}
    (hF : IsMinimum 6 F) : 4 * (ground F).card + 2 ≤ F.card := by
  by_contra hlt
  have heven := hF.even_card
  have hsmall : F.card ≤ 4 * (ground F).card := by omega
  obtain ⟨x, y, hp⟩ := hF.exists_floorPair hsmall
  obtain ⟨-, h00, hcard⟩ := hF.floor_cells hp
  have hW := hF.floor_weight hp
  have h8 := hF.counterexample.eight_le_ground H5
  -- the members avoiding `x` and `y` form a low-weight union-closed family
  have hcl : UnionClosed (F.filter (fun A => x ∉ A ∧ y ∉ A)) :=
    hF.counterexample.closed.mono_filter _ fun A B hA hB => by
      simp only [mem_union, not_or]; exact ⟨⟨hA.1, hB.1⟩, hA.2, hB.2⟩
  have hne : (F.filter (fun A => x ∉ A ∧ y ∉ A)).Nonempty := by rw [← card_pos]; omega
  have h3 : ∀ D ∈ F.filter (fun A => x ∉ A ∧ y ∉ A), 3 ≤ D.card := fun D hD =>
    hF.counterexample.three_le_card (mem_filter.1 hD).1
  have hle := card_le_six_of_low_weight hcl hne h3 (by omega)
  omega

end FranklHeightSix
