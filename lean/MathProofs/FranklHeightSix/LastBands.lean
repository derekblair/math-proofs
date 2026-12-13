import MathProofs.FranklHeightSix.SixthBand
import MathProofs.FranklHeightSix.Band.OneOne
import MathProofs.FranklHeightSix.Band.TwoZero

/-!
# The last two bands: two large cross unions (`s4/EXCLUDE-S4.md`, `s5/EXCLUDE-S5.md`)

Take the bands `|F| = 4n + 2k` with `k = 3, 4`, on `n ≥ 13` points, with at most two three-element
members through each point (the Vučković–Živković and Vaughan theorems). There the cases `p ≤ 1`
are proved: `N11 = n - 1` (`BandPair.fifth_stair_absurd`, `BandPair.sixth_stair_absurd`),
`(1, 0)` (`BandPair.fifth_one_absurd`, `BandPair.sixth_one_absurd`) and `(1, 1)`
(`CriticalPair.card_add_le_of_le`). So every critical pair has `N11 > n`
(`CriticalPair.ground_lt_both`), and the case `(2, 0)` is all that is left.

* **Local caps** (`IsMinimum.freq_avoid_lt`; `s4/EXCLUDE-S4.md` and `s5/EXCLUDE-S5.md`, case
  `p = 2`): if `c` is critical, no point `z` lies in `n + k` members avoiding `c`. Otherwise take
  an undominated point `w` in every member containing `z`. It is a partner of `c` with
  `N01 ≥ n + k`, and since `w` lies in at most half of the members, `N11 ≤ n`. This contradicts
  `CriticalPair.ground_lt_both`.
* Both coordinates of a pair in the case `(2, 0)` are critical, so every critical pair is a
  `TwoZero` pair (`CriticalPair.exists_twoZero`). By `TwoZero.two_large` it has two distinct large
  cross unions (`CriticalPair.two_large_crosses`).
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-- **Every critical pair has `N11 > n`** in the bands `k = 3, 4` on `n ≥ 13` points, given at most
two three-element members through each point: the cases `p ≤ 1` are proved. -/
theorem CriticalPair.ground_lt_both {x y : α} {k : ℕ} (hc : CriticalPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    (ground F).card < (F₁₁).card := by
  by_contra hle
  rw [not_lt] at hle
  have h2 := hc.card_add_le_of_le hF hk3 hk4 h13 htri hle
  have hcrit := hc.critical
  have hmaj := hc.majority
  have havoid := hc.avoid_cells
  have hy := freq_eq_cells F x y
  have hyt := hF.counterexample.noMajority y
  have hcard := hc.card
  have hS := card_le_card (hc.toBandPair.stair_subset_both hF)
  have hst := hF.card_stair hc.x_mem hc.y_mem hc.ne
  have h4 : (F₁₁).card + (F₀₁).card ≤ 2 * (ground F).card + k := by omega
  obtain rfl | rfl : k = 3 ∨ k = 4 := by omega
  · rcases Nat.lt_or_ge (F₁₁).card (ground F).card with hlt | hge
    · exact hc.toBandPair.fifth_stair_absurd hF h13 (by omega) hcrit havoid hmaj h4
    · exact hc.toBandPair.fifth_one_absurd hF h13 (by omega) (by omega) (by omega) (by omega)
  · rcases Nat.lt_or_ge (F₁₁).card (ground F).card with hlt | hge
    · exact hc.toBandPair.sixth_stair_absurd hF h13 (by omega) hcrit havoid hmaj h4
    · exact hc.toBandPair.sixth_one_absurd hF h13 htri (by omega) (by omega) (by omega)
        (by omega)

/-- **Local caps** (`s4/EXCLUDE-S4.md`, `s5/EXCLUDE-S5.md`, case `p = 2`). In the bands `k = 3, 4`
on `n ≥ 13` points, with at most two three-element members through each point, suppose `c` is
critical. Then no point lies in `n + k` members avoiding `c`. Otherwise an undominated point `w`
in every member containing it would make `(c, w)` a critical pair with `N01 ≥ n + k`. As `w` lies
in at most half of the members, `N11 ≤ n`, against `CriticalPair.ground_lt_both`. -/
theorem IsMinimum.freq_avoid_lt (hF : IsMinimum 6 F) {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hcard : F.card = 4 * (ground F).card + 2 * k) {c : α} (hcrit : 2 * freq F c = F.card)
    (z : α) : freq (F.filter (c ∉ ·)) z < (ground F).card + k := by
  by_contra hge
  rw [not_lt] at hge
  have hz : z ∈ ground F :=
    freq_pos_mem_ground (G := F) ((by omega : 0 < freq (F.filter (c ∉ ·)) z).trans_le
      (freq_mono (filter_subset _ _) z))
  obtain ⟨w, hw, hwu, hdom⟩ := hF.exists_undominated_dom hz
  have hzw : freq (F.filter (c ∉ ·)) z ≤ freq (F.filter (c ∉ ·)) w :=
    freq_le_of_dom fun A hA hzA => hdom A (mem_filter.1 hA).1 hzA
  have hcg : c ∈ ground F := freq_pos_mem_ground (G := F) (by omega)
  have hcw : c ≠ w := by
    rintro rfl
    have : freq (F.filter (c ∉ ·)) c = 0 := by
      unfold freq
      rw [card_eq_zero, filter_eq_empty_iff]
      intro A hA
      exact (mem_filter.1 hA).2
    omega
  have hBw : freq (F.filter (c ∉ ·)) w = (F.filter (fun A => c ∉ A ∧ w ∈ A)).card := by
    unfold freq; rw [filter_filter]
  have hsplit := card_filter_split F (c ∈ ·) (w ∈ ·)
  have hfc : freq F c = (F.filter (c ∈ ·)).card := rfl
  have hcp : CriticalPair F c w k :=
    ⟨⟨hcg, hw, hcw, hF.undominated_of_critical hcrit hcg, hwu, hcard⟩, by omega, by omega⟩
  have h11 := hcp.ground_lt_both hF hk3 hk4 h13 htri
  have hy := freq_eq_cells F c w
  have hyt := hF.counterexample.noMajority w
  omega

/-- **The case `(2, 0)` is all that is left.** In the bands `k = 3, 4` on `n ≥ 13` points, with at
most two three-element members through each point, every critical pair has `N11 = N00 = n + 1`. Both
coordinates are then critical, so the local caps hold for both, and the pair is a `TwoZero`
pair. -/
theorem CriticalPair.exists_twoZero {x y : α} {k : ℕ} (hc : CriticalPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    ∃ E E', TwoZero F x y E E' k := by
  have h11 := hc.ground_lt_both hF hk3 hk4 h13 htri
  have hcrit := hc.critical
  have hmaj := hc.majority
  have havoid := hc.avoid_cells
  have hy := freq_eq_cells F x y
  have hyt := hF.counterexample.noMajority y
  have hcard := hc.card
  have hsplit := card_filter_split F (x ∈ ·) (y ∈ ·)
  have hfx : freq F x = (F.filter (x ∈ ·)).card := rfl
  obtain ⟨E, E', hne, hE, hE', hboth⟩ :=
    hc.toBandPair.exists_both_eq_insert_two hF (by omega)
  exact ⟨E, E', ⟨hc.toBandPair, hboth, hne, hE, hE', by omega, by omega, by omega,
    hF.freq_avoid_lt hk3 hk4 h13 htri hcard (c := x) (by omega),
    hF.freq_avoid_lt hk3 hk4 h13 htri hcard (c := y) (by omega)⟩⟩

/-- **Two large cross unions** (`s4/EXCLUDE-S4.md`, `s5/EXCLUDE-S5.md`, case `p = 2`). Take a
critical pair of the bands `k = 3, 4` on `n ≥ 13` points, with at most two three-element members
through each point. It has two distinct unions `X₁ ∪ Y₁ ≠ X₂ ∪ Y₂` (`Xᵢ ∈ F10`, `Yᵢ ∈ F01`)
each leaving at least three points uncovered. -/
theorem CriticalPair.two_large_crosses {x y : α} {k : ℕ} (hc : CriticalPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    ∃ X₁ ∈ F₁₀, ∃ Y₁ ∈ F₀₁, ∃ X₂ ∈ F₁₀, ∃ Y₂ ∈ F₀₁, X₁ ∪ Y₁ ≠ X₂ ∪ Y₂ ∧
      3 ≤ (ground F \ (X₁ ∪ Y₁)).card ∧ 3 ≤ (ground F \ (X₂ ∪ Y₂)).card := by
  obtain ⟨E, E', ht⟩ := hc.exists_twoZero hF hk3 hk4 h13 htri
  exact ht.two_large hF hk3 hk4 h13

end FranklHeightSix
