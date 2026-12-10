import MathProofs.FranklHeightSix.Band.Basic
import MathProofs.FranklHeightSix.Height
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Size bands: the exceptional case (`EXCLUDE-NEXT.md` and `EXCLUDE-S3.md`, realized block)

Here `|F| = 4n + 2k`, `N10 = N01 = n + k`, `N00 = n`, and the members containing both coordinates
are the staircase and one more member `E`, which misses a set `B` of `b ≥ 3` points
(`Exceptional`). Write `R = n + k - 1` for the trimmed fibre size, `R10`, `R01` for the members of
`F10`, `F01` inside `E` (sizes `u`, `v`), `D00` for the members of `F00` inside `E` (size `d`),
`W` for the trace of `F00` on `E` and `W_t` for its total size.

* **Rectangle** (`Exceptional.union_eq`): `X ∈ R10`, `Y ∈ R01` give `X ∪ Y = E`. Any other pair
  covers all but two points (`Exceptional.pair_le_two_of_not`).
* **Averaging** (`Exceptional.sum_bounds`), over the fibres trimmed of `C_y` and `C_x`, with
  `u'`, `v'` their members inside `E`: `R W_t + 2u'v' ≤ b u'v' + 2R² + Rb` and
  `R W + 2u'v' ≤ 2R²`.
* **A member of `F10` inside `E`** (`Exceptional.exists_inside_of_weight`), from the first bound
  whenever `W_t > 2R + b`: for `k ≤ 3` by the low weight `W_t ≥ 3n + 4`
  (`Exceptional.exists_inside`), for `k = 4` by Vaughan's weight bound (`SixthBand.lean`).
* **`D00` has height two** (`Exceptional.heightLE_D00`): a chain `G1 ⊂ G2 ⊂ G3` extends by
  `G3 ∪ X₀ ⊂ E ⊂ C_a ⊂ U`. So `d ≤ n - b - 1` and its weight is at least `(d - 1)²`. It follows
  that `C_y, C_x ⊄ E`, so `u' = u` and `v' = v`.
* **Traces and incidence** (`Exceptional.trace`, `Exceptional.incidence_total`,
  `Exceptional.trace_weight`): a member `G ⊄ E` misses at most `κ` points of `B`, where
  `|U \ C_a| ≤ κ` for `a ∈ B` (`κ = 2` by principal complements), and each point of `B` lies in at
  most `n + 2 + k` members outside `F11`.
* **Projection** (`Exceptional.proj`, `Exceptional.quota`): for `G ∈ F00` with `G ⊄ E`,
  `X ↦ X ∪ G` gives `u ≤ (n + k - u) 2^{g₁}`, `v ≤ (n + k - v) 2^{g₂}` with
  `g₁ + g₂ ≤ |G ∩ E|`.
* **Attached or atomic** (`Exceptional.split`): either some `C_a` (`a ∈ B`) misses another
  point, and then the two rectangle sides have height two (`u + v ≤ n - b`) and `d ≤ 1`; or every
  `C_a` misses only `a` (`κ = 1`).

`Exceptional.bounds_of_inside` collects these facts as integer inequalities (`ExceptionalBounds`),
given a member of `F10` inside `E`; `Exceptional.bounds` supplies one for `k ≤ 3`. The arithmetic
that ends the case depends on the band: `hard_case_absurd` for `k = 1` (`ThirdBand.lean`),
`fourth_case_absurd` for `k = 2` (`FourthBand.lean`), `fifth_case_absurd` for `k = 3` and
`n ≥ 13` (`FifthBand.lean`), and `sixth_case_absurd` for `k = 4`, `n ≥ 13` and Vaughan's weight
bound (`SixthBand.lean`).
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

/-- **Projection.** If `X ↦ X ∪ G` maps `R` into `T`, and the members of `R` agree at every point
of `G` outside `Q`, then `|R| ≤ |T| 2^{|G ∩ Q|}`: a member is determined by its union with `G`
and its trace on `G ∩ Q`. -/
theorem card_le_mul_two_pow {R T : Finset (Finset α)} {G Q : Finset α}
    (hmaps : ∀ X ∈ R, X ∪ G ∈ T)
    (hfix : ∀ X ∈ R, ∀ X' ∈ R, ∀ z ∈ G, z ∉ Q → (z ∈ X ↔ z ∈ X')) :
    R.card ≤ T.card * 2 ^ (G ∩ Q).card := by
  rw [← card_powerset, ← card_product]
  refine card_le_card_of_injOn (fun X => (X ∪ G, X ∩ (G ∩ Q))) ?_ ?_
  · intro X hX
    exact mem_product.2 ⟨hmaps X hX, mem_powerset.2 inter_subset_right⟩
  · intro X hX X' hX' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    ext z
    by_cases hzG : z ∈ G
    · by_cases hzQ : z ∈ Q
      · have := congrArg (z ∈ ·) h2
        simpa [hzG, hzQ] using this
      · exact hfix X hX X' hX' z hzG hzQ
    · have := congrArg (z ∈ ·) h1
      simpa [hzG] using this

/-- Projection for a side of the rectangle: members inside `E` on which membership of `x` and of
`y` is constant agree outside the points of `E \ {x, y}` missed by some member. -/
theorem card_le_proj {R T : Finset (Finset α)} {E G : Finset α} {x y : α}
    (hRE : ∀ X ∈ R, X ⊆ E) (hx : ∀ X ∈ R, ∀ X' ∈ R, x ∈ X → x ∈ X')
    (hy : ∀ X ∈ R, ∀ X' ∈ R, y ∈ X → y ∈ X') (hmaps : ∀ X ∈ R, X ∪ G ∈ T) :
    R.card ≤ T.card * 2 ^ (G ∩ ((E.erase x).erase y).filter (fun z => ∃ X ∈ R, z ∉ X)).card := by
  refine card_le_mul_two_pow hmaps fun X hX X' hX' z _ hzQ => ?_
  by_cases hzE : z ∈ E
  · by_cases hzy : z = y
    · subst hzy; exact ⟨hy X hX X' hX', hy X' hX' X hX⟩
    by_cases hzx : z = x
    · subst hzx; exact ⟨hx X hX X' hX', hx X' hX' X hX⟩
    have hall : ∀ W ∈ R, z ∈ W := by
      intro W hW
      by_contra hzW
      exact hzQ (mem_filter.2 ⟨mem_erase.2 ⟨hzy, mem_erase.2 ⟨hzx, hzE⟩⟩, W, hW, hzW⟩)
    exact ⟨fun _ => hall X' hX', fun _ => hall X hX⟩
  · exact ⟨fun h' => absurd (hRE X hX h') hzE, fun h' => absurd (hRE X' hX' h') hzE⟩

/-- A union-closed family of height at most two inside `E`, on which membership of `x` and of `y`
is constant, has at most `|Q| + 1` members, `Q` the points of `E \ {x, y}` missed by some member
(`card_le_of_heightLE_two` with the common points removed). -/
theorem card_le_side {R : Finset (Finset α)} {E : Finset α} {x y : α} (hcl : UnionClosed R)
    (hh : HeightLE R 2) (hRE : ∀ X ∈ R, X ⊆ E) (hx : ∀ X ∈ R, ∀ X' ∈ R, x ∈ X → x ∈ X')
    (hy : ∀ X ∈ R, ∀ X' ∈ R, y ∈ X → y ∈ X') :
    R.card ≤ (((E.erase x).erase y).filter (fun z => ∃ X ∈ R, z ∉ X)).card + 1 := by
  refine (card_le_of_heightLE_two hcl hh (K := (ground R).filter (fun z => ∀ X ∈ R, z ∈ X))
    (by intro A hA z hz; exact (mem_filter.1 hz).2 A hA)).trans
    (Nat.add_le_add_right (card_le_card ?_) 1)
  intro z hz
  obtain ⟨hzg, hzK⟩ := mem_sdiff.1 hz
  obtain ⟨A, hA, hzA⟩ := mem_ground.1 hzg
  have hnot : ∃ X ∈ R, z ∉ X := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    exact hzK (mem_filter.2 ⟨hzg, hne⟩)
  refine mem_filter.2 ⟨mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hRE A hA hzA⟩⟩, hnot⟩
  · rintro rfl
    obtain ⟨X, hX, hzX⟩ := hnot
    exact hzX (hy A hA X hX hzA)
  · rintro rfl
    obtain ⟨X, hX, hzX⟩ := hnot
    exact hzX (hx A hA X hX hzA)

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

/-- The exceptional case of the band `|F| = 4n + 2k`: `N10 = N01 = n + k`, `N00 = n`, and the
members containing both coordinates are the staircase and one more member `E`, which misses at
least three points. -/
structure Exceptional (F : Finset (Finset α)) (x y : α) (E : Finset α) (k : ℕ) : Prop
    extends BandPair F x y k where
  c10 : (F.filter (fun A => x ∈ A ∧ y ∉ A)).card = (ground F).card + k
  c01 : (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (ground F).card + k
  c00 : (F.filter (fun A => x ∉ A ∧ y ∉ A)).card = (ground F).card
  both : F.filter (fun A => x ∈ A ∧ y ∈ A) = insert E (stair F x y)
  not_stair : E ∉ stair F x y
  three_le : 3 ≤ (ground F \ E).card
  eight_le : 8 ≤ (ground F).card

namespace Exceptional

variable {x y : α} {E : Finset α} {k : ℕ}

set_option hygiene false in
local notation "F₁₀" => Finset.filter (fun A => x ∈ A ∧ y ∉ A) F
set_option hygiene false in
local notation "F₀₁" => Finset.filter (fun A => x ∉ A ∧ y ∈ A) F
set_option hygiene false in
local notation "F₀₀" => Finset.filter (fun A => x ∉ A ∧ y ∉ A) F
set_option hygiene false in
local notation "F₁₁" => Finset.filter (fun A => x ∈ A ∧ y ∈ A) F
set_option hygiene false in
local notation "P₁₀" => Finset.erase (Finset.filter (fun A => x ∈ A ∧ y ∉ A) F) (avoidTop F y)
set_option hygiene false in
local notation "P₀₁" => Finset.erase (Finset.filter (fun A => x ∉ A ∧ y ∈ A) F) (avoidTop F x)
set_option hygiene false in
local notation "R₁₀" => Finset.filter (fun A => A ⊆ E) (Finset.filter (fun A => x ∈ A ∧ y ∉ A) F)
set_option hygiene false in
local notation "R₀₁" => Finset.filter (fun A => A ⊆ E) (Finset.filter (fun A => x ∉ A ∧ y ∈ A) F)
set_option hygiene false in
local notation "D₀₀" => Finset.filter (fun A => A ⊆ E) (Finset.filter (fun A => x ∉ A ∧ y ∉ A) F)

/-! ### The member `E` -/

theorem mem_both (he : Exceptional F x y E k) : E ∈ F₁₁ := by
  rw [he.both]; exact mem_insert_self _ _

theorem E_mem (he : Exceptional F x y E k) : E ∈ F := (mem_filter.1 he.mem_both).1

theorem x_mem_E (he : Exceptional F x y E k) : x ∈ E := (mem_filter.1 he.mem_both).2.1

theorem y_mem_E (he : Exceptional F x y E k) : y ∈ E := (mem_filter.1 he.mem_both).2.2

theorem E_subset (he : Exceptional F x y E k) : E ⊆ ground F := subset_ground he.E_mem

theorem card_E (he : Exceptional F x y E k) : (ground F \ E).card + E.card = (ground F).card :=
  card_sdiff_add_card_eq_card he.E_subset

theorem two_le_card_E (he : Exceptional F x y E k) : 2 ≤ E.card := by
  have := card_le_card (show ({x, y} : Finset α) ⊆ E by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact he.x_mem_E
    · rw [mem_singleton.1 hz]; exact he.y_mem_E)
  rwa [card_pair he.ne] at this

theorem card_both (he : Exceptional F x y E k) (hF : IsMinimum h F) :
    (F₁₁).card = (ground F).card := by
  rw [he.both, card_insert_of_notMem he.not_stair]
  exact hF.card_stair he.x_mem he.y_mem he.ne

theorem eq_or_mem_stair (he : Exceptional F x y E k) {A : Finset α} (hA : A ∈ F₁₁) :
    A = E ∨ A ∈ stair F x y := by
  rw [he.both] at hA; exact mem_insert.1 hA

/-- `E ⊂ C_a` for every point `a` outside `E`: `E ⊆ C_a`, and `E = C_a` would make `E` a
staircase member. -/
theorem ssubset_avoidTop (he : Exceptional F x y E k) {a : α} (ha : a ∈ ground F \ E) :
    E ⊂ avoidTop F a := by
  obtain ⟨haU, haE⟩ := mem_sdiff.1 ha
  refine Finset.ssubset_iff_subset_ne.2 ⟨subset_avoidTop he.E_mem haE, fun heq => he.not_stair ?_⟩
  rw [heq]
  unfold stair
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.2 ⟨fun e => haE (e ▸ he.y_mem_E),
    mem_erase.2 ⟨fun e => haE (e ▸ he.x_mem_E), haU⟩⟩))

/-! ### The rectangle and the averaged sums -/

/-- **Rectangle.** Members `X ∈ F10`, `Y ∈ F01` inside `E` have union `E`: a staircase union would
miss the `b ≥ 4` points outside `E`, against the cross-complement bound. -/
theorem union_eq (he : Exceptional F x y E k) (hF : IsMinimum 6 F) {X Y : Finset α} (hX : X ∈ F₁₀)
    (hY : Y ∈ F₀₁) (hXE : X ⊆ E) (hYE : Y ⊆ E) : X ∪ Y = E := by
  rcases he.eq_or_mem_stair (union_mem_both hF hX hY) with h' | h'
  · exact h'
  · exfalso
    have h2 := he.toBandPair.pair_le_two hF (by rw [he.card_both hF]; omega) hX h'
    have hsub : ground F \ E ⊆ (ground F).filter (fun z => z ∉ X ∧ z ∉ Y) := by
      intro z hz
      obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hz
      exact mem_filter.2 ⟨hzU, fun h'' => hzE (hXE h''), fun h'' => hzE (hYE h'')⟩
    have := card_le_card hsub
    have := he.three_le
    omega

/-- A pair `X ∈ F10`, `Y ∈ F01` not both inside `E` leaves at most two points uncovered. -/
theorem pair_le_two_of_not (he : Exceptional F x y E k) (hF : IsMinimum 6 F) {X Y : Finset α}
    (hX : X ∈ F₁₀) (hY : Y ∈ F₀₁) (hn : ¬ (X ⊆ E ∧ Y ⊆ E)) :
    ((ground F).filter (fun z => z ∉ X ∧ z ∉ Y)).card ≤ 2 := by
  rcases he.eq_or_mem_stair (union_mem_both hF hX hY) with h' | h'
  · exact (hn ⟨fun z hz => h' ▸ mem_union_left _ hz, fun z hz => h' ▸ mem_union_right _ hz⟩).elim
  · exact he.toBandPair.pair_le_two hF (by rw [he.card_both hF]; omega) hX h'

/-- At a coordinate of a member avoiding `x` and `y`:
`f00(z) + R ≤ [z ∉ E] + a_z + b_z`, miss counts in the trimmed cells of size `R = n + k - 1`. -/
theorem point (he : Exceptional F x y E k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 1 = (ground F).card + k) {z : α} (hz : 0 < freq F₀₀ z) :
    freq F₀₀ z + R ≤
      (if z ∈ E then 0 else 1) + ((P₁₀).filter (z ∉ ·)).card + ((P₀₁).filter (z ∉ ·)).card := by
  have hzg : z ∈ ground F := avoidTop_subset_ground x (mem_avoidTop_of_freq_pos hz).1
  rw [trim_cell10 hz, trim_cell01 hz]
  have := he.toBandPair.point_miss hF hzg
  rw [he.both, freq_insert he.not_stair, he.c10, he.c01] at this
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
        R * R * 2 := by
  have hs := sum_le_split (s := P₁₀ ×ˢ P₀₁) (fun p => p.1 ⊆ E ∧ p.2 ⊆ E)
    (fun p => (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card) (A := (V \ E).card) (B := 2)
    (fun p hp hc => by
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      have hU := he.union_eq hF (mem_of_mem_erase h1) (mem_of_mem_erase h2) hc.1 hc.2
      refine card_le_card fun z hz => ?_
      obtain ⟨hzV, hz1, hz2⟩ := mem_filter.1 hz
      refine mem_sdiff.2 ⟨hzV, fun hzE => ?_⟩
      rw [← hU] at hzE
      rcases mem_union.1 hzE with h' | h'
      · exact hz1 h'
      · exact hz2 h')
    (fun p hp hc => by
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      refine le_trans (card_le_card fun z hz => ?_)
        (he.pair_le_two_of_not hF (mem_of_mem_erase h1) (mem_of_mem_erase h2) hc)
      obtain ⟨hzV, hz⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨hV hzV, hz⟩)
  have hN1 : ((P₁₀ ×ˢ P₀₁).filter (fun p => p.1 ⊆ E ∧ p.2 ⊆ E)).card =
      ((P₁₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card := by
    rw [show (P₁₀ ×ˢ P₀₁).filter (fun p => p.1 ⊆ E ∧ p.2 ⊆ E) =
      (P₁₀).filter (fun A => A ⊆ E) ×ˢ (P₀₁).filter (fun A => A ⊆ E) from
      filter_product (fun A => A ⊆ E) (fun A => A ⊆ E), card_product]
  have hN := card_filter_add_card_filter_not (s := P₁₀ ×ˢ P₀₁) (fun p => p.1 ⊆ E ∧ p.2 ⊆ E)
  rw [card_product, he.card_P10 hF hR, he.card_P01 hF hR] at hN
  rw [← hN1, ← hN, add_mul]
  omega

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
  have h1 := avg_sum (V := ground F) (freq F₀₀) (fun z => if z ∈ E then 0 else 1) hP hQ
    fun z _ hz => he.point hF hR hz
  have h2 := avg_sum (V := E) (freq F₀₀) (fun z => if z ∈ E then 0 else 1) hP hQ
    fun z _ hz => he.point hF hR hz
  have s1 := he.pair_sum hF hR (subset_refl _)
  have s2 := he.pair_sum hF hR he.E_subset
  have e1 : ∑ z ∈ ground F, (if z ∈ E then 0 else 1) = (ground F \ E).card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  have e2 : ∑ z ∈ E, (if z ∈ E then 0 else 1) = 0 := sum_eq_zero fun z hz => ite_eq_left hz
  rw [e1] at h1
  rw [e2, mul_zero, add_zero] at h2
  rw [Finset.sdiff_self, card_empty, mul_zero, zero_add] at s2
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

/-- The members strictly inside `E` lose one height unit for `E` and one for each member of a
strictly increasing list above `E`. -/
theorem heightLE_below (he : Exceptional F x y E k) (hF : IsMinimum 6 F) (L : List (Finset α))
    {m : ℕ} (hm : m + (L.length + 1) = 6) (hL : ∀ B ∈ L, B ∈ F) (hEL : ∀ B ∈ L, E ⊂ B)
    (hpw : L.Pairwise (· ⊂ ·)) : HeightLE (F.filter (· ⊂ E)) m := by
  refine HeightLE.of_tops (E :: L) ?_ ?_ (filter_subset _ _) ?_ (List.pairwise_cons.2 ⟨hEL, hpw⟩)
  · rw [List.length_cons, hm]; exact hF.counterexample.height
  · intro B hB
    rcases List.mem_cons.1 hB with rfl | hB
    · exact he.E_mem
    · exact hL B hB
  · intro A hA B hB
    have hAE := (mem_filter.1 hA).2
    rcases List.mem_cons.1 hB with rfl | hB
    · exact hAE
    · exact hAE.trans (hEL B hB)

theorem unionClosed_D00 (hF : IsMinimum h F) : UnionClosed D₀₀ :=
  (hF.counterexample.closed.mono_filter _ fun A B hA hB => by
    simp only [mem_union, not_or]; exact ⟨⟨hA.1, hB.1⟩, hA.2, hB.2⟩).mono_filter _
    fun _ _ hA hB => union_subset hA hB

theorem unionClosed_R10 (hF : IsMinimum h F) : UnionClosed R₁₀ :=
  (hF.counterexample.closed.mono_filter _ fun A B hA hB => by
    simp only [mem_union, not_or]; exact ⟨Or.inl hA.1, hA.2, hB.2⟩).mono_filter _
    fun _ _ hA hB => union_subset hA hB

theorem unionClosed_R01 (hF : IsMinimum h F) : UnionClosed R₀₁ :=
  (hF.counterexample.closed.mono_filter _ fun A B hA hB => by
    simp only [mem_union, not_or]; exact ⟨⟨hA.1, hB.1⟩, Or.inl hA.2⟩).mono_filter _
    fun _ _ hA hB => union_subset hA hB

/-- `D00` loses one more height unit: a member `X₀ ∈ F10` inside `E` lifts `G ↦ G ∪ X₀`. -/
theorem heightLE_D00 (he : Exceptional F x y E k) (hF : IsMinimum 6 F) {m : ℕ}
    (hm : HeightLE (F.filter (· ⊂ E)) (m + 1)) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀)
    (hX₀E : X₀ ⊆ E) : HeightLE D₀₀ m := by
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  have hsub : D₀₀ ⊆ F.filter (· ⊂ E) := by
    intro A hA
    obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
    obtain ⟨hAF, -, hyA⟩ := mem_filter.1 hA00
    exact mem_filter.2 ⟨hAF, Finset.ssubset_iff_subset_ne.2 ⟨hAE, fun e => hyA (e ▸ he.y_mem_E)⟩⟩
  refine HeightLE.of_lift hm hsub (· ∪ X₀) fun A hA => ?_
  obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
  obtain ⟨hAF, -, hyA⟩ := mem_filter.1 hA00
  refine ⟨mem_filter.2 ⟨hF.counterexample.closed _ hAF _ hX₀F,
    Finset.ssubset_iff_subset_ne.2 ⟨union_subset hAE hX₀E, fun e => ?_⟩⟩, fun hm => ?_,
    subset_union_left⟩
  · have hy' : y ∈ A ∪ X₀ := e ▸ he.y_mem_E
    rcases mem_union.1 hy' with h' | h'
    · exact hyA h'
    · exact hyX₀ h'
  · exact (mem_filter.1 (mem_filter.1 hm).1).2.1 (mem_union_right _ hxX₀)

/-- With height two, `d ≤ n - b - 1`: `D00` lives on `E \ {x, y}`. -/
theorem card_D00_le (he : Exceptional F x y E k) (hF : IsMinimum h F) (hh : HeightLE D₀₀ 2) :
    (D₀₀).card + (ground F \ E).card + 1 ≤ (ground F).card := by
  have hc := card_le_of_heightLE_two (unionClosed_D00 hF) hh (K := ∅)
    (by intro A _; exact empty_subset A)
  rw [sdiff_empty] at hc
  have hsub : ground D₀₀ ⊆ (E.erase x).erase y := by
    intro z hz
    obtain ⟨A, hA, hzA⟩ := mem_ground.1 hz
    obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
    obtain ⟨-, hxA, hyA⟩ := mem_filter.1 hA00
    exact mem_erase.2 ⟨fun e => hyA (e ▸ hzA), mem_erase.2 ⟨fun e => hxA (e ▸ hzA), hAE hzA⟩⟩
  have h2 := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.2 ⟨he.ne.symm, he.y_mem_E⟩), card_erase_of_mem he.x_mem_E]
    at h2
  have := he.card_E
  have := he.two_le_card_E
  omega

/-- `C_y ⊄ E`: otherwise every member avoiding `y` lies inside `E` and `d = n`. -/
theorem not_cy_subset (he : Exceptional F x y E k)
    (hd : (D₀₀).card + (ground F \ E).card + 1 ≤ (ground F).card) : ¬ avoidTop F y ⊆ E := by
  intro hC
  have heq : D₀₀ = F₀₀ := filter_true_of_mem fun A hA =>
    (subset_avoidTop (mem_filter.1 hA).1 (mem_filter.1 hA).2.2).trans hC
  rw [heq, he.c00] at hd
  omega

/-- `C_x ⊄ E`, likewise. -/
theorem not_cx_subset (he : Exceptional F x y E k)
    (hd : (D₀₀).card + (ground F \ E).card + 1 ≤ (ground F).card) : ¬ avoidTop F x ⊆ E := by
  intro hC
  have heq : D₀₀ = F₀₀ := filter_true_of_mem fun A hA =>
    (subset_avoidTop (mem_filter.1 hA).1 (mem_filter.1 hA).2.1).trans hC
  rw [heq, he.c00] at hd
  omega

theorem filter_P10 (hC : ¬ avoidTop F y ⊆ E) : (P₁₀).filter (fun A => A ⊆ E) = R₁₀ := by
  rw [filter_erase]
  exact erase_eq_of_notMem fun hm => hC (mem_filter.1 hm).2

theorem filter_P01 (hC : ¬ avoidTop F x ⊆ E) : (P₀₁).filter (fun A => A ⊆ E) = R₀₁ := by
  rw [filter_erase]
  exact erase_eq_of_notMem fun hm => hC (mem_filter.1 hm).2

/-! ### Traces and incidence -/

/-- **Traces.** A member `G ⊄ E` misses at most `κ` points outside `E`: `E ∪ G` is a staircase
member, `U` or some `C_a` with `a ∉ E`, and the missed points lie outside `C_a`. -/
theorem trace (he : Exceptional F x y E k) (hF : IsMinimum h F) {κ : ℕ}
    (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) {G : Finset α} (hG : G ∈ F)
    (hGE : ¬ G ⊆ E) : ((ground F \ E) \ G).card ≤ κ := by
  have hEG : E ∪ G ∈ F₁₁ := mem_filter.2 ⟨hF.counterexample.closed _ he.E_mem _ hG,
    mem_union_left _ he.x_mem_E, mem_union_left _ he.y_mem_E⟩
  rcases he.eq_or_mem_stair hEG with h' | h'
  · exact (hGE fun z hz => h' ▸ mem_union_right _ hz).elim
  · unfold stair at h'
    rcases mem_insert.1 h' with h' | h'
    · have hsub : (ground F \ E) \ G ⊆ ∅ := by
        intro z hz
        obtain ⟨hzBE, hzG⟩ := mem_sdiff.1 hz
        obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hzBE
        rw [← h'] at hzU
        rcases mem_union.1 hzU with h'' | h''
        · exact absurd h'' hzE
        · exact absurd h'' hzG
      have := card_le_card hsub
      rw [card_empty] at this
      omega
    · obtain ⟨a, ha, haeq⟩ := mem_image.1 h'
      have haU : a ∈ ground F := mem_of_mem_erase (mem_of_mem_erase ha)
      have haEG : a ∉ E ∪ G := haeq ▸ not_mem_avoidTop (F := F) a
      refine le_trans (card_le_card fun z hz => ?_)
        (hκ a (mem_sdiff.2 ⟨haU, fun h'' => haEG (mem_union_left _ h'')⟩))
      obtain ⟨hzBE, hzG⟩ := mem_sdiff.1 hz
      obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hzBE
      refine mem_sdiff.2 ⟨hzU, fun hzC => ?_⟩
      rw [haeq] at hzC
      rcases mem_union.1 hzC with h'' | h''
      · exact hzE h''
      · exact hzG h''

/-- **Incidence** for a subfamily `T`: `(b - κ)` times its members not inside `E` is at most its
total frequency outside `E`. -/
theorem incidence (he : Exceptional F x y E k) (hF : IsMinimum h F) {κ : ℕ}
    (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) {T : Finset (Finset α)}
    (hT : T ⊆ F) :
    ((ground F \ E).card - κ) * (T.filter (fun G => ¬ G ⊆ E)).card ≤
      ∑ z ∈ ground F \ E, freq T z := by
  rw [sum_freq_eq_sum_card_inter, ← sum_filter_add_sum_filter_not T (fun G => ¬ G ⊆ E)]
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun G hG => ?_
  obtain ⟨hGT, hGE⟩ := mem_filter.1 hG
  have h1 := he.trace hF hκ (hT hGT) hGE
  have h2 := card_sdiff_add_card_inter (ground F \ E) G
  omega

/-- Outside `E`, a point lies in at most `n + 2 + k` members outside `F11`. -/
theorem point_out (he : Exceptional F x y E k) (hF : IsMinimum h F) {z : α}
    (hz : z ∈ ground F \ E) : freq F₁₀ z + freq F₀₁ z + freq F₀₀ z ≤ (ground F).card + 2 + k := by
  obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hz
  have := he.toBandPair.point hF hzU
  rw [he.both, freq_insert he.not_stair, ite_eq_right hzE] at this
  omega

/-- **Incidence**, totalled over the three cells outside `F11`:
`(b - κ) T ≤ b (n + 2 + k)`, `T` the members not inside `E`. -/
theorem incidence_total (he : Exceptional F x y E k) (hF : IsMinimum h F) {κ : ℕ}
    (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) :
    ((ground F \ E).card - κ) * (((F₁₀).filter (fun G => ¬ G ⊆ E)).card +
        ((F₀₁).filter (fun G => ¬ G ⊆ E)).card + ((F₀₀).filter (fun G => ¬ G ⊆ E)).card) ≤
      (ground F \ E).card * ((ground F).card + 2 + k) := by
  have h1 := he.incidence hF hκ (filter_subset (fun A => x ∈ A ∧ y ∉ A) F)
  have h2 := he.incidence hF hκ (filter_subset (fun A => x ∉ A ∧ y ∈ A) F)
  have h3 := he.incidence hF hκ (filter_subset (fun A => x ∉ A ∧ y ∉ A) F)
  have hs := sum_le_card_nsmul (ground F \ E) (fun z => freq F₁₀ z + freq F₀₁ z + freq F₀₀ z)
    ((ground F).card + 2 + k) fun z hz => he.point_out hF hz
  rw [smul_eq_mul, sum_add_distrib, sum_add_distrib] at hs
  rw [mul_add, mul_add]
  omega

/-! ### Projection quotas -/

/-- The points of `E` missed by some member of `R10` and by some member of `R01` are disjoint (the
rectangle). -/
theorem disjoint_Q (he : Exceptional F x y E k) (hF : IsMinimum 6 F) :
    Disjoint (((E.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X))
      (((E.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)) := by
  rw [disjoint_left]
  intro z hz1 hz2
  obtain ⟨hzE', X, hX, hzX⟩ := mem_filter.1 hz1
  obtain ⟨-, Y, hY, hzY⟩ := mem_filter.1 hz2
  have hU := he.union_eq hF (mem_filter.1 hX).1 (mem_filter.1 hY).1 (mem_filter.1 hX).2
    (mem_filter.1 hY).2
  have hzE : z ∈ E := mem_of_mem_erase (mem_of_mem_erase hzE')
  rw [← hU, mem_union] at hzE
  rcases hzE with h' | h'
  · exact hzX h'
  · exact hzY h'

/-- **Projection.** For `G ∈ F00` with `G ⊄ E`: `u ≤ |F10 \ R10| 2^{g₁}`,
`v ≤ |F01 \ R01| 2^{g₂}` with `g₁ + g₂ ≤ |E ∩ G|`. -/
theorem proj (he : Exceptional F x y E k) (hF : IsMinimum 6 F) {G : Finset α} (hG : G ∈ F₀₀)
    (hGE : ¬ G ⊆ E) :
    ∃ g₁ g₂, g₁ + g₂ ≤ (E ∩ G).card ∧
      (R₁₀).card ≤ ((F₁₀).filter (fun A => ¬ A ⊆ E)).card * 2 ^ g₁ ∧
      (R₀₁).card ≤ ((F₀₁).filter (fun A => ¬ A ⊆ E)).card * 2 ^ g₂ := by
  obtain ⟨hGF, hxG, hyG⟩ := mem_filter.1 hG
  refine ⟨(G ∩ ((E.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X)).card,
    (G ∩ ((E.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)).card, ?_, ?_, ?_⟩
  · have hdj : Disjoint (G ∩ ((E.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X))
        (G ∩ ((E.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)) :=
      Disjoint.mono inter_subset_right inter_subset_right (he.disjoint_Q hF)
    rw [← card_union_of_disjoint hdj]
    refine card_le_card fun z hz => ?_
    rcases mem_union.1 hz with h' | h'
    · obtain ⟨hzG, hzQ⟩ := mem_inter.1 h'
      exact mem_inter.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.1 hzQ).1), hzG⟩
    · obtain ⟨hzG, hzQ⟩ := mem_inter.1 h'
      exact mem_inter.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.1 hzQ).1), hzG⟩
  · refine card_le_proj (fun X hX => (mem_filter.1 hX).2)
      (fun _ _ X' hX' _ => (mem_filter.1 (mem_filter.1 hX').1).2.1)
      (fun X hX _ _ hyX => absurd hyX (mem_filter.1 (mem_filter.1 hX).1).2.2) fun X hX => ?_
    obtain ⟨hX10, -⟩ := mem_filter.1 hX
    obtain ⟨hXF, hxX, hyX⟩ := mem_filter.1 hX10
    refine mem_filter.2 ⟨mem_filter.2 ⟨hF.counterexample.closed _ hXF _ hGF,
      mem_union_left _ hxX, ?_⟩, fun h' => hGE (subset_union_right.trans h')⟩
    rw [mem_union, not_or]
    exact ⟨hyX, hyG⟩
  · refine card_le_proj (fun Y hY => (mem_filter.1 hY).2)
      (fun Y hY _ _ hxY => absurd hxY (mem_filter.1 (mem_filter.1 hY).1).2.1)
      (fun _ _ Y' hY' _ => (mem_filter.1 (mem_filter.1 hY').1).2.2) fun Y hY => ?_
    obtain ⟨hY01, -⟩ := mem_filter.1 hY
    obtain ⟨hYF, hxY, hyY⟩ := mem_filter.1 hY01
    refine mem_filter.2 ⟨mem_filter.2 ⟨hF.counterexample.closed _ hYF _ hGF, ?_,
      mem_union_left _ hyY⟩, fun h' => hGE (subset_union_right.trans h')⟩
    rw [mem_union, not_or]
    exact ⟨hxY, hxG⟩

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

/-- The trace of `F00` on `E`: members inside `E` count fully. -/
theorem wout_split :
    ∑ z ∈ E, freq F₀₀ z =
      ∑ G ∈ D₀₀, G.card + ∑ G ∈ (F₀₀).filter (fun G => ¬ G ⊆ E), (E ∩ G).card := by
  rw [sum_freq_eq_sum_card_inter, ← sum_filter_add_sum_filter_not F₀₀ (fun G => G ⊆ E)]
  congr 1
  exact sum_congr rfl fun G hG => by rw [inter_eq_right.2 (mem_filter.1 hG).2]

/-- `W_E ≥ 3d + c m`, `m` the members of `F00` not inside `E`, when each of them meets `E` at least
`c` times. -/
theorem wout_ge (hF : IsMinimum h F) {c : ℕ} (hc : ∀ G ∈ F₀₀, ¬ G ⊆ E → c ≤ (E ∩ G).card) :
    3 * (D₀₀).card + c * ((F₀₀).filter (fun G => ¬ G ⊆ E)).card ≤ ∑ z ∈ E, freq F₀₀ z := by
  rw [wout_split]
  have h1 := card_nsmul_le_sum D₀₀ (fun G => G.card) 3 fun G hG =>
    hF.counterexample.three_le_card (mem_filter.1 (mem_filter.1 hG).1).1
  have h2 := card_nsmul_le_sum ((F₀₀).filter (fun G => ¬ G ⊆ E)) (fun G => (E ∩ G).card) c
    fun G hG => hc G (mem_filter.1 hG).1 (mem_filter.1 hG).2
  rw [smul_eq_mul] at h1 h2
  have := Nat.mul_comm c ((F₀₀).filter (fun G => ¬ G ⊆ E)).card
  omega

/-! ### Attached or atomic -/

/-- Either some `C_a` (`a ∉ E`) misses a second point, and then both rectangle sides have height
two (`u + v ≤ n - b`) and `d ≤ 1`; or every `C_a` misses only `a`. -/
theorem split (he : Exceptional F x y E k) (hF : IsMinimum 6 F) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀)
    (hX₀E : X₀ ⊆ E) :
    ((R₁₀).card + (R₀₁).card + (ground F \ E).card ≤ (ground F).card ∧ (D₀₀).card ≤ 1) ∨
      ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ 1 := by
  by_cases hatt : ∃ a ∈ ground F \ E, ∃ z ∈ ground F, z ≠ a ∧ z ∉ avoidTop F a
  · left
    obtain ⟨a, ha, z, hzU, hza, hzC⟩ := hatt
    obtain ⟨haU, -⟩ := mem_sdiff.1 ha
    have h1 := he.ssubset_avoidTop ha
    have h2 : avoidTop F a ⊂ avoidTop F z := Finset.ssubset_iff_subset_ne.2
      ⟨subset_avoidTop (hF.avoidTop_mem a) hzC,
        fun heq => hza (hF.avoidTop_injOn (mem_coe.2 haU) (mem_coe.2 hzU) heq).symm⟩
    have h3 : avoidTop F z ⊂ ground F :=
      Finset.ssubset_iff_subset_ne.2 ⟨avoidTop_subset_ground z, avoidTop_ne_ground hzU⟩
    have hbelow := he.heightLE_below hF [avoidTop F a, avoidTop F z, ground F] (m := 2) rfl
      (by
        intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl
        · exact hF.avoidTop_mem a
        · exact hF.avoidTop_mem z
        · exact hF.counterexample.closed.ground_mem hF.counterexample.nonempty)
      (by
        intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl
        · exact h1
        · exact h1.trans h2
        · exact (h1.trans h2).trans h3)
      (List.pairwise_cons.2 ⟨by
          intro B hB
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          rcases hB with rfl | rfl
          · exact h2
          · exact h2.trans h3,
        List.pairwise_cons.2 ⟨by
          intro B hB
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
          rw [hB]; exact h3, List.pairwise_singleton _ _⟩⟩)
    have hd := card_le_one_of_heightLE_one (unionClosed_D00 hF)
      (he.heightLE_D00 hF hbelow hX₀ hX₀E)
    have hRX : HeightLE R₁₀ 2 := hbelow.mono fun X hX => by
      obtain ⟨hX10, hXE⟩ := mem_filter.1 hX
      obtain ⟨hXF, -, hyX⟩ := mem_filter.1 hX10
      exact mem_filter.2 ⟨hXF, Finset.ssubset_iff_subset_ne.2 ⟨hXE, fun e => hyX (e ▸ he.y_mem_E)⟩⟩
    have hRY : HeightLE R₀₁ 2 := hbelow.mono fun Y hY => by
      obtain ⟨hY01, hYE⟩ := mem_filter.1 hY
      obtain ⟨hYF, hxY, -⟩ := mem_filter.1 hY01
      exact mem_filter.2 ⟨hYF, Finset.ssubset_iff_subset_ne.2 ⟨hYE, fun e => hxY (e ▸ he.x_mem_E)⟩⟩
    have su := card_le_side (unionClosed_R10 hF) hRX (fun X hX => (mem_filter.1 hX).2)
      (fun _ _ X' hX' _ => (mem_filter.1 (mem_filter.1 hX').1).2.1)
      (fun X hX _ _ hyX => absurd hyX (mem_filter.1 (mem_filter.1 hX).1).2.2)
    have sv := card_le_side (unionClosed_R01 hF) hRY (fun Y hY => (mem_filter.1 hY).2)
      (fun Y hY _ _ hxY => absurd hxY (mem_filter.1 (mem_filter.1 hY).1).2.1)
      (fun _ _ Y' hY' _ => (mem_filter.1 (mem_filter.1 hY').1).2.2)
    have hQ := card_le_card (union_subset
      (filter_subset (fun z => ∃ X ∈ R₁₀, z ∉ X) ((E.erase x).erase y))
      (filter_subset (fun z => ∃ Y ∈ R₀₁, z ∉ Y) ((E.erase x).erase y)))
    rw [card_union_of_disjoint (he.disjoint_Q hF),
      card_erase_of_mem (mem_erase.2 ⟨he.ne.symm, he.y_mem_E⟩), card_erase_of_mem he.x_mem_E] at hQ
    have := he.card_E
    have := he.two_le_card_E
    exact ⟨by omega, hd⟩
  · right
    intro a ha
    simp only [not_exists, not_and, not_not] at hatt
    refine le_trans (card_le_card (show ground F \ avoidTop F a ⊆ {a} from fun z hz => ?_))
      (card_singleton a).le
    obtain ⟨hzU, hzC⟩ := mem_sdiff.1 hz
    by_contra hza
    exact hzC (hatt a ha z hzU fun e => hza (mem_singleton.2 e))

/-! ### The scalar facts -/

/-- **Trace weight.** The total size of `F00` is at least its trace on `E` plus `b - κ` for each
member of `F00` not inside `E`. -/
theorem trace_weight (he : Exceptional F x y E k) (hF : IsMinimum h F) {κ : ℕ}
    (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) :
    ∑ z ∈ E, freq F₀₀ z + ((ground F \ E).card - κ) * ((F₀₀).filter (fun G => ¬ G ⊆ E)).card ≤
      ∑ z ∈ ground F, freq F₀₀ z := by
  have h1 := he.incidence hF hκ (filter_subset (fun A => x ∉ A ∧ y ∉ A) F)
  have h2 := sum_sdiff (f := freq F₀₀) he.E_subset
  omega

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
  have hsq := sq_le_sum_card_of_heightLE_two (unionClosed_D00 hF) hh
  -- trimming changes nothing inside `E`
  have e1 := filter_P10 (x := x) (he.not_cy_subset hd)
  have e2 := filter_P01 (y := y) (he.not_cx_subset hd)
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
    have := wout_ge hF (c := 1) fun G hG hGE => (he.quota hF hG hGE).1 (by omega)
    omega
  have hq2 : 7 * (R + 1) < 6 * ((R₁₀).card + (R₀₁).card) →
      2 * (ground F).card + (D₀₀).card ≤ ∑ z ∈ E, freq F₀₀ z := fun hlt => by
    have := wout_ge hF (c := 2) fun G hG hGE => (he.quota hF hG hGE).2 (by omega)
    omega
  have hsq' : ((D₀₀).card - 1) ^ 2 ≤ ∑ z ∈ E, freq F₀₀ z :=
    hsq.trans (by rw [wout_split]; exact Nat.le_add_right _ _)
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
