import MathProofs.FranklHeightSix.Band.Basic
import MathProofs.FranklHeightSix.Height
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Size bands: a large cross union (`EXCLUDE-NEXT.md`, `EXCLUDE-S3.md`, `s4/`, `s5/`)

Here `|F| = 4n + 2k` and `E` is a member containing both coordinates, outside the staircase, which
misses a set `B` of `b ≥ 3` points and is the only union of a member of `F10` and a member of `F01`
leaving more than two points uncovered (`LargeCross`). Nothing here depends on the sizes of the
cells. This holds when the members containing both coordinates are the staircase and `E`
(`ExceptionalPair`, the cases with `p = 1`, `ExceptionalPair.toLargeCross`), and in the case
`(p, q) = (2, 0)` when `E` is the only large cross union (`Band/TwoZero.lean`). Write `R10`, `R01`
for the members of `F10`, `F01` inside `E` (sizes `u`, `v`) and `D00` for the members of `F00`
inside `E` (size `d`).

* **Rectangle** (`LargeCross.union_eq`): `X ∈ R10`, `Y ∈ R01` give `X ∪ Y = E`. Any other pair
  covers all but two points (`LargeCross.pair_le_two_of_not`).
* **Averaging** (`LargeCross.avg_le`) over subfamilies `P ⊆ F10`, `Q ⊆ F01` of `r` members
  each: if `f00(z) + r ≤ e(z) + a_z + b_z` on `V`, now with `a_z`, `b_z` counted in `P`, `Q`, then
  `r ∑_V f00 + 2u'v' ≤ u'v' |V \ E| + 2r² + r ∑_V e`, with `u'`, `v'` the members of `P`, `Q`
  inside `E` (the pair sum is `LargeCross.pair_sum_le`).
* **`D00` has height two** (`LargeCross.heightLE_D00_two`) given a member `X₀ ∈ F10` inside
  `E`: a chain `G1 ⊂ G2 ⊂ G3` extends by `G3 ∪ X₀ ⊂ E ⊂ C_a ⊂ U` (`LargeCross.heightLE_D00`).
  So `d ≤ n - b - 1` (`LargeCross.card_D00_le`), and `C_y, C_x ⊄ E` once some member of `F00`
  is not inside `E` (`LargeCross.not_cy_subset_of_lt`).
* **Projection** (`LargeCross.proj`): for `G ∈ F00` with `G ⊄ E`, `X ↦ X ∪ G` gives
  `u ≤ |F10 \ R10| 2^{g₁}`, `v ≤ |F01 \ R01| 2^{g₂}` with `g₁ + g₂ ≤ |E ∩ G|`. With a member `T`
  of `F00` not inside `E` set apart, the trace of `F00` on `E` is at least `|E ∩ T|` plus the
  quotas of the others (`LargeCross.wout_ge_top`).
* **Height two above a chain** (`LargeCross.heightLE_of_chain`, `LargeCross.sides_le`): below a
  chain `E ⊂ M₁ ⊂ M₂ ⊂ U` of members, the two rectangle sides have height two and `u + v ≤ n - b`.
* **Attached or atomic** (`LargeCross.split`): either some `C_a` (`a ∈ B`) misses another
  point, and then `E ⊂ C_a ⊂ C_z ⊂ U` gives `u + v ≤ n - b` and `d ≤ 1`; or every `C_a` misses
  only `a` (`κ = 1`).
* **Traces through the staircase** (`trace_le_of_mem_stair`, `incidence_of_trace`): if `E ∪ G` is a
  staircase member, `G` misses at most `κ` points of `B`, where `|U \ C_a| ≤ κ` for `a ∈ B`; such
  per-member bounds give `(b - κ)` times the members not inside `E` below their total frequency
  outside `E`.
* **Traces through a realization** (`LargeCross.trace_le_two`): if `E = X₀ ∪ Y₀` with `X₀ ∈ F10`,
  `Y₀ ∈ F01`, a member `G ∈ F00` not inside `E` misses at most two points of `B`, since
  `(G ∪ X₀) ∪ Y₀` is a cross union other than `E`.

With `F11 = S ∪ {E}` (`ExceptionalPair`):

* **Deficit cancellation** (`ExceptionalPair.point_cells`): at a point `z`,
  `f00(z) + N10 + N01 ≤ n + 1 + k + [z ∉ E] + a_z + b_z`, with `a_z`, `b_z` the members of `F10`,
  `F01` missing `z`.
* **Traces and incidence** (`ExceptionalPair.trace`, `ExceptionalPair.incidence_total`,
  `ExceptionalPair.trace_weight`): `E ∪ G` is a staircase member for every `G ⊄ E`, so `G` misses at
  most `κ` points of `B` (`κ = 2` by principal complements, `ExceptionalPair.principal_le_two`), and
  each point of `B` lies in at most `n + 2 + k` members outside `F11`.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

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

/-! Notation for the cells of a pair `x, y`, the cells trimmed of their maxima, and the members
inside `E` (`open scoped PairCells`). -/

namespace PairCells

set_option hygiene false in
scoped notation "F₁₀" => Finset.filter (fun A => x ∈ A ∧ y ∉ A) F
set_option hygiene false in
scoped notation "F₀₁" => Finset.filter (fun A => x ∉ A ∧ y ∈ A) F
set_option hygiene false in
scoped notation "F₀₀" => Finset.filter (fun A => x ∉ A ∧ y ∉ A) F
set_option hygiene false in
scoped notation "F₁₁" => Finset.filter (fun A => x ∈ A ∧ y ∈ A) F
set_option hygiene false in
scoped notation "P₁₀" => Finset.erase (Finset.filter (fun A => x ∈ A ∧ y ∉ A) F) (avoidTop F y)
set_option hygiene false in
scoped notation "P₀₁" => Finset.erase (Finset.filter (fun A => x ∉ A ∧ y ∈ A) F) (avoidTop F x)
set_option hygiene false in
scoped notation "R₁₀" => Finset.filter (fun A => A ⊆ E) (Finset.filter (fun A => x ∈ A ∧ y ∉ A) F)
set_option hygiene false in
scoped notation "R₀₁" => Finset.filter (fun A => A ⊆ E) (Finset.filter (fun A => x ∉ A ∧ y ∈ A) F)
set_option hygiene false in
scoped notation "D₀₀" => Finset.filter (fun A => A ⊆ E) (Finset.filter (fun A => x ∉ A ∧ y ∉ A) F)

end PairCells

open scoped PairCells

/-- **Traces through the staircase.** If `E ∪ G` is a staircase member, `G` misses at most `κ`
points outside `E`, where `|U \ C_a| ≤ κ` for every point `a` outside `E`: `E ∪ G` is `U` or some
`C_a` with `a ∉ E`, and the missed points lie outside `C_a`. -/
theorem trace_le_of_mem_stair {x y : α} {E G : Finset α} {κ : ℕ}
    (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) (hS : E ∪ G ∈ stair F x y) :
    ((ground F \ E) \ G).card ≤ κ := by
  unfold stair at hS
  rcases mem_insert.1 hS with h' | h'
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

/-- **Incidence from traces**: if each member of `T` not inside `E` misses at most `κ` points
outside `E`, then `(b - κ)` times their number is at most the total frequency of `T` outside `E`. -/
theorem incidence_of_trace {T : Finset (Finset α)} {E : Finset α} {κ : ℕ}
    (htr : ∀ G ∈ T, ¬ G ⊆ E → ((ground F \ E) \ G).card ≤ κ) :
    ((ground F \ E).card - κ) * (T.filter (fun G => ¬ G ⊆ E)).card ≤
      ∑ z ∈ ground F \ E, freq T z := by
  rw [sum_freq_eq_sum_card_inter, ← sum_filter_add_sum_filter_not T (fun G => ¬ G ⊆ E)]
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun G hG => ?_
  obtain ⟨hGT, hGE⟩ := mem_filter.1 hG
  have h1 := htr G hGT hGE
  have h2 := card_sdiff_add_card_inter (ground F \ E) G
  omega

/-- A member `E` containing both coordinates of a band pair, outside the staircase and missing at
least three points, such that every other union of a member of `F10` and a member of `F01` leaves
at most two points uncovered: `E` is the only large cross union. -/
structure LargeCross (F : Finset (Finset α)) (x y : α) (E : Finset α) (k : ℕ) : Prop
    extends BandPair F x y k where
  mem_both : E ∈ F₁₁
  not_stair : E ∉ stair F x y
  three_le : 3 ≤ (ground F \ E).card
  small : ∀ X ∈ F₁₀, ∀ Y ∈ F₀₁, X ∪ Y ≠ E →
    ((ground F).filter (fun z => z ∉ X ∧ z ∉ Y)).card ≤ 2

namespace LargeCross

variable {x y : α} {E : Finset α} {k : ℕ}

/-! ### The member `E` -/

theorem E_mem (hc : LargeCross F x y E k) : E ∈ F := (mem_filter.1 hc.mem_both).1

theorem x_mem_E (hc : LargeCross F x y E k) : x ∈ E := (mem_filter.1 hc.mem_both).2.1

theorem y_mem_E (hc : LargeCross F x y E k) : y ∈ E := (mem_filter.1 hc.mem_both).2.2

theorem E_subset (hc : LargeCross F x y E k) : E ⊆ ground F := subset_ground hc.E_mem

theorem card_E (hc : LargeCross F x y E k) : (ground F \ E).card + E.card = (ground F).card :=
  card_sdiff_add_card_eq_card hc.E_subset

theorem two_le_card_E (hc : LargeCross F x y E k) : 2 ≤ E.card := by
  have := card_le_card (show ({x, y} : Finset α) ⊆ E by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hc.x_mem_E
    · rw [mem_singleton.1 hz]; exact hc.y_mem_E)
  rwa [card_pair hc.ne] at this

/-- `E ⊂ C_a` for every point `a` outside `E`: `E ⊆ C_a`, and `E = C_a` would make `E` a
staircase member. -/
theorem ssubset_avoidTop (hc : LargeCross F x y E k) {a : α} (ha : a ∈ ground F \ E) :
    E ⊂ avoidTop F a := by
  obtain ⟨haU, haE⟩ := mem_sdiff.1 ha
  refine Finset.ssubset_iff_subset_ne.2 ⟨subset_avoidTop hc.E_mem haE, fun heq => hc.not_stair ?_⟩
  rw [heq]
  unfold stair
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.2 ⟨fun e => haE (e ▸ hc.y_mem_E),
    mem_erase.2 ⟨fun e => haE (e ▸ hc.x_mem_E), haU⟩⟩))

/-! ### The rectangle -/

/-- **Rectangle.** Members `X ∈ F10`, `Y ∈ F01` inside `E` have union `E`: any other union would
miss at most two points, but it misses the `b ≥ 3` points outside `E`. -/
theorem union_eq (hc : LargeCross F x y E k) {X Y : Finset α} (hX : X ∈ F₁₀) (hY : Y ∈ F₀₁)
    (hXE : X ⊆ E) (hYE : Y ⊆ E) : X ∪ Y = E := by
  by_contra hne
  have hsub : ground F \ E ⊆ (ground F).filter (fun z => z ∉ X ∧ z ∉ Y) := by
    intro z hz
    obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hz
    exact mem_filter.2 ⟨hzU, fun h'' => hzE (hXE h''), fun h'' => hzE (hYE h'')⟩
  have := card_le_card hsub
  have := hc.small X hX Y hY hne
  have := hc.three_le
  omega

/-- A pair `X ∈ F10`, `Y ∈ F01` not both inside `E` leaves at most two points uncovered. -/
theorem pair_le_two_of_not (hc : LargeCross F x y E k) {X Y : Finset α} (hX : X ∈ F₁₀)
    (hY : Y ∈ F₀₁) (hn : ¬ (X ⊆ E ∧ Y ⊆ E)) :
    ((ground F).filter (fun z => z ∉ X ∧ z ∉ Y)).card ≤ 2 :=
  hc.small X hX Y hY fun h' =>
    hn ⟨fun _ hz => h' ▸ mem_union_left _ hz, fun _ hz => h' ▸ mem_union_right _ hz⟩

/-! ### Averaging -/

/-- The pair sum over subfamilies `P ⊆ F10`, `Q ⊆ F01` of `r` members each: the `u'v'` pairs
inside `E` leave `V \ E` uncovered, the others at most two points. -/
theorem pair_sum_le (hc : LargeCross F x y E k) {P Q : Finset (Finset α)} (hP : P ⊆ F₁₀)
    (hQ : Q ⊆ F₀₁) {r : ℕ} (hPr : P.card = r) (hQr : Q.card = r) {V : Finset α}
    (hV : V ⊆ ground F) :
    ∑ p ∈ P ×ˢ Q, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        (P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card * 2 ≤
      (P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card * (V \ E).card +
        r * r * 2 := by
  have hs := sum_le_split (s := P ×ˢ Q) (fun p => p.1 ⊆ E ∧ p.2 ⊆ E)
    (fun p => (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card) (A := (V \ E).card) (B := 2)
    (fun p hp hin => by
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      have hU := hc.union_eq (hP h1) (hQ h2) hin.1 hin.2
      refine card_le_card fun z hz => ?_
      obtain ⟨hzV, hz1, hz2⟩ := mem_filter.1 hz
      refine mem_sdiff.2 ⟨hzV, fun hzE => ?_⟩
      rw [← hU] at hzE
      rcases mem_union.1 hzE with h' | h'
      · exact hz1 h'
      · exact hz2 h')
    (fun p hp hin => by
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      refine le_trans (card_le_card fun z hz => ?_) (hc.pair_le_two_of_not (hP h1) (hQ h2) hin)
      obtain ⟨hzV, hz⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨hV hzV, hz⟩)
  have hN1 : ((P ×ˢ Q).filter (fun p => p.1 ⊆ E ∧ p.2 ⊆ E)).card =
      (P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card := by
    rw [show (P ×ˢ Q).filter (fun p => p.1 ⊆ E ∧ p.2 ⊆ E) =
      P.filter (fun A => A ⊆ E) ×ˢ Q.filter (fun A => A ⊆ E) from
      filter_product (fun A => A ⊆ E) (fun A => A ⊆ E), card_product]
  have hN := card_filter_add_card_filter_not (s := P ×ˢ Q) (fun p => p.1 ⊆ E ∧ p.2 ⊆ E)
  rw [card_product, hPr, hQr] at hN
  rw [← hN1, ← hN, add_mul]
  omega

/-- **Averaging** over subfamilies `P ⊆ F10`, `Q ⊆ F01` of `r` members each: if
`f00(z) + r ≤ e(z) + a_z + b_z` at the points of `V` in some member of `F00`, with `a_z`, `b_z`
the members of `P`, `Q` missing `z`, then `r ∑_V f00 + 2u'v' ≤ u'v' |V \ E| + 2r² + r ∑_V e`,
with `u'`, `v'` the members of `P`, `Q` inside `E`. -/
theorem avg_le (hc : LargeCross F x y E k) {P Q : Finset (Finset α)} (hP : P ⊆ F₁₀)
    (hQ : Q ⊆ F₀₁) {r : ℕ} (hPr : P.card = r) (hQr : Q.card = r) {V : Finset α}
    (hV : V ⊆ ground F) (e : α → ℕ)
    (hpt : ∀ z ∈ V, 0 < freq F₀₀ z →
      freq F₀₀ z + r ≤ e z + (P.filter (z ∉ ·)).card + (Q.filter (z ∉ ·)).card) :
    r * ∑ z ∈ V, freq F₀₀ z +
        (P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card * 2 ≤
      (P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card * (V \ E).card +
        r * r * 2 + r * ∑ z ∈ V, e z := by
  have h1 := avg_sum (V := V) (freq F₀₀) e hPr hQr hpt
  have h2 := hc.pair_sum_le hP hQ hPr hQr hV
  omega

/-! ### Members inside `E` -/

/-- The members strictly inside `E` lose one height unit for `E` and one for each member of a
strictly increasing list above `E`. -/
theorem heightLE_below (hc : LargeCross F x y E k) (hF : IsMinimum 6 F) (L : List (Finset α))
    {m : ℕ} (hm : m + (L.length + 1) = 6) (hL : ∀ B ∈ L, B ∈ F) (hEL : ∀ B ∈ L, E ⊂ B)
    (hpw : L.Pairwise (· ⊂ ·)) : HeightLE (F.filter (· ⊂ E)) m := by
  refine HeightLE.of_tops (E :: L) ?_ ?_ (filter_subset _ _) ?_ (List.pairwise_cons.2 ⟨hEL, hpw⟩)
  · rw [List.length_cons, hm]; exact hF.counterexample.height
  · intro B hB
    rcases List.mem_cons.1 hB with rfl | hB
    · exact hc.E_mem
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
theorem heightLE_D00 (hc : LargeCross F x y E k) (hF : IsMinimum 6 F) {m : ℕ}
    (hm : HeightLE (F.filter (· ⊂ E)) (m + 1)) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀)
    (hX₀E : X₀ ⊆ E) : HeightLE D₀₀ m := by
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  have hsub : D₀₀ ⊆ F.filter (· ⊂ E) := by
    intro A hA
    obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
    obtain ⟨hAF, -, hyA⟩ := mem_filter.1 hA00
    exact mem_filter.2 ⟨hAF, Finset.ssubset_iff_subset_ne.2 ⟨hAE, fun e => hyA (e ▸ hc.y_mem_E)⟩⟩
  refine HeightLE.of_lift hm hsub (· ∪ X₀) fun A hA => ?_
  obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
  obtain ⟨hAF, -, hyA⟩ := mem_filter.1 hA00
  refine ⟨mem_filter.2 ⟨hF.counterexample.closed _ hAF _ hX₀F,
    Finset.ssubset_iff_subset_ne.2 ⟨union_subset hAE hX₀E, fun e => ?_⟩⟩, fun hm => ?_,
    subset_union_left⟩
  · have hy' : y ∈ A ∪ X₀ := e ▸ hc.y_mem_E
    rcases mem_union.1 hy' with h' | h'
    · exact hyA h'
    · exact hyX₀ h'
  · exact (mem_filter.1 (mem_filter.1 hm).1).2.1 (mem_union_right _ hxX₀)

/-- **`D00` has height two**, given a member `X₀ ∈ F10` inside `E`: the members strictly inside `E`
lie below `E ⊂ C_a ⊂ U` for a point `a` outside `E`, so they have height three, and the lift
`G ↦ G ∪ X₀` loses one more unit. -/
theorem heightLE_D00_two (hc : LargeCross F x y E k) (hF : IsMinimum 6 F) {X₀ : Finset α}
    (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) : HeightLE D₀₀ 2 := by
  obtain ⟨a, ha⟩ : (ground F \ E).Nonempty := by
    rw [← card_pos]; have := hc.three_le; omega
  have haC : avoidTop F a ⊂ ground F := Finset.ssubset_iff_subset_ne.2
    ⟨avoidTop_subset_ground a, avoidTop_ne_ground (mem_sdiff.1 ha).1⟩
  have hbelow := hc.heightLE_below hF [avoidTop F a, ground F] (m := 3) rfl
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
      · exact hc.ssubset_avoidTop ha
      · exact (hc.ssubset_avoidTop ha).trans haC)
    (List.pairwise_cons.2 ⟨by
        intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rw [hB]; exact haC, List.pairwise_singleton _ _⟩)
  exact hc.heightLE_D00 hF hbelow hX₀ hX₀E

/-- With height two, `d ≤ n - b - 1`: `D00` lives on `E \ {x, y}`. -/
theorem card_D00_le (hc : LargeCross F x y E k) (hF : IsMinimum h F) (hh : HeightLE D₀₀ 2) :
    (D₀₀).card + (ground F \ E).card + 1 ≤ (ground F).card := by
  have hcard := card_le_of_heightLE_two (unionClosed_D00 hF) hh (K := ∅)
    (by intro A _; exact empty_subset A)
  rw [sdiff_empty] at hcard
  have hsub : ground D₀₀ ⊆ (E.erase x).erase y := by
    intro z hz
    obtain ⟨A, hA, hzA⟩ := mem_ground.1 hz
    obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
    obtain ⟨-, hxA, hyA⟩ := mem_filter.1 hA00
    exact mem_erase.2 ⟨fun e => hyA (e ▸ hzA), mem_erase.2 ⟨fun e => hxA (e ▸ hzA), hAE hzA⟩⟩
  have h2 := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.2 ⟨hc.ne.symm, hc.y_mem_E⟩), card_erase_of_mem hc.x_mem_E]
    at h2
  have := hc.card_E
  have := hc.two_le_card_E
  omega

/-- `C_y ⊄ E` when some member of `F00` is not inside `E`: every member avoiding `y` lies in
`C_y`. -/
theorem not_cy_subset_of_lt (hd : (D₀₀).card < (F₀₀).card) : ¬ avoidTop F y ⊆ E := by
  intro hC
  have heq : D₀₀ = F₀₀ := filter_true_of_mem fun A hA =>
    (subset_avoidTop (mem_filter.1 hA).1 (mem_filter.1 hA).2.2).trans hC
  rw [heq] at hd
  exact lt_irrefl _ hd

/-- `C_x ⊄ E`, likewise. -/
theorem not_cx_subset_of_lt (hd : (D₀₀).card < (F₀₀).card) : ¬ avoidTop F x ⊆ E := by
  intro hC
  have heq : D₀₀ = F₀₀ := filter_true_of_mem fun A hA =>
    (subset_avoidTop (mem_filter.1 hA).1 (mem_filter.1 hA).2.1).trans hC
  rw [heq] at hd
  exact lt_irrefl _ hd

theorem filter_P10 (hC : ¬ avoidTop F y ⊆ E) : (P₁₀).filter (fun A => A ⊆ E) = R₁₀ := by
  rw [filter_erase]
  exact erase_eq_of_notMem fun hm => hC (mem_filter.1 hm).2

theorem filter_P01 (hC : ¬ avoidTop F x ⊆ E) : (P₀₁).filter (fun A => A ⊆ E) = R₀₁ := by
  rw [filter_erase]
  exact erase_eq_of_notMem fun hm => hC (mem_filter.1 hm).2

/-! ### Projection -/

/-- The points of `E` missed by some member of `R10` and by some member of `R01` are disjoint (the
rectangle). -/
theorem disjoint_Q (hc : LargeCross F x y E k) :
    Disjoint (((E.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X))
      (((E.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)) := by
  rw [disjoint_left]
  intro z hz1 hz2
  obtain ⟨hzE', X, hX, hzX⟩ := mem_filter.1 hz1
  obtain ⟨-, Y, hY, hzY⟩ := mem_filter.1 hz2
  have hU := hc.union_eq (mem_filter.1 hX).1 (mem_filter.1 hY).1 (mem_filter.1 hX).2
    (mem_filter.1 hY).2
  have hzE : z ∈ E := mem_of_mem_erase (mem_of_mem_erase hzE')
  rw [← hU, mem_union] at hzE
  rcases hzE with h' | h'
  · exact hzX h'
  · exact hzY h'

/-- **Projection.** For `G ∈ F00` with `G ⊄ E`: `u ≤ |F10 \ R10| 2^{g₁}`,
`v ≤ |F01 \ R01| 2^{g₂}` with `g₁ + g₂ ≤ |E ∩ G|`. -/
theorem proj (hc : LargeCross F x y E k) (hF : IsMinimum 6 F) {G : Finset α} (hG : G ∈ F₀₀)
    (hGE : ¬ G ⊆ E) :
    ∃ g₁ g₂, g₁ + g₂ ≤ (E ∩ G).card ∧
      (R₁₀).card ≤ ((F₁₀).filter (fun A => ¬ A ⊆ E)).card * 2 ^ g₁ ∧
      (R₀₁).card ≤ ((F₀₁).filter (fun A => ¬ A ⊆ E)).card * 2 ^ g₂ := by
  obtain ⟨hGF, hxG, hyG⟩ := mem_filter.1 hG
  refine ⟨(G ∩ ((E.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X)).card,
    (G ∩ ((E.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)).card, ?_, ?_, ?_⟩
  · have hdj : Disjoint (G ∩ ((E.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X))
        (G ∩ ((E.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)) :=
      Disjoint.mono inter_subset_right inter_subset_right hc.disjoint_Q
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

/-- `W_E ≥ w_d + |E ∩ T| + c (m - 1)` for a member `T ∈ F00` not inside `E`, with `w_d` the total
size of `D00` and `m` the members of `F00` not inside `E`, when each of them other than `T` meets
`E` at least `c` times. -/
theorem wout_ge_top {T : Finset α} (hT : T ∈ F₀₀) (hTE : ¬ T ⊆ E) {c : ℕ}
    (hc : ∀ G ∈ F₀₀, ¬ G ⊆ E → G ≠ T → c ≤ (E ∩ G).card) :
    ∑ G ∈ D₀₀, G.card + (E ∩ T).card + c * (((F₀₀).filter (fun G => ¬ G ⊆ E)).card - 1) ≤
      ∑ z ∈ E, freq F₀₀ z := by
  have hTm : T ∈ (F₀₀).filter (fun G => ¬ G ⊆ E) := mem_filter.2 ⟨hT, hTE⟩
  rw [wout_split, ← add_sum_erase _ (fun G => (E ∩ G).card) hTm]
  have h2 := card_nsmul_le_sum (((F₀₀).filter (fun G => ¬ G ⊆ E)).erase T)
    (fun G => (E ∩ G).card) c fun G hG =>
      hc G (mem_filter.1 (mem_of_mem_erase hG)).1 (mem_filter.1 (mem_of_mem_erase hG)).2
        (ne_of_mem_erase hG)
  rw [smul_eq_mul, card_erase_of_mem hTm] at h2
  have := Nat.mul_comm c (((F₀₀).filter (fun G => ¬ G ⊆ E)).card - 1)
  omega

/-! ### Height two above a chain, attached or atomic -/

/-- Below a chain `E ⊂ M₁ ⊂ M₂ ⊂ U` of members, the members strictly inside `E` have height two. -/
theorem heightLE_of_chain (hc : LargeCross F x y E k) (hF : IsMinimum 6 F) {M₁ M₂ : Finset α}
    (hM₁ : M₁ ∈ F) (hM₂ : M₂ ∈ F) (h1 : E ⊂ M₁) (h2 : M₁ ⊂ M₂) (h3 : M₂ ⊂ ground F) :
    HeightLE (F.filter (· ⊂ E)) 2 :=
  hc.heightLE_below hF [M₁, M₂, ground F] (m := 2) rfl
    (by
      intro B hB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl
      · exact hM₁
      · exact hM₂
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

/-- **The rectangle sides with height two**: if the members strictly inside `E` have height two,
so do `R10` and `R01`, whose variable points are disjoint subsets of `E \ {x, y}`
(`card_le_side`, `LargeCross.disjoint_Q`); so `u + v + b ≤ n`. -/
theorem sides_le (hc : LargeCross F x y E k) (hF : IsMinimum 6 F)
    (hbelow : HeightLE (F.filter (· ⊂ E)) 2) :
    (R₁₀).card + (R₀₁).card + (ground F \ E).card ≤ (ground F).card := by
  have hRX : HeightLE R₁₀ 2 := hbelow.mono fun X hX => by
    obtain ⟨hX10, hXE⟩ := mem_filter.1 hX
    obtain ⟨hXF, -, hyX⟩ := mem_filter.1 hX10
    exact mem_filter.2 ⟨hXF, Finset.ssubset_iff_subset_ne.2 ⟨hXE, fun e => hyX (e ▸ hc.y_mem_E)⟩⟩
  have hRY : HeightLE R₀₁ 2 := hbelow.mono fun Y hY => by
    obtain ⟨hY01, hYE⟩ := mem_filter.1 hY
    obtain ⟨hYF, hxY, -⟩ := mem_filter.1 hY01
    exact mem_filter.2 ⟨hYF, Finset.ssubset_iff_subset_ne.2 ⟨hYE, fun e => hxY (e ▸ hc.x_mem_E)⟩⟩
  have su := card_le_side (unionClosed_R10 hF) hRX (fun X hX => (mem_filter.1 hX).2)
    (fun _ _ X' hX' _ => (mem_filter.1 (mem_filter.1 hX').1).2.1)
    (fun X hX _ _ hyX => absurd hyX (mem_filter.1 (mem_filter.1 hX).1).2.2)
  have sv := card_le_side (unionClosed_R01 hF) hRY (fun Y hY => (mem_filter.1 hY).2)
    (fun Y hY _ _ hxY => absurd hxY (mem_filter.1 (mem_filter.1 hY).1).2.1)
    (fun _ _ Y' hY' _ => (mem_filter.1 (mem_filter.1 hY').1).2.2)
  have hQ := card_le_card (union_subset
    (filter_subset (fun z => ∃ X ∈ R₁₀, z ∉ X) ((E.erase x).erase y))
    (filter_subset (fun z => ∃ Y ∈ R₀₁, z ∉ Y) ((E.erase x).erase y)))
  rw [card_union_of_disjoint hc.disjoint_Q,
    card_erase_of_mem (mem_erase.2 ⟨hc.ne.symm, hc.y_mem_E⟩), card_erase_of_mem hc.x_mem_E] at hQ
  have := hc.card_E
  have := hc.two_le_card_E
  omega

/-- Either some `C_a` (`a ∉ E`) misses a second point, and then `E ⊂ C_a ⊂ C_z ⊂ U` gives both
rectangle sides height two (`u + v ≤ n - b`) and `d ≤ 1`; or every `C_a` misses only `a`. -/
theorem split (hc : LargeCross F x y E k) (hF : IsMinimum 6 F) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀)
    (hX₀E : X₀ ⊆ E) :
    ((R₁₀).card + (R₀₁).card + (ground F \ E).card ≤ (ground F).card ∧ (D₀₀).card ≤ 1) ∨
      ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ 1 := by
  by_cases hatt : ∃ a ∈ ground F \ E, ∃ z ∈ ground F, z ≠ a ∧ z ∉ avoidTop F a
  · left
    obtain ⟨a, ha, z, hzU, hza, hzC⟩ := hatt
    obtain ⟨haU, -⟩ := mem_sdiff.1 ha
    have h2 : avoidTop F a ⊂ avoidTop F z := Finset.ssubset_iff_subset_ne.2
      ⟨subset_avoidTop (hF.avoidTop_mem a) hzC,
        fun heq => hza (hF.avoidTop_injOn (mem_coe.2 haU) (mem_coe.2 hzU) heq).symm⟩
    have h3 : avoidTop F z ⊂ ground F :=
      Finset.ssubset_iff_subset_ne.2 ⟨avoidTop_subset_ground z, avoidTop_ne_ground hzU⟩
    have hbelow := hc.heightLE_of_chain hF (hF.avoidTop_mem a) (hF.avoidTop_mem z)
      (hc.ssubset_avoidTop ha) h2 h3
    exact ⟨hc.sides_le hF hbelow,
      card_le_one_of_heightLE_one (unionClosed_D00 hF) (hc.heightLE_D00 hF hbelow hX₀ hX₀E)⟩
  · right
    intro a ha
    simp only [not_exists, not_and, not_not] at hatt
    refine le_trans (card_le_card (show ground F \ avoidTop F a ⊆ {a} from fun z hz => ?_))
      (card_singleton a).le
    obtain ⟨hzU, hzC⟩ := mem_sdiff.1 hz
    by_contra hza
    exact hzC (hatt a ha z hzU fun e => hza (mem_singleton.2 e))

/-! ### Traces through a realization -/

/-- **Traces through a realization**: if `E = X₀ ∪ Y₀` with `X₀ ∈ F10` and `Y₀ ∈ F01`, a member
`G ∈ F00` not inside `E` misses at most two points outside `E`, since `(G ∪ X₀) ∪ Y₀ = G ∪ E` is
a cross union other than `E`. -/
theorem trace_le_two (hc : LargeCross F x y E k) (hF : IsMinimum h F) {X₀ Y₀ : Finset α}
    (hX₀ : X₀ ∈ F₁₀) (hY₀ : Y₀ ∈ F₀₁) (hE : X₀ ∪ Y₀ = E) {G : Finset α} (hG : G ∈ F₀₀)
    (hGE : ¬ G ⊆ E) : ((ground F \ E) \ G).card ≤ 2 := by
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  obtain ⟨hGF, -, hyG⟩ := mem_filter.1 hG
  have hGX : G ∪ X₀ ∈ F₁₀ := mem_filter.2 ⟨hF.counterexample.closed _ hGF _ hX₀F,
    mem_union_right _ hxX₀, by rw [mem_union, not_or]; exact ⟨hyG, hyX₀⟩⟩
  have hne : G ∪ X₀ ∪ Y₀ ≠ E := fun heq =>
    hGE fun z hz => heq ▸ mem_union_left _ (mem_union_left _ hz)
  refine le_trans (card_le_card fun z hz => ?_) (hc.small _ hGX Y₀ hY₀ hne)
  obtain ⟨hzBE, hzG⟩ := mem_sdiff.1 hz
  obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hzBE
  rw [← hE, mem_union, not_or] at hzE
  refine mem_filter.2 ⟨hzU, ?_, hzE.2⟩
  rw [mem_union, not_or]
  exact ⟨hzG, hzE.1⟩

end LargeCross

/-- The members containing both coordinates of a band pair are the staircase and one more member
`E`, which misses at least three points, on `n ≥ 8` points. -/
structure ExceptionalPair (F : Finset (Finset α)) (x y : α) (E : Finset α) (k : ℕ) : Prop
    extends BandPair F x y k where
  both : F.filter (fun A => x ∈ A ∧ y ∈ A) = insert E (stair F x y)
  not_stair : E ∉ stair F x y
  three_le : 3 ≤ (ground F \ E).card
  eight_le : 8 ≤ (ground F).card

namespace ExceptionalPair

variable {x y : α} {E : Finset α} {k : ℕ}

/-! ### The member `E` -/

theorem mem_both (he : ExceptionalPair F x y E k) : E ∈ F₁₁ := by
  rw [he.both]; exact mem_insert_self _ _

theorem E_mem (he : ExceptionalPair F x y E k) : E ∈ F := (mem_filter.1 he.mem_both).1

theorem x_mem_E (he : ExceptionalPair F x y E k) : x ∈ E := (mem_filter.1 he.mem_both).2.1

theorem y_mem_E (he : ExceptionalPair F x y E k) : y ∈ E := (mem_filter.1 he.mem_both).2.2

theorem E_subset (he : ExceptionalPair F x y E k) : E ⊆ ground F := subset_ground he.E_mem

theorem card_E (he : ExceptionalPair F x y E k) : (ground F \ E).card + E.card = (ground F).card :=
  card_sdiff_add_card_eq_card he.E_subset

theorem two_le_card_E (he : ExceptionalPair F x y E k) : 2 ≤ E.card := by
  have := card_le_card (show ({x, y} : Finset α) ⊆ E by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact he.x_mem_E
    · rw [mem_singleton.1 hz]; exact he.y_mem_E)
  rwa [card_pair he.ne] at this

theorem card_both (he : ExceptionalPair F x y E k) (hF : IsMinimum h F) :
    (F₁₁).card = (ground F).card := by
  rw [he.both, card_insert_of_notMem he.not_stair]
  exact hF.card_stair he.x_mem he.y_mem he.ne

theorem eq_or_mem_stair (he : ExceptionalPair F x y E k) {A : Finset α} (hA : A ∈ F₁₁) :
    A = E ∨ A ∈ stair F x y := by
  rw [he.both] at hA; exact mem_insert.1 hA

/-- **`E` is the only large cross union**: any other union of a member of `F10` and a member of
`F01` is a staircase member, which leaves at most two points uncovered (`BandPair.pair_le_two`). -/
theorem toLargeCross (he : ExceptionalPair F x y E k) (hF : IsMinimum 6 F) :
    LargeCross F x y E k where
  toBandPair := he.toBandPair
  mem_both := he.mem_both
  not_stair := he.not_stair
  three_le := he.three_le
  small X hX Y hY hne := by
    rcases he.eq_or_mem_stair (union_mem_both hF hX hY) with h' | h'
    · exact (hne h').elim
    · exact he.toBandPair.pair_le_two hF (by rw [he.card_both hF]; omega) hX h'

/-! ### Deficit cancellation -/

/-- **Deficit cancellation** at a point, for any cell sizes:
`f00(z) + N10 + N01 ≤ n + 1 + k + [z ∉ E] + a_z + b_z`, with `a_z`, `b_z` the members of `F10`,
`F01` missing `z`. -/
theorem point_cells (he : ExceptionalPair F x y E k) (hF : IsMinimum h F) {z : α}
    (hz : z ∈ ground F) :
    freq F₀₀ z + (F₁₀).card + (F₀₁).card ≤
      (ground F).card + 1 + k + (if z ∈ E then 0 else 1) + ((F₁₀).filter (z ∉ ·)).card +
        ((F₀₁).filter (z ∉ ·)).card := by
  have := he.toBandPair.point_miss hF hz
  rw [he.both, freq_insert he.not_stair] at this
  split_ifs at this ⊢ <;> omega

/-! ### Traces and incidence -/

/-- **Traces.** A member `G ⊄ E` misses at most `κ` points outside `E`: `E ∪ G` is a staircase
member (`trace_le_of_mem_stair`). -/
theorem trace (he : ExceptionalPair F x y E k) (hF : IsMinimum h F) {κ : ℕ}
    (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) {G : Finset α} (hG : G ∈ F)
    (hGE : ¬ G ⊆ E) : ((ground F \ E) \ G).card ≤ κ := by
  have hEG : E ∪ G ∈ F₁₁ := mem_filter.2 ⟨hF.counterexample.closed _ he.E_mem _ hG,
    mem_union_left _ he.x_mem_E, mem_union_left _ he.y_mem_E⟩
  rcases he.eq_or_mem_stair hEG with h' | h'
  · exact (hGE fun z hz => h' ▸ mem_union_right _ hz).elim
  · exact trace_le_of_mem_stair hκ h'

/-- **Principal complements** (`κ = 2`): given a member `X₀ ∈ F10` inside `E`, each `C_a` with
`a ∉ E` misses at most two points. -/
theorem principal_le_two (he : ExceptionalPair F x y E k) (hF : IsMinimum 6 F) {X₀ : Finset α}
    (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) :
    ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ 2 := by
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  intro a ha
  obtain ⟨haU, haE⟩ := mem_sdiff.1 ha
  exact hF.principal_card_le he.x_mem he.y_mem he.ne he.x_undom he.y_undom
    (by rw [he.card_both hF]; omega) haU (fun e => haE (e ▸ he.y_mem_E)) hX₀F hxX₀ hyX₀
    (fun h' => haE (hX₀E h'))

/-- **Incidence** for a subfamily `T`: `(b - κ)` times its members not inside `E` is at most its
total frequency outside `E`. -/
theorem incidence (he : ExceptionalPair F x y E k) (hF : IsMinimum h F) {κ : ℕ}
    (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) {T : Finset (Finset α)}
    (hT : T ⊆ F) :
    ((ground F \ E).card - κ) * (T.filter (fun G => ¬ G ⊆ E)).card ≤
      ∑ z ∈ ground F \ E, freq T z :=
  incidence_of_trace fun _ hG hGE => he.trace hF hκ (hT hG) hGE

/-- Outside `E`, a point lies in at most `n + 2 + k` members outside `F11`. -/
theorem point_out (he : ExceptionalPair F x y E k) (hF : IsMinimum h F) {z : α}
    (hz : z ∈ ground F \ E) : freq F₁₀ z + freq F₀₁ z + freq F₀₀ z ≤ (ground F).card + 2 + k := by
  obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hz
  have := he.toBandPair.point hF hzU
  rw [he.both, freq_insert he.not_stair, ite_eq_right hzE] at this
  omega

/-- **Incidence**, totalled over the three cells outside `F11`:
`(b - κ) T ≤ b (n + 2 + k)`, `T` the members not inside `E`. -/
theorem incidence_total (he : ExceptionalPair F x y E k) (hF : IsMinimum h F) {κ : ℕ}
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

/-! ### Trace weight -/

/-- **Trace weight.** The total size of `F00` is at least its trace on `E` plus `b - κ` for each
member of `F00` not inside `E`. -/
theorem trace_weight (he : ExceptionalPair F x y E k) (hF : IsMinimum h F) {κ : ℕ}
    (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) :
    ∑ z ∈ E, freq F₀₀ z + ((ground F \ E).card - κ) * ((F₀₀).filter (fun G => ¬ G ⊆ E)).card ≤
      ∑ z ∈ ground F, freq F₀₀ z := by
  have h1 := he.incidence hF hκ (filter_subset (fun A => x ∉ A ∧ y ∉ A) F)
  have h2 := sum_sdiff (f := freq F₀₀) he.E_subset
  omega

end ExceptionalPair

end FranklHeightSix
