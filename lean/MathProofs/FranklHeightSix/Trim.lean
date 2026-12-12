import MathProofs.FranklHeightSix.Floor

/-!
# Per-coordinate cell bounds with trimmed fibres (`EXCLUDE-NEXT.md`)

For a pair `x ≠ y` and a coordinate `z`, write `f10(z)`, `f01(z)`, `f00(z)` and `f11(z)` for the
numbers of members containing `z` in the four cells of `x, y`. Deficit cancellation reads
`2 (f10 + f01 + f00 + f11)(z) + 2n ≤ |F| + 2 f_S(z) + 4` (`IsMinimum.cells_deficit`).

The third band *trims* the fibres. The cell `F10` (containing `x`, not `y`) has the maximum `C_y`,
and `F01` has the maximum `C_x`. Every member avoiding both `x` and `y` lies below both maxima.
So deleting them changes neither the miss counts nor `f00` at any coordinate that some
`F00`-member contains (`filter_erase_not_mem`, `freq_erase_add_one`).

`avg_sum` is the averaging step used throughout. If `f(z) + r ≤ e(z) + a_z + b_z` whenever
`f(z) > 0`, where `a_z, b_z` count the members of two families of size `r` that miss `z`, then
`r ∑ f ≤ ∑_{(X,Y)} |V \ (X ∪ Y)| + r ∑ e`. With a per-pair bound `c` it gives
`∑ f ≤ c r + ∑ e` (`avg_bound`). If moreover `f(z) ≤ a_z` and `f(z) ≤ b_z` (*caps*), then
`(a_z - f(z))(b_z - f(z)) ≥ 0` gives `r ∑ f ≤ ∑_{(X,Y)} |V \ (X ∪ Y)| + ∑ f e` (`avg_sum_caps`).
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

/-- Deleting a member that contains `z` lowers the frequency of `z` by one. -/
theorem freq_erase_add_one {P : Finset (Finset α)} {T : Finset α} {z : α} (hT : T ∈ P)
    (hz : z ∈ T) : freq (P.erase T) z + 1 = freq P z := by
  unfold freq
  rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨hT, hz⟩)]
  exact Nat.sub_add_cancel (card_pos.2 ⟨T, mem_filter.2 ⟨hT, hz⟩⟩)

/-- Deleting a member that contains `z` does not change the members missing `z`. -/
theorem filter_erase_not_mem {P : Finset (Finset α)} {T : Finset α} {z : α} (hz : z ∈ T) :
    (P.erase T).filter (z ∉ ·) = P.filter (z ∉ ·) := by
  ext A
  simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => h.2 (e ▸ hz), h.1⟩, h.2⟩⟩

/-- `r · f ≤ a b + r e` from `f + r ≤ e + a + b` with `a, b ≤ r` (`(r - a)(r - b) ≥ 0`). -/
theorem mul_le_of_cells' {r f e a b : ℕ} (h : f + r ≤ e + a + b) (ha : a ≤ r) (hb : b ≤ r) :
    r * f ≤ a * b + r * e := by
  have hab : r * a + r * b ≤ r * r + a * b := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
    have : u * b ≤ u * (a + u) := Nat.mul_le_mul_left u hb
    nlinarith
  have hr : r * (f + r) ≤ r * (e + a + b) := Nat.mul_le_mul_left r h
  nlinarith

/-- **Averaging over pairs.** If `f(z) + r ≤ e(z) + a_z + b_z` at every `z ∈ V` with `f(z) > 0`,
where `a_z, b_z` count the members of `P`, `Q` (both of size `r`) missing `z`, then
`r ∑_V f ≤ ∑_{(X,Y) ∈ P × Q} |V \ (X ∪ Y)| + r ∑_V e`. -/
theorem avg_sum {V : Finset α} {P Q : Finset (Finset α)} {r : ℕ} (f e : α → ℕ)
    (hPr : P.card = r) (hQr : Q.card = r)
    (hpt : ∀ z ∈ V, 0 < f z →
      f z + r ≤ e z + (P.filter (z ∉ ·)).card + (Q.filter (z ∉ ·)).card) :
    r * ∑ z ∈ V, f z ≤
      ∑ p ∈ P ×ˢ Q, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card + r * ∑ z ∈ V, e z := by
  have hz : ∀ z ∈ V, r * f z ≤
      (P.filter (z ∉ ·)).card * (Q.filter (z ∉ ·)).card + r * e z := by
    intro z hzV
    rcases Nat.eq_zero_or_pos (f z) with h0 | hpos
    · rw [h0, mul_zero]; exact Nat.zero_le _
    · exact mul_le_of_cells' (hpt z hzV hpos) (hPr ▸ card_filter_le _ _)
        (hQr ▸ card_filter_le _ _)
  rw [← sum_mul_avoid_eq, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum hz

/-- `f r ≤ a b + f e` from `f + r ≤ e + a + b` with `f ≤ a` and `f ≤ b` (`(a - f)(b - f) ≥ 0`). -/
theorem mul_le_of_caps {r f e a b : ℕ} (h : f + r ≤ e + a + b) (ha : f ≤ a) (hb : f ≤ b) :
    f * r ≤ a * b + f * e := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
  have := Nat.mul_le_mul_left f h
  nlinarith [Nat.zero_le (s * t)]

/-- **Averaging with caps.** If `f(z) + r ≤ e(z) + a_z + b_z`, `f(z) ≤ a_z` and `f(z) ≤ b_z` at
every `z ∈ V` with `f(z) > 0`, where `a_z, b_z` count the members of `P`, `Q` missing `z`, then
`r ∑_V f ≤ ∑_{(X,Y) ∈ P × Q} |V \ (X ∪ Y)| + ∑_V f e`. -/
theorem avg_sum_caps {V : Finset α} {P Q : Finset (Finset α)} {r : ℕ} (f e : α → ℕ)
    (hpt : ∀ z ∈ V, 0 < f z →
      f z + r ≤ e z + (P.filter (z ∉ ·)).card + (Q.filter (z ∉ ·)).card ∧
        f z ≤ (P.filter (z ∉ ·)).card ∧ f z ≤ (Q.filter (z ∉ ·)).card) :
    r * ∑ z ∈ V, f z ≤
      ∑ p ∈ P ×ˢ Q, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card + ∑ z ∈ V, f z * e z := by
  have hz : ∀ z ∈ V, r * f z ≤
      (P.filter (z ∉ ·)).card * (Q.filter (z ∉ ·)).card + f z * e z := by
    intro z hzV
    rcases Nat.eq_zero_or_pos (f z) with h0 | hpos
    · rw [h0, mul_zero]; exact Nat.zero_le _
    · obtain ⟨h1, h2, h3⟩ := hpt z hzV hpos
      rw [mul_comm]
      exact mul_le_of_caps h1 h2 h3
  rw [← sum_mul_avoid_eq, mul_sum, ← sum_add_distrib]
  exact sum_le_sum hz

/-- **Averaging with a pair bound.** Under the hypotheses of `avg_sum`, if every pair leaves at most
`c` points of `V` uncovered, then `∑_V f ≤ c r + ∑_V e`. -/
theorem avg_bound {V : Finset α} {P Q : Finset (Finset α)} {r c : ℕ} (f e : α → ℕ)
    (hPr : P.card = r) (hQr : Q.card = r) (hr : 0 < r)
    (hpt : ∀ z ∈ V, 0 < f z →
      f z + r ≤ e z + (P.filter (z ∉ ·)).card + (Q.filter (z ∉ ·)).card)
    (hpair : ∀ X ∈ P, ∀ Y ∈ Q, (V.filter (fun z => z ∉ X ∧ z ∉ Y)).card ≤ c) :
    ∑ z ∈ V, f z ≤ c * r + ∑ z ∈ V, e z := by
  have h := avg_sum f e hPr hQr hpt
  have hs : ∑ p ∈ P ×ˢ Q, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card ≤ (P ×ˢ Q).card * c := by
    have := sum_le_card_nsmul (P ×ˢ Q) (fun p => (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card) c
      fun p hp => hpair p.1 (mem_product.1 hp).1 p.2 (mem_product.1 hp).2
    rwa [smul_eq_mul] at this
  rw [card_product, hPr, hQr] at hs
  refine Nat.le_of_mul_le_mul_left (c := r) ?_ hr
  calc r * ∑ z ∈ V, f z ≤ r * r * c + r * ∑ z ∈ V, e z := by omega
    _ = r * (c * r + ∑ z ∈ V, e z) := by ring

/-- A sum of naturals whose terms are at most `A` where `c` holds and at most `B` elsewhere. -/
theorem sum_le_split {ι : Type*} {s : Finset ι} (c : ι → Prop) [DecidablePred c] (g : ι → ℕ)
    {A B : ℕ} (hA : ∀ i ∈ s, c i → g i ≤ A) (hB : ∀ i ∈ s, ¬ c i → g i ≤ B) :
    ∑ i ∈ s, g i ≤ (s.filter c).card * A + (s.filter (fun i => ¬ c i)).card * B := by
  have h1 := sum_le_card_nsmul (s.filter c) g A fun i hi =>
    hA i (mem_filter.1 hi).1 (mem_filter.1 hi).2
  have h2 := sum_le_card_nsmul (s.filter (fun i => ¬ c i)) g B fun i hi =>
    hB i (mem_filter.1 hi).1 (mem_filter.1 hi).2
  rw [smul_eq_mul] at h1 h2
  calc ∑ i ∈ s, g i = ∑ i ∈ s.filter c, g i + ∑ i ∈ s.filter (fun i => ¬ c i), g i :=
        (sum_filter_add_sum_filter_not s c g).symm
    _ ≤ _ := Nat.add_le_add h1 h2

/-- Double counting: the frequencies summed over `V` count the traces on `V`. -/
theorem sum_freq_eq_sum_card_inter (T : Finset (Finset α)) (V : Finset α) :
    ∑ z ∈ V, freq T z = ∑ D ∈ T, (V ∩ D).card := by
  unfold freq
  rw [show (∑ z ∈ V, (T.filter (z ∈ ·)).card) = ∑ D ∈ T, (V.filter (· ∈ D)).card from
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun z D => z ∈ D)]
  exact sum_congr rfl fun D _ => by rw [filter_mem_eq_inter]

/-- **Cells and deficit cancellation** at a coordinate `z`:
`2 (f10 + f01 + f00 + f11)(z) + 2n ≤ |F| + 2 f_S(z) + 4`. -/
theorem IsMinimum.cells_deficit (hF : IsMinimum h F) {x y z : α} (hx : x ∈ ground F)
    (hy : y ∈ ground F) (hxy : x ≠ y) (hz : z ∈ ground F) :
    2 * (freq (F.filter (fun A => x ∈ A ∧ y ∉ A)) z + freq (F.filter (fun A => x ∉ A ∧ y ∈ A)) z +
        freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z + freq (F.filter (fun A => x ∈ A ∧ y ∈ A)) z) +
      2 * (ground F).card ≤ F.card + 2 * freq (stair F x y) z + 4 := by
  have c4 := card_four_cells (F.filter (z ∈ ·)) x y
  have e : ∀ (p : Finset α → Prop) [DecidablePred p],
      ((F.filter (z ∈ ·)).filter p).card = freq (F.filter p) z := by
    intro p _; unfold freq; rw [filter_comm]
  rw [e, e, e, e] at c4
  have hdef := hF.stair_deficit hx hy hxy hz
  have hfz : freq F z = (F.filter (z ∈ ·)).card := rfl
  omega

/-- The maxima of the singly-containing cells: `C_y` contains `x` but not `y`. -/
theorem IsMinimum.avoidTop_mem_cell (hF : IsMinimum h F) {x y : α} (hy : y ∈ ground F)
    (hxy : x ≠ y) (hux : Undominated F x) :
    avoidTop F y ∈ F.filter (fun A => x ∈ A ∧ y ∉ A) :=
  mem_filter.2 ⟨hF.avoidTop_mem y, hux y hy hxy.symm, not_mem_avoidTop y⟩

/-- A coordinate in a member avoiding `y` lies in `C_y`. -/
theorem mem_avoidTop_of_freq_pos {x y z : α} (hz : 0 < freq (F.filter (fun A => x ∉ A ∧ y ∉ A)) z) :
    z ∈ avoidTop F x ∧ z ∈ avoidTop F y := by
  obtain ⟨A, hA⟩ := card_pos.1 hz
  obtain ⟨hAF, hxA, hyA⟩ := by simpa [and_assoc] using hA
  exact ⟨subset_avoidTop hAF hxA hyA.2, subset_avoidTop hAF hyA.1 hyA.2⟩

end FranklHeightSix
