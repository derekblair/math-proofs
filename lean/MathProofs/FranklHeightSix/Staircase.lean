import MathProofs.FranklHeightSix.Minimality

/-!
# The staircase, the partner, and Tian's bound

Fix a critical coordinate `x` of a minimum counterexample `F` with `|F| = 2t`. The members
avoiding `x` form a smaller union-closed family, so by minimality some coordinate is in a
strict majority of them. Among those coordinates we take one, `y`, of largest frequency in
`F`; it is undominated (`IsMinimum.exists_partner`, the "globally undominated strict-majority
partner" of PR #138).

The *staircase* `stair F x y` consists of `U = ⋃ F` and the sets `C_a` for the `n - 2`
coordinates `a ≠ x, y`: `n - 1` distinct members, each containing both `x` and `y`.
Counting `y` gives Tian's bound `t ≥ 2n - 1`, that is `|F| ≥ 4n - 2` (Tian, Proposition 2.5).

If moreover `|F| ≤ 4n` (the first two size bands of PR #138, `t ∈ {2n - 1, 2n}`), the counts
are forced (`EXCLUDE-FLOOR.md`, "Proof"): `x, y` form a `FloorPair` — the members containing
both are exactly the staircase and `y` is critical — and exactly `n - 1` members avoid both.
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

/-- The staircase of the pair `x, y`: the universe and `C_a` for every other coordinate. -/
def stair (F : Finset (Finset α)) (x y : α) : Finset (Finset α) :=
  insert (ground F) ((((ground F).erase x).erase y).image (avoidTop F))

omit [DecidableEq α] in
/-- Members satisfying `p` split by `q`. -/
theorem card_filter_split (s : Finset (Finset α)) (p q : Finset α → Prop) [DecidablePred p]
    [DecidablePred q] :
    (s.filter (fun A => p A ∧ q A)).card + (s.filter (fun A => p A ∧ ¬q A)).card =
      (s.filter p).card := by
  have := card_filter_add_card_filter_not (s := s.filter p) q
  rwa [filter_filter, filter_filter] at this

theorem freq_pos_mem_ground {G : Finset (Finset α)} {z : α} (hz : 0 < freq G z) : z ∈ ground G := by
  obtain ⟨A, hA⟩ := card_pos.1 hz
  rw [mem_filter] at hA
  exact subset_ground hA.1 hA.2

/-- Staircase members contain both coordinates of the pair, when both are undominated. -/
theorem mem_of_mem_stair {x y : α} (hx : x ∈ ground F) (hy : y ∈ ground F)
    (hux : Undominated F x) (huy : Undominated F y) {A : Finset α} (hA : A ∈ stair F x y) :
    x ∈ A ∧ y ∈ A := by
  rcases mem_insert.1 hA with rfl | hA
  · exact ⟨hx, hy⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hA
    obtain ⟨hay, hax, hag⟩ := by simpa [and_assoc] using ha
    exact ⟨hux a hag hax, huy a hag hay⟩

/-- Splitting a family into the four cells of two coordinates. -/
theorem card_four_cells (s : Finset (Finset α)) (x y : α) :
    (s.filter (fun A => x ∈ A ∧ y ∈ A)).card + (s.filter (fun A => x ∈ A ∧ y ∉ A)).card +
      (s.filter (fun A => x ∉ A ∧ y ∈ A)).card + (s.filter (fun A => x ∉ A ∧ y ∉ A)).card =
      s.card := by
  have h1 := card_filter_split s (x ∈ ·) (y ∈ ·)
  have h2 := card_filter_split s (x ∉ ·) (y ∈ ·)
  have h3 := card_filter_add_card_filter_not (s := s) (x ∈ ·)
  omega

/-- The members containing `y`, split by `x`. -/
theorem freq_eq_cells (s : Finset (Finset α)) (x y : α) :
    (s.filter (fun A => x ∈ A ∧ y ∈ A)).card + (s.filter (fun A => x ∉ A ∧ y ∈ A)).card =
      freq s y := by
  have h := card_filter_split s (y ∈ ·) (x ∈ ·)
  have e1 : s.filter (fun A => y ∈ A ∧ x ∈ A) = s.filter (fun A => x ∈ A ∧ y ∈ A) := by
    ext A; simp [and_comm]
  have e2 : s.filter (fun A => y ∈ A ∧ ¬x ∈ A) = s.filter (fun A => x ∉ A ∧ y ∈ A) := by
    ext A; simp [and_comm]
  rw [e1, e2] at h
  exact h

/-- The setting of PR #138's first two size bands: `x` and its partner `y` are both critical
and undominated, and the members containing both are exactly the staircase. -/
structure FloorPair (F : Finset (Finset α)) (x y : α) : Prop where
  x_mem : x ∈ ground F
  y_mem : y ∈ ground F
  ne : x ≠ y
  x_undom : Undominated F x
  y_undom : Undominated F y
  x_crit : 2 * freq F x = F.card
  y_crit : 2 * freq F y = F.card
  both : F.filter (fun A => x ∈ A ∧ y ∈ A) = stair F x y

section Minimum

variable (hF : IsMinimum h F)
include hF

theorem IsMinimum.stair_subset {x y : α} : stair F x y ⊆ F := by
  intro A hA
  rcases mem_insert.1 hA with rfl | hA
  · exact hF.counterexample.closed.ground_mem hF.counterexample.nonempty
  · obtain ⟨a, _, rfl⟩ := mem_image.1 hA
    exact hF.avoidTop_mem a

theorem IsMinimum.card_stair {x y : α} (hx : x ∈ ground F) (hy : y ∈ ground F) (hxy : x ≠ y) :
    (stair F x y).card + 1 = (ground F).card := by
  have hinj : Set.InjOn (avoidTop F) ((((ground F).erase x).erase y : Finset α) : Set α) :=
    hF.avoidTop_injOn.mono fun a ha => mem_of_mem_erase (mem_of_mem_erase (mem_coe.1 ha))
  have hnot : ground F ∉ (((ground F).erase x).erase y).image (avoidTop F) := by
    intro hm
    obtain ⟨a, ha, he⟩ := mem_image.1 hm
    exact avoidTop_ne_ground (mem_of_mem_erase (mem_of_mem_erase ha)) he
  rw [stair, card_insert_of_notMem hnot, card_image_of_injOn hinj,
    card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx]
  have := card_pos.2 ⟨x, hx⟩
  have : 2 ≤ (ground F).card := by
    have := card_le_card (show ({x, y} : Finset α) ⊆ ground F by
      intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact hx
      · rw [mem_singleton.1 hz]; exact hy)
    rwa [card_pair hxy] at this
  omega

/-- The partner of a critical coordinate `x`: an undominated coordinate in a strict majority of
the members avoiding `x`. -/
theorem IsMinimum.exists_partner {x : α} (hx : 2 * freq F x = F.card) :
    ∃ y ∈ ground F, y ≠ x ∧ Undominated F y ∧
      (F.filter (x ∉ ·)).card < 2 * freq (F.filter (x ∉ ·)) y := by
  have hBcard : 2 * (F.filter (x ∉ ·)).card = F.card := by
    have := freq_add_avoid F x; omega
  have h2 := hF.two_le_card
  have hBcl : UnionClosed (F.filter (x ∉ ·)) :=
    hF.counterexample.closed.mono_filter _ fun A C hA hC => by simp [hA, hC]
  obtain ⟨y₀, hy₀⟩ := hF.exists_majority (filter_subset _ _) (by rw [← card_pos]; omega) hBcl
    (by omega)
  have hy₀g : y₀ ∈ ground F :=
    freq_pos_mem_ground (G := F)
      (lt_of_lt_of_le (by omega) (freq_mono (filter_subset (x ∉ ·) F) y₀))
  let D := (ground F).filter (fun a => freq (F.filter (x ∉ ·)) y₀ ≤ freq (F.filter (x ∉ ·)) a)
  have hy₀D : y₀ ∈ D := mem_filter.2 ⟨hy₀g, le_rfl⟩
  obtain ⟨y, hyD, hmax⟩ := exists_max_image D (freq F) ⟨y₀, hy₀D⟩
  have hyD' := mem_filter.1 hyD
  have hup : ∀ w ∈ D, ∀ b ∈ ground F, (∀ A ∈ F, w ∈ A → b ∈ A) → b ∈ D := by
    intro w hw b hb hdom
    refine mem_filter.2 ⟨hb, (mem_filter.1 hw).2.trans (freq_le_of_dom fun A hA hwA => ?_)⟩
    exact hdom A (mem_filter.1 hA).1 hwA
  have huy := undominated_of_max hF.separating (filter_subset _ _) hup hyD hmax
  have hle : freq (F.filter (x ∉ ·)) y₀ ≤ freq (F.filter (x ∉ ·)) y := hyD'.2
  have hBy : (F.filter (x ∉ ·)).card < 2 * freq (F.filter (x ∉ ·)) y := by omega
  refine ⟨y, hyD'.1, fun e => ?_, huy, hBy⟩
  subst e
  have : freq (F.filter (y ∉ ·)) y = 0 := by
    unfold freq; rw [card_eq_zero, filter_eq_empty_iff]
    intro A hA; exact (mem_filter.1 hA).2
  omega

/-- The partner lies in at least `n - 1` members containing `x` (the staircase) on top of its
majority among the members avoiding `x`. -/
theorem IsMinimum.partner_freq {x y : α} (hx : x ∈ ground F) (hy : y ∈ ground F) (hxy : x ≠ y)
    (hux : Undominated F x) (huy : Undominated F y) :
    freq (F.filter (x ∉ ·)) y + (ground F).card ≤ freq F y + 1 := by
  have hdisj : Disjoint ((F.filter (x ∉ ·)).filter (y ∈ ·)) (stair F x y) := by
    rw [disjoint_left]
    intro A hA hS
    exact (mem_filter.1 (mem_filter.1 hA).1).2 (mem_of_mem_stair hx hy hux huy hS).1
  have hsub : (F.filter (x ∉ ·)).filter (y ∈ ·) ∪ stair F x y ⊆ F.filter (y ∈ ·) := by
    intro A hA
    rcases mem_union.1 hA with hA | hA
    · exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hA).1).1, (mem_filter.1 hA).2⟩
    · exact mem_filter.2 ⟨hF.stair_subset hA, (mem_of_mem_stair hx hy hux huy hA).2⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at this
  have := hF.card_stair hx hy hxy
  unfold freq
  omega

/-- Tian, Proposition 2.5: `t ≥ 2n - 1`, that is `|F| ≥ 4n - 2`. -/
theorem IsMinimum.tian_bound : 4 * (ground F).card ≤ F.card + 2 := by
  obtain ⟨x, hx⟩ := hF.exists_critical
  have h2 := hF.two_le_card
  have hxg : x ∈ ground F := freq_pos_mem_ground (by omega)
  obtain ⟨y, hy, hyx, huy, hmaj⟩ := hF.exists_partner hx
  have hux := hF.undominated_of_critical hx hxg
  have hp := hF.partner_freq hxg hy hyx.symm hux huy
  have hB : 2 * (F.filter (x ∉ ·)).card = F.card := by have := freq_add_avoid F x; omega
  have := hF.counterexample.noMajority y
  omega

/-- If `|F| ≤ 4n` (the first two size bands, `t ∈ {2n - 1, 2n}`), a critical coordinate and its
partner form a floor pair (`EXCLUDE-FLOOR.md`, "Proof": `N00 = N11 = n - 1`, `y` is critical and
the staircase exhausts the members containing both). -/
theorem IsMinimum.exists_floorPair (hsmall : F.card ≤ 4 * (ground F).card) :
    ∃ x y, FloorPair F x y := by
  obtain ⟨x, hx⟩ := hF.exists_critical
  have h2 := hF.two_le_card
  have hxg : x ∈ ground F := freq_pos_mem_ground (by omega)
  obtain ⟨y, hy, hyx, huy, hmaj⟩ := hF.exists_partner hx
  have hux := hF.undominated_of_critical hx hxg
  have hS := hF.card_stair hxg hy hyx.symm
  have c1 := card_filter_split F (x ∈ ·) (y ∈ ·)
  have c2 := card_filter_split F (x ∉ ·) (y ∈ ·)
  have c3 := freq_eq_cells F x y
  have hB : (F.filter (x ∉ ·)).card + freq F x = F.card := by
    have := freq_add_avoid F x; omega
  have hBy : freq (F.filter (x ∉ ·)) y = (F.filter (fun A => x ∉ A ∧ y ∈ A)).card := by
    unfold freq; rw [filter_filter]
  have hsub : stair F x y ⊆ F.filter (fun A => x ∈ A ∧ y ∈ A) := fun A hA =>
    mem_filter.2 ⟨hF.stair_subset hA, mem_of_mem_stair hxg hy hux huy hA⟩
  have h11 := card_le_card hsub
  have hyt := hF.counterexample.noMajority y
  unfold freq at *
  have h11eq : (F.filter (fun A => x ∈ A ∧ y ∈ A)).card = (stair F x y).card := by omega
  exact ⟨x, y, ⟨hxg, hy, hyx.symm, hux, huy, hx, by unfold freq; omega,
    (eq_of_subset_of_card_le hsub h11eq.le).symm⟩⟩

/-- Cell counts of a floor pair: the two singly-containing cells have a common size `r`, the
double-avoiding cell has `n - 1` members, and `|F| = 2r + 2(n - 1)`. -/
theorem IsMinimum.floor_cells {x y : α} (hp : FloorPair F x y) :
    (F.filter (fun A => x ∉ A ∧ y ∈ A)).card = (F.filter (fun A => x ∈ A ∧ y ∉ A)).card ∧
      (F.filter (fun A => x ∉ A ∧ y ∉ A)).card + 1 = (ground F).card ∧
      F.card = 2 * (F.filter (fun A => x ∈ A ∧ y ∉ A)).card +
        2 * (F.filter (fun A => x ∉ A ∧ y ∉ A)).card := by
  have hS := hF.card_stair hp.x_mem hp.y_mem hp.ne
  have c1 := card_filter_split F (x ∈ ·) (y ∈ ·)
  have c3 := freq_eq_cells F x y
  have c4 := card_four_cells F x y
  have h11 := congrArg card hp.both
  have hx := hp.x_crit
  have hy := hp.y_crit
  unfold freq at *
  omega

end Minimum

end FranklHeightSix
