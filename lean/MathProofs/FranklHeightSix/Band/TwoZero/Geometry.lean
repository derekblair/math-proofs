import MathProofs.FranklHeightSix.Band.TwoZero

/-!
# Shared geometry for the case `(p, q) = (2, 0)`

Tools shared by the nested and incomparable branches of `TwoZero`:

* `AtomicBlock`: every principal complement `U \ C_a` (`a ∉ E`) has size at most one. An attached
  block (`¬ AtomicBlock F E`) yields a strict chain `E ⊂ C_a ⊂ C_z ⊂ U`, giving the members
  strictly inside `E` height at most two (`TwoZero.heightLE_of_attached`) and at most one member
  of `F00` inside `E` (`TwoZero.card_D00_le_one_of_attached`).
* Realization of both extra members (`TwoZero.realized_both`), height-two bounds on `D00`
  (`TwoZero.heightLE_D00_two`, `TwoZero.sq_le_wout`), and non-containment of `C_x`, `C_y` in `E`.
* Principal complements (`TwoZero.principal_le_two`), traces when `¬ E ⊆ E'`
  (`TwoZero.trace_of_not_subset`), and two- and three-cell incidence bounds on `U \ E`
  (`TwoZero.incidence_three_cells`, `TwoZero.incidence_two_cells_left`,
  `TwoZero.incidence_two_cells_right`).
* Small elementary helpers: `five_le_card_ground` and the projection-quota inequalities
  `quota_sum_le_two_arith`, `quota_sum_le_three_arith`.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {h : ℕ} {F : Finset (Finset α)}

/-- A complement block `U \ E` is *atomic* if every `C_a` (`a ∈ U \ E`) misses only `a`. -/
def AtomicBlock (F : Finset (Finset α)) (E : Finset α) : Prop :=
  ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ 1

/-- A complement block is attached iff some `C_a` (`a ∉ E`) misses a second point of the
universe. -/
theorem not_atomicBlock_iff {E : Finset α} :
    ¬ AtomicBlock F E ↔ ∃ a ∈ ground F \ E, ∃ z ∈ ground F, z ≠ a ∧ z ∉ avoidTop F a := by
  unfold AtomicBlock
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨a, ha, h2⟩ := hnot
    have haU : a ∈ ground F := (mem_sdiff.1 ha).1
    have haS : a ∈ ground F \ avoidTop F a := mem_sdiff.2 ⟨haU, not_mem_avoidTop a⟩
    have hpos : 0 < ((ground F \ avoidTop F a).erase a).card := by
      have := card_erase_add_one haS; omega
    obtain ⟨z, hz⟩ := card_pos.1 hpos
    obtain ⟨hza, hzS⟩ := mem_erase.1 hz
    obtain ⟨hzU, hzC⟩ := mem_sdiff.1 hzS
    exact ⟨a, ha, z, hzU, hza, hzC⟩
  · rintro ⟨a, ha, z, hzU, hza, hzC⟩ hat
    have haU : a ∈ ground F := (mem_sdiff.1 ha).1
    have hsub : ({a, z} : Finset α) ⊆ ground F \ avoidTop F a := by
      intro w hw
      rcases mem_insert.1 hw with hwa | hw
      · rw [hwa]; exact mem_sdiff.2 ⟨haU, not_mem_avoidTop a⟩
      · rw [mem_singleton.1 hw]; exact mem_sdiff.2 ⟨hzU, hzC⟩
    have hcard := card_le_card hsub
    rw [card_pair hza.symm] at hcard
    have := hat a ha
    omega

/-- A family of at least six sets of size at least three has a ground set of at least five
points. -/
theorem five_le_card_ground {G : Finset (Finset α)} (h3 : ∀ D ∈ G, 3 ≤ D.card)
    (h6 : 6 ≤ G.card) : 5 ≤ (ground G).card := by
  by_contra hlt
  have hsub : G ⊆ insert (ground G) ((ground G).image (fun a => (ground G).erase a)) := by
    intro D hD
    have hDG : D ⊆ ground G := subset_ground hD
    have h3D := h3 D hD
    by_cases hEq : D = ground G
    · rw [hEq]; exact mem_insert_self _ _
    · refine mem_insert_of_mem ?_
      have hdiff := card_sdiff_add_card_eq_card hDG
      have hpos : 0 < (ground G \ D).card := by
        by_contra h0
        have he : ground G \ D = ∅ := card_eq_zero.1 (by omega)
        exact hEq (Subset.antisymm hDG (sdiff_eq_empty_iff_subset.1 he))
      have h1 : (ground G \ D).card = 1 := by omega
      obtain ⟨a, ha⟩ := card_eq_one.1 h1
      have haS : a ∈ ground G \ D := by rw [ha]; exact mem_singleton_self a
      obtain ⟨haG, haD⟩ := mem_sdiff.1 haS
      refine mem_image.2 ⟨a, haG, ?_⟩
      ext z
      rw [mem_erase]
      constructor
      · intro ⟨hza, hzG⟩
        by_contra hzD
        have : z ∈ ground G \ D := mem_sdiff.2 ⟨hzG, hzD⟩
        rw [ha, mem_singleton] at this
        exact hza this
      · intro hzD
        exact ⟨fun e => haD (e ▸ hzD), hDG hzD⟩
  have hc := card_le_card hsub
  have hc1 := card_insert_le (ground G) ((ground G).image (fun a => (ground G).erase a))
  have hc2 := card_image_le (s := ground G) (f := fun a => (ground G).erase a)
  omega

/-- Pure arithmetic for total projection quota at most two. -/
theorem quota_sum_le_two_arith {r u v g₁ g₂ : ℕ} (hg : g₁ + g₂ ≤ 2)
    (hu : u ≤ (r - u) * 2 ^ g₁) (hv : v ≤ (r - v) * 2 ^ g₂) : 3 * (u + v) ≤ 4 * r := by
  have h1 : g₁ = 0 ∨ g₁ = 1 ∨ g₁ = 2 := by omega
  have h2 : g₂ = 0 ∨ g₂ = 1 ∨ g₂ = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    norm_num at hu hv <;> omega

/-- Pure arithmetic for total projection quota at most three. -/
theorem quota_sum_le_three_arith {r u v g₁ g₂ : ℕ} (hg : g₁ + g₂ ≤ 3)
    (hu : u ≤ (r - u) * 2 ^ g₁) (hv : v ≤ (r - v) * 2 ^ g₂) :
    15 * (u + v) ≤ 22 * r ∧ 15 * (u * v) ≤ 8 * (r * r) := by
  have step : ∀ {c a b : ℕ}, a ≤ (b - a) * c → (c + 1) * a ≤ c * b := fun {c a b} h => by
    by_cases hab : a ≤ b
    · have hmul := Nat.mul_le_mul_right c (Nat.sub_add_cancel hab).le
      rw [Nat.add_mul] at hmul
      nlinarith
    · have : b - a = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hab)
      rw [this, zero_mul] at h
      have : a = 0 := Nat.eq_zero_of_le_zero h
      subst this; simp
  have hu' := step hu
  have hv' := step hv
  have h1 : g₁ = 0 ∨ g₁ = 1 ∨ g₁ = 2 ∨ g₁ = 3 := by omega
  have h2 : g₂ = 0 ∨ g₂ = 1 ∨ g₂ = 2 ∨ g₂ = 3 := by omega
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    try omega
  all_goals
    norm_num at hu' hv'
    constructor <;> nlinarith

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

theorem mem_both (ht : TwoZero F x y E E' k) : E ∈ F₁₁ := by
  rw [ht.both]; exact mem_insert_self _ _

theorem E_mem (ht : TwoZero F x y E E' k) : E ∈ F := (mem_filter.1 ht.mem_both).1

theorem x_mem_E (ht : TwoZero F x y E E' k) : x ∈ E := (mem_filter.1 ht.mem_both).2.1

theorem y_mem_E (ht : TwoZero F x y E E' k) : y ∈ E := (mem_filter.1 ht.mem_both).2.2

theorem E_subset (ht : TwoZero F x y E E' k) : E ⊆ ground F := subset_ground ht.E_mem

theorem card_E (ht : TwoZero F x y E E' k) : (ground F \ E).card + E.card = (ground F).card :=
  card_sdiff_add_card_eq_card ht.E_subset

theorem two_le_card_E (ht : TwoZero F x y E E' k) : 2 ≤ E.card := by
  have := card_le_card (show ({x, y} : Finset α) ⊆ E by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact ht.x_mem_E
    · rw [mem_singleton.1 hz]; exact ht.y_mem_E)
  rwa [card_pair ht.ne] at this

theorem ssubset_avoidTop (ht : TwoZero F x y E E' k) {a : α} (ha : a ∈ ground F \ E) :
    E ⊂ avoidTop F a := by
  obtain ⟨haU, haE⟩ := mem_sdiff.1 ha
  refine Finset.ssubset_iff_subset_ne.2 ⟨subset_avoidTop ht.E_mem haE, fun heq => ht.not_stair ?_⟩
  rw [heq]
  unfold stair
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_erase.2 ⟨fun e => haE (e ▸ ht.y_mem_E),
    mem_erase.2 ⟨fun e => haE (e ▸ ht.x_mem_E), haU⟩⟩))

/-- Both extra members of a `TwoZero` pair in bands `k = 3, 4` (`n ≥ 13`) are realized as large
cross unions. -/
theorem realized_both (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card) :
    ∃ X₁ ∈ F₁₀, ∃ Y₁ ∈ F₀₁, X₁ ∪ Y₁ = E ∧
      ∃ X₂ ∈ F₁₀, ∃ Y₂ ∈ F₀₁, X₂ ∪ Y₂ = E' ∧
        3 ≤ (ground F \ E).card ∧ 3 ≤ (ground F \ E').card := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, X₂, hX₂, Y₂, hY₂, hne, h1, h2⟩ := ht.two_large hF hk3 hk4 h13
  have hcross : ∀ {X Y : Finset α}, X ∈ F₁₀ → Y ∈ F₀₁ →
      3 ≤ (ground F \ (X ∪ Y)).card → X ∪ Y = E ∨ X ∪ Y = E' := by
    intro X Y hX hY hlarge
    have hm := union_mem_both hF hX hY
    rw [ht.both] at hm
    rcases mem_insert.1 hm with hE | hm
    · exact Or.inl hE
    rcases mem_insert.1 hm with hE' | hstair
    · exact Or.inr hE'
    · have hs := ht.toBandPair.pair_le_two hF (by rw [ht.card_both hF]; omega) hX hstair
      rw [filter_not_mem_and] at hs
      omega
  rcases hcross hX₁ hY₁ h1 with h1E | h1E' <;> rcases hcross hX₂ hY₂ h2 with h2E | h2E'
  · exact (hne (h1E.trans h2E.symm)).elim
  · exact ⟨X₁, hX₁, Y₁, hY₁, h1E, X₂, hX₂, Y₂, hY₂, h2E',
      by rwa [← h1E], by rwa [← h2E']⟩
  · exact ⟨X₂, hX₂, Y₂, hY₂, h2E, X₁, hX₁, Y₁, hY₁, h1E',
      by rwa [← h2E], by rwa [← h1E']⟩
  · exact (hne (h1E'.trans h2E'.symm)).elim

/-- Height bound below `E` from a strictly increasing list above `E`. -/
theorem heightLE_below (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F) (L : List (Finset α))
    {m : ℕ} (hm : m + (L.length + 1) = 6) (hL : ∀ B ∈ L, B ∈ F) (hEL : ∀ B ∈ L, E ⊂ B)
    (hpw : L.Pairwise (· ⊂ ·)) : HeightLE (F.filter (· ⊂ E)) m := by
  refine HeightLE.of_tops (E :: L) ?_ ?_ (filter_subset _ _) ?_ (List.pairwise_cons.2 ⟨hEL, hpw⟩)
  · rw [List.length_cons, hm]; exact hF.counterexample.height
  · intro B hB
    rcases List.mem_cons.1 hB with rfl | hB
    · exact ht.E_mem
    · exact hL B hB
  · intro A hA B hB
    have hAE := (mem_filter.1 hA).2
    rcases List.mem_cons.1 hB with rfl | hB
    · exact hAE
    · exact hAE.trans (hEL B hB)

/-- If `U \ E` is attached, the strict chain `E ⊂ C_a ⊂ C_z ⊂ U` forces the members strictly
inside `E` to have height at most two. -/
theorem heightLE_of_attached (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hatt : ¬ AtomicBlock F E) : HeightLE (F.filter (· ⊂ E)) 2 := by
  obtain ⟨a, ha, z, hzU, hza, hzC⟩ := not_atomicBlock_iff.1 hatt
  obtain ⟨haU, -⟩ := mem_sdiff.1 ha
  have h1 : E ⊂ avoidTop F a := ht.ssubset_avoidTop ha
  have h2 : avoidTop F a ⊂ avoidTop F z := Finset.ssubset_iff_subset_ne.2
    ⟨subset_avoidTop (hF.avoidTop_mem a) hzC,
      fun heq => hza (hF.avoidTop_injOn (mem_coe.2 haU) (mem_coe.2 hzU) heq).symm⟩
  have h3 : avoidTop F z ⊂ ground F :=
    Finset.ssubset_iff_subset_ne.2 ⟨avoidTop_subset_ground z, avoidTop_ne_ground hzU⟩
  exact ht.heightLE_below hF [avoidTop F a, avoidTop F z, ground F] (m := 2) rfl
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

/-- Lifting `D00(E)` by a member `X₀ ∈ F10` inside `E` lowers its height bound by one. -/
theorem heightLE_D00 (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F) {m : ℕ}
    (hm : HeightLE (F.filter (· ⊂ E)) (m + 1)) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀)
    (hX₀E : X₀ ⊆ E) : HeightLE D₀₀ m := by
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  have hsub : D₀₀ ⊆ F.filter (· ⊂ E) := by
    intro A hA
    obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
    obtain ⟨hAF, -, hyA⟩ := mem_filter.1 hA00
    exact mem_filter.2 ⟨hAF, Finset.ssubset_iff_subset_ne.2 ⟨hAE, fun e => hyA (e ▸ ht.y_mem_E)⟩⟩
  refine HeightLE.of_lift hm hsub (· ∪ X₀) fun A hA => ?_
  obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
  obtain ⟨hAF, -, hyA⟩ := mem_filter.1 hA00
  refine ⟨mem_filter.2 ⟨hF.counterexample.closed _ hAF _ hX₀F,
    Finset.ssubset_iff_subset_ne.2 ⟨union_subset hAE hX₀E, fun e => ?_⟩⟩, fun hm' => ?_,
    subset_union_left⟩
  · have hy' : y ∈ A ∪ X₀ := e ▸ ht.y_mem_E
    rcases mem_union.1 hy' with h' | h'
    · exact hyA h'
    · exact hyX₀ h'
  · exact (mem_filter.1 (mem_filter.1 hm').1).2.1 (mem_union_right _ hxX₀)

/-- If `U \ E` is attached and `E` contains a member of `F10`, at most one member of `F00` lies
inside `E`. -/
theorem card_D00_le_one_of_attached (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hatt : ¬ AtomicBlock F E) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) :
    (D₀₀).card ≤ 1 :=
  card_le_one_of_heightLE_one (LargeCross.unionClosed_D00 hF)
    (ht.heightLE_D00 hF (ht.heightLE_of_attached hF hatt) hX₀ hX₀E)

/-- For any large realized extra member `E`, `D00(E)` has height at most two. -/
theorem heightLE_D00_two (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) :
    HeightLE D₀₀ 2 := by
  obtain ⟨a, ha⟩ : (ground F \ E).Nonempty := by rw [← card_pos]; omega
  have haC : avoidTop F a ⊂ ground F := Finset.ssubset_iff_subset_ne.2
    ⟨avoidTop_subset_ground a, avoidTop_ne_ground (mem_sdiff.1 ha).1⟩
  have hbelow := ht.heightLE_below hF [avoidTop F a, ground F] (m := 3) rfl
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
      · exact ht.ssubset_avoidTop ha
      · exact (ht.ssubset_avoidTop ha).trans haC)
    (List.pairwise_cons.2 ⟨by
        intro B hB
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rw [hB]; exact haC, List.pairwise_singleton _ _⟩)
  exact ht.heightLE_D00 hF hbelow hX₀ hX₀E

/-- With height two, `|D00(E)| + |U \ E| + 1 ≤ n`. -/
theorem card_D00_le (ht : TwoZero F x y E E' k) (hF : IsMinimum h F) (hh : HeightLE D₀₀ 2) :
    (D₀₀).card + (ground F \ E).card + 1 ≤ (ground F).card := by
  have hcard := card_le_of_heightLE_two (LargeCross.unionClosed_D00 hF) hh (K := ∅)
    (by intro A _; exact empty_subset A)
  rw [sdiff_empty] at hcard
  have hsub : ground D₀₀ ⊆ (E.erase x).erase y := by
    intro z hz
    obtain ⟨A, hA, hzA⟩ := mem_ground.1 hz
    obtain ⟨hA00, hAE⟩ := mem_filter.1 hA
    obtain ⟨-, hxA, hyA⟩ := mem_filter.1 hA00
    exact mem_erase.2 ⟨fun e => hyA (e ▸ hzA), mem_erase.2 ⟨fun e => hxA (e ▸ hzA), hAE hzA⟩⟩
  have h2 := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.2 ⟨ht.ne.symm, ht.y_mem_E⟩), card_erase_of_mem ht.x_mem_E] at h2
  have := ht.card_E
  have := ht.two_le_card_E
  omega

/-- The height-two weight bound `(d_E - 1)^2 ≤ W_out(B)` for `D00(E)`. -/
theorem sq_le_wout (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) :
    ((D₀₀).card - 1) ^ 2 ≤ ∑ z ∈ E, freq F₀₀ z := by
  have hsq := sq_le_sum_card_of_heightLE_two (LargeCross.unionClosed_D00 hF)
    (ht.heightLE_D00_two hF hlarge hX₀ hX₀E)
  refine hsq.trans ?_
  rw [LargeCross.wout_split]
  exact Nat.le_add_right _ _

/-- For a large realized extra member `E`, neither `C_y` nor `C_x` lies inside `E`. -/
theorem not_cy_subset_of_large (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) :
    ¬ avoidTop F y ⊆ E := by
  have hd := ht.card_D00_le hF (ht.heightLE_D00_two hF hlarge hX₀ hX₀E)
  exact LargeCross.not_cy_subset_of_lt (by rw [ht.c00]; omega)

theorem not_cx_subset_of_large (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) :
    ¬ avoidTop F x ⊆ E := by
  have hd := ht.card_D00_le hF (ht.heightLE_D00_two hF hlarge hX₀ hX₀E)
  exact LargeCross.not_cx_subset_of_lt (by rw [ht.c00]; omega)

/-- Every principal complement `U \ C_a` (`a ∉ E`) has size at most two. -/
theorem principal_le_two (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E : X₀ ⊆ E) :
    ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ 2 := by
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  intro a ha
  obtain ⟨haU, haE⟩ := mem_sdiff.1 ha
  exact hF.principal_card_le ht.x_mem ht.y_mem ht.ne ht.x_undom ht.y_undom
    (by rw [ht.card_both hF]; omega) haU (fun e => haE (e ▸ ht.y_mem_E)) hX₀F hxX₀ hyX₀
    (fun h' => haE (hX₀E h'))

/-- If `¬ E ⊆ E'`, every member `G ∈ F` not inside `E` has `E ∪ G` in the staircase, so `G`
misses at most `κ` points of `U \ E`. -/
theorem trace_of_not_subset (ht : TwoZero F x y E E' k) (hF : IsMinimum h F)
    (hnot : ¬ E ⊆ E') {κ : ℕ} (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ)
    {G : Finset α} (hG : G ∈ F) (hGE : ¬ G ⊆ E) : ((ground F \ E) \ G).card ≤ κ := by
  have hEG : E ∪ G ∈ F₁₁ := mem_filter.2 ⟨hF.counterexample.closed _ ht.E_mem _ hG,
    mem_union_left _ ht.x_mem_E, mem_union_left _ ht.y_mem_E⟩
  rw [ht.both] at hEG
  rcases mem_insert.1 hEG with hE | hEG
  · exact (hGE fun z hz => hE ▸ mem_union_right _ hz).elim
  rcases mem_insert.1 hEG with hE' | hstair
  · exact (hnot fun z hz => hE' ▸ mem_union_left _ hz).elim
  · exact trace_le_of_mem_stair hκ hstair

/-- Pointwise three-cell cap outside `E` in `TwoZero`. -/
theorem point_out_twoZero (ht : TwoZero F x y E E' k) (hF : IsMinimum h F)
    {z : α} (hz : z ∈ ground F \ E) :
    freq F₁₀ z + freq F₀₁ z + freq F₀₀ z ≤
      (ground F).card + 1 + k + if z ∈ E' then 0 else 1 := by
  obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hz
  have h1 := ht.toBandPair.point hF hzU
  rw [ht.both, freq_insert ht.not_mem_insert, freq_insert ht.not_stair', ite_eq_right hzE] at h1
  split_ifs at h1 ⊢ <;> omega

/-- Three-cell incidence bound on `U \ E` when `¬ E ⊆ E'`. -/
theorem incidence_three_cells (ht : TwoZero F x y E E' k) (hF : IsMinimum h F)
    (hnot : ¬ E ⊆ E') {κ : ℕ} (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) :
    ((ground F \ E).card - κ) *
        (((F₁₀).filter (fun G => ¬ G ⊆ E)).card + ((F₀₁).filter (fun G => ¬ G ⊆ E)).card +
          ((F₀₀).filter (fun G => ¬ G ⊆ E)).card) ≤
      (ground F \ E).card * ((ground F).card + 1 + k) + ((ground F \ E) \ E').card := by
  have h1 := incidence_of_trace (T := F₁₀) (E := E) (κ := κ) fun G hG hGE =>
    ht.trace_of_not_subset hF hnot hκ (mem_filter.1 hG).1 hGE
  have h2 := incidence_of_trace (T := F₀₁) (E := E) (κ := κ) fun G hG hGE =>
    ht.trace_of_not_subset hF hnot hκ (mem_filter.1 hG).1 hGE
  have h3 := incidence_of_trace (T := F₀₀) (E := E) (κ := κ) fun G hG hGE =>
    ht.trace_of_not_subset hF hnot hκ (mem_filter.1 hG).1 hGE
  have hs : ∑ z ∈ ground F \ E, (freq F₁₀ z + freq F₀₁ z + freq F₀₀ z) ≤
      ∑ z ∈ ground F \ E, ((ground F).card + 1 + k + if z ∈ E' then 0 else 1) :=
    sum_le_sum fun z hz => ht.point_out_twoZero hF hz
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, ← sdiff_eq_filter] at hs
  rw [mul_add, mul_add]
  omega

/-- Two-cell local incidence bound on `U \ E` using `cap_y` (`f10 + f00 ≤ n + k - 1`). -/
theorem incidence_two_cells_left (ht : TwoZero F x y E E' k) (hF : IsMinimum h F)
    (hnot : ¬ E ⊆ E') {κ : ℕ} (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) :
    ((ground F \ E).card - κ) *
        (((F₁₀).filter (fun G => ¬ G ⊆ E)).card + ((F₀₀).filter (fun G => ¬ G ⊆ E)).card) ≤
      (ground F \ E).card * ((ground F).card + k - 1) := by
  have h1 := incidence_of_trace (T := F₁₀) (E := E) (κ := κ) fun G hG hGE =>
    ht.trace_of_not_subset hF hnot hκ (mem_filter.1 hG).1 hGE
  have h3 := incidence_of_trace (T := F₀₀) (E := E) (κ := κ) fun G hG hGE =>
    ht.trace_of_not_subset hF hnot hκ (mem_filter.1 hG).1 hGE
  have hs : ∑ z ∈ ground F \ E, (freq F₁₀ z + freq F₀₀ z) ≤
      ∑ _z ∈ ground F \ E, ((ground F).card + k - 1) := by
    refine sum_le_sum fun z _ => ?_
    have hcap := ht.cap_y z
    rw [← freq_avoid_right x y z] at hcap
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hs
  rw [mul_add]
  omega

/-- Two-cell local incidence bound on `U \ E` using `cap_x` (`f01 + f00 ≤ n + k - 1`). -/
theorem incidence_two_cells_right (ht : TwoZero F x y E E' k) (hF : IsMinimum h F)
    (hnot : ¬ E ⊆ E') {κ : ℕ} (hκ : ∀ a ∈ ground F \ E, (ground F \ avoidTop F a).card ≤ κ) :
    ((ground F \ E).card - κ) *
        (((F₀₁).filter (fun G => ¬ G ⊆ E)).card + ((F₀₀).filter (fun G => ¬ G ⊆ E)).card) ≤
      (ground F \ E).card * ((ground F).card + k - 1) := by
  have h2 := incidence_of_trace (T := F₀₁) (E := E) (κ := κ) fun G hG hGE =>
    ht.trace_of_not_subset hF hnot hκ (mem_filter.1 hG).1 hGE
  have h3 := incidence_of_trace (T := F₀₀) (E := E) (κ := κ) fun G hG hGE =>
    ht.trace_of_not_subset hF hnot hκ (mem_filter.1 hG).1 hGE
  have hs : ∑ z ∈ ground F \ E, (freq F₀₁ z + freq F₀₀ z) ≤
      ∑ _z ∈ ground F \ E, ((ground F).card + k - 1) := by
    refine sum_le_sum fun z _ => ?_
    have hcap := ht.cap_x z
    rw [← freq_avoid_left x y z] at hcap
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hs
  rw [mul_add]
  omega

end TwoZero

end FranklHeightSix
