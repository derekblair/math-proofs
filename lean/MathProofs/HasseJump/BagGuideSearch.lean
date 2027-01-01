import MathProofs.HasseJump.BagGuideCalls

/-! # The guide search from a layout

From a layout of the whole graph with blocks of at most `p` vertices, the guide
search builds a tree of calls from the empty boundary in which every nonterminal
call succeeds and every residual component that is not recursed into has at most `p`
vertices inside the current set. The proof is by induction on the size of the current
set. A nonterminal call pads its boundary to `4t+1` marks inside the set, and one of the
two tests succeeds in the graph induced on the set. Its set of deleted names is
chosen inside the set: a cut of the first test is replaced by its part inside the
set, and a solution of the second test by its part inside the set, which changes no
residual component at a name of the set. Every residual component that is not a
private leaf becomes a child on `D ∪ S`. That set is strictly smaller than `U`,
since the component misses a mark, and the restricted layout serves the child. So
the search never certifies failure when a layout exists, and the components meeting
the protected marks are the confined leaves.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour Select

variable {n : ℕ} {G : Fin n → Fin n → Bool} {W S Y X I U' B : Area n} {t p : ℕ}

/-- Every interior vertex of a route of the graph induced on `U` lies in `U`. -/
theorem Route.induced_interior {t v : Fin n} {xs : List (Fin n)} (r : Route (induced G U) t v xs) :
    ∀ z ∈ xs, z ∈ U := by
  induction r with
  | edge => intro z hz; simp at hz
  | @step v x xs e _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with eq | m
    · rw [eq]; exact (induced_iff.mp e).2.1
    · exact ih z m

/-- Restricting the interior of a link to the names of `U` changes nothing in the
graph induced on `U`. -/
theorem Link.induced_interior {x y : Fin n} (h : Link (induced G U) I x y) :
    Link (induced G U) (I ∩ U) x y := by
  obtain ⟨xs, r, ok⟩ := h
  exact ⟨xs, r, fun z hz => mem_inter.mpr ⟨ok z hz, Route.induced_interior r z hz⟩⟩

/-- Two deletion sets that agree on `U` have the same residual components at the
names of `U` off them, in the graph induced on `U`. -/
theorem sideOf_congr (agree : S ∩ U = X ∩ U) {v : Fin n} (hv : v ∈ U) :
    sideOf (induced G U) univ S v = sideOf (induced G U) univ X v := by
  have iff : ∀ z ∈ U, (z ∈ S ↔ z ∈ X) := by
    intro z hz
    constructor
    · intro h
      have mem : z ∈ S ∩ U := mem_inter.mpr ⟨h, hz⟩
      rw [agree] at mem
      exact (mem_inter.mp mem).1
    · intro h
      have mem : z ∈ X ∩ U := mem_inter.mpr ⟨h, hz⟩
      rw [← agree] at mem
      exact (mem_inter.mp mem).1
  ext z
  rw [Detour.mem_sideOf, Detour.mem_sideOf]
  by_cases hzU : z ∈ U
  · have inS : z ∈ univ \ S ↔ z ∈ univ \ X := by
      simp only [mem_sdiff, mem_univ, true_and]
      exact ⟨fun h hX => h ((iff z hzU).2 hX), fun h hS => h ((iff z hzU).1 hS)⟩
    rw [inS]
    constructor
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      rcases h with eq | l
      · exact Or.inl eq
      · refine Or.inr ((Link.induced_interior l).mono ?_)
        intro a ha
        exact mem_sdiff.mpr ⟨mem_univ _, fun hXa =>
          (mem_sdiff.mp (mem_inter.mp ha).1).2 ((iff a (mem_inter.mp ha).2).2 hXa)⟩
    · rintro ⟨hz, h⟩
      refine ⟨hz, ?_⟩
      rcases h with eq | l
      · exact Or.inl eq
      · refine Or.inr ((Link.induced_interior l).mono ?_)
        intro a ha
        exact mem_sdiff.mpr ⟨mem_univ _, fun hSa =>
          (mem_sdiff.mp (mem_inter.mp ha).1).2 ((iff a (mem_inter.mp ha).2).1 hSa)⟩
  · have off : z ∈ univ \ S ∧ (z = v ∨ Link (induced G U) (univ \ S) v z) → False := by
      rintro ⟨_, eq | l⟩
      · exact hzU (eq ▸ hv)
      · obtain ⟨xs, r, _⟩ := l
        exact hzU (Route.induced_ends r).1
    have off' : z ∈ univ \ X ∧ (z = v ∨ Link (induced G U) (univ \ X) v z) → False := by
      rintro ⟨_, eq | l⟩
      · exact hzU (eq ▸ hv)
      · obtain ⟨xs, r, _⟩ := l
        exact hzU (Route.induced_ends r).1
    exact ⟨fun h => (off h).elim, fun h => (off' h).elim⟩

/-- A solution of the second test in the graph induced on `U` can be chosen inside
`U`. -/
theorem Solution.interior (subY : Y ⊆ U) (sol : Solution (induced G U) Y S p) :
    Solution (induced G U) Y (S ∩ U) p := by
  refine ⟨fun y hy h => sol.1 y hy (mem_inter.mp h).1, fun y hy => ?_⟩
  have agree : S ∩ U = (S ∩ U) ∩ U := by rw [inter_assoc, inter_self]
  rw [← sideOf_congr agree (subY hy)]
  exact sol.2 y hy

/-- A boundary inside a set with enough names can be padded to `4t+1` marks. -/
theorem exists_pad (sub : B ⊆ U) (size : B.card ≤ 4*t) (room : 4*t+1 ≤ U.card) :
    ∃ W, B ⊆ W ∧ W ⊆ U ∧ W.card = 4*t+1 := by
  have diff : 4*t+1 - B.card ≤ (U \ B).card := by
    have split := card_sdiff_add_card_inter U B
    rw [inter_eq_right.2 sub] at split
    omega
  obtain ⟨T, hTB, hcard⟩ := Finset.exists_subset_card_eq diff
  refine ⟨B ∪ T, subset_union_left, union_subset sub (hTB.trans Finset.sdiff_subset), ?_⟩
  rw [card_union_of_disjoint]
  · rw [hcard]
    have le := card_le_card sub
    omega
  · exact disjoint_right.mpr fun a haT haB => (mem_sdiff.mp (hTB haT)).2 haB

/-- Inducing on a subset of `U` is inducing once. -/
theorem induced_induced (sub : U' ⊆ U) : induced (induced G U) U' = induced G U' := by
  funext a b
  simp only [induced]
  by_cases ha : a ∈ U'
  · by_cases hb : b ∈ U'
    · simp [ha, hb, sub ha, sub hb]
    · simp [ha, hb]
  · simp [ha]

/-- Inducing on everything changes nothing. -/
theorem induced_univ (G : Fin n → Fin n → Bool) : induced G univ = G := by
  funext a b
  simp [induced]

/-- Two residual components at names off the deletions are equal or disjoint. -/
theorem sideOf_apart (sym : ∀ u v, G u v = G v u) {S : Area n} {v w : Fin n}
    (hv : v ∈ univ \ S) (hw : w ∈ univ \ S) :
    sideOf G univ S v = sideOf G univ S w ∨ Disjoint (sideOf G univ S v) (sideOf G univ S w) := by
  by_cases hit : ∃ x, x ∈ sideOf G univ S v ∧ x ∈ sideOf G univ S w
  · left
    obtain ⟨x, hxv, hxw⟩ := hit
    have hxI : x ∈ univ \ S := (Detour.mem_sideOf.mp hxv).1
    have memv : v ∈ sideOf G univ S x := by
      refine Detour.mem_sideOf.mpr ⟨hv, ?_⟩
      rcases (Detour.mem_sideOf.mp hxv).2 with eq | l
      · exact Or.inl eq.symm
      · exact Or.inr (l.flip sym)
    have memw : w ∈ sideOf G univ S x := by
      refine Detour.mem_sideOf.mpr ⟨hw, ?_⟩
      rcases (Detour.mem_sideOf.mp hxw).2 with eq | l
      · exact Or.inl eq.symm
      · exact Or.inr (l.flip sym)
    rw [sideOf.same sym hxI memv, sideOf.same sym hxI memw]
  · right
    exact disjoint_right.mpr fun a ha hb => hit ⟨a, hb, ha⟩

/-- The residual components at the names of `U` off `S` that miss `Y`. -/
def components (G : Fin n → Fin n → Bool) (U S Y : Area n) : Finset (Area n) :=
  ((U \ S).image (fun v => sideOf G univ S v)).filter (fun D => decide (D ∩ Y = ∅))

/-- The tree of calls exists, by induction on a bound `m` on the size of the current
set, for a graph induced on the current set, and it confines its leaves. -/
theorem Call.exists_aux (t p : ℕ) : ∀ (m : ℕ) (G : Fin n → Fin n → Bool),
    (∀ u v, G u v = G v u) → ∀ (U B : Area n) (L : Finset (Area n)), U.card ≤ m →
    induced G U = G → B ⊆ U → B.card ≤ 4*t → (∀ C ∈ L, C.card ≤ p) → Layout G t L U →
    ∃ c : Call t p G U B, c.Confined := by
  intro m
  induction m with
  | zero =>
    intro G sym U B L hm hex sub size blocks layout
    exact ⟨.single (by omega), by simp [Call.Confined]⟩
  | succ m ih =>
    intro G sym U B L hm hex sub size blocks layout
    by_cases small : U.card ≤ 4*t+1
    · exact ⟨.single small, by simp [Call.Confined]⟩
    · have big : 4*t+1 < U.card := by omega
      have padded := exists_pad sub size big.le
      have pad := Classical.choose_spec padded
      set W := Classical.choose padded with hW
      have inside := pad.2.1
      have marks := pad.2.2
      have tests : First G W t ∨ Second G W t p := by
        have witness := Layout.tests layout blocks inside marks
        rw [hex] at witness
        exact witness
      have data : ∃ S Y, S ⊆ U ∧ S.card ≤ t ∧ (∀ v ∈ U \ S,
          sideOf G univ S v ∩ Y = ∅ → ((sideOf G univ S v ∩ W).card ≤ 3*t)) ∧
        (∀ v ∈ U \ S, sideOf G univ S v ∩ Y ≠ ∅ → (sideOf G univ S v).card ≤ p) := by
        rcases tests with first | second
        · obtain ⟨Z, A, C, X, split, dZA, dZB, dAB, cA, cC, dAX, dCX, xsize, apart⟩ := first
          have hZW : Z ⊆ W := fun z hz => by
            rw [← split]
            exact mem_union_left _ (mem_union_left _ hz)
          have fewer : Z ∪ (X ∩ U) ⊆ Z ∪ X :=
            union_subset_union subset_rfl (inter_subset_left : X ∩ U ⊆ X)
          have cut : ∀ a ∈ A, ∀ b ∈ C, ¬ Link G (univ \ (Z ∪ (X ∩ U))) a b := by
            intro a ha b hb h
            rw [← hex] at h
            have wider : Link (induced G U) (univ \ (Z ∪ X)) a b :=
              (Link.induced_interior h).mono ?_
            rw [hex] at wider
            exact apart a ha b hb wider
            intro x hx
            have hI := mem_inter.mp hx
            refine mem_sdiff.mpr ⟨(mem_sdiff.mp hI.1).1, fun hu => ?_⟩
            rcases mem_union.mp hu with hZ | hX
            · exact (mem_sdiff.mp hI.1).2 (mem_union_left _ hZ)
            · exact (mem_sdiff.mp hI.1).2 (mem_union_right _ (mem_inter.mpr ⟨hX, hI.2⟩))
          have insideZ : Z ∪ (X ∩ U) ⊆ U :=
            union_subset (hZW.trans inside) (inter_subset_right : X ∩ U ⊆ U)
          have sizeZ : (Z ∪ (X ∩ U)).card ≤ t := (card_le_card fewer).trans xsize
          have lowZ : ∀ v ∈ U \ (Z ∪ (X ∩ U)), sideOf G univ (Z ∪ (X ∩ U)) v ∩ ∅ = ∅ →
              ((sideOf G univ (Z ∪ (X ∩ U)) v ∩ W).card ≤ 3*t) := by
            intro v hv _
            exact First.set_budget sym split dAB cA cC cut
              (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
          exact ⟨Z ∪ (X ∩ U), ∅, insideZ, sizeZ, lowZ,
            fun v _ hne => (hne (Finset.inter_empty _)).elim⟩
        · obtain ⟨Y, S₀, subY, cardY, size, sol⟩ := second
          have subYU : Y ⊆ U := subY.trans inside
          have insideS : S₀ ∩ U ⊆ U := inter_subset_right
          have sizeS : (S₀ ∩ U).card ≤ t :=
            (card_le_card (inter_subset_left : S₀ ∩ U ⊆ S₀)).trans size
          rw [← hex] at sol
          have sol' : Solution G Y (S₀ ∩ U) p := by
            have limited := Solution.interior subYU sol
            rw [hex] at limited
            exact limited
          have lowS : ∀ v ∈ U \ (S₀ ∩ U), sideOf G univ (S₀ ∩ U) v ∩ Y = ∅ →
              ((sideOf G univ (S₀ ∩ U) v ∩ W).card ≤ 2*t) := by
            intro v hv disj
            have hv' : v ∈ univ \ (S₀ ∩ U) :=
              mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩
            exact ((Solution.set_budget sym subY cardY marks sol' v hv').resolve_left
              (fun h => h.1 (Finset.disjoint_iff_inter_eq_empty.mpr disj))).2
          have hitS : ∀ v ∈ U \ (S₀ ∩ U), sideOf G univ (S₀ ∩ U) v ∩ Y ≠ ∅ →
              (sideOf G univ (S₀ ∩ U) v).card ≤ p := by
            intro v hv hne
            have hv' : v ∈ univ \ (S₀ ∩ U) :=
              mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩
            have budget := Solution.set_budget sym subY cardY marks sol' v hv'
            exact (budget.resolve_right
              (fun h => hne (Finset.disjoint_iff_inter_eq_empty.mp h.1))).2
          exact ⟨S₀ ∩ U, Y, insideS, sizeS,
            fun v hv d => Nat.le_trans (lowS v hv d) (by omega : 2 * t ≤ 3 * t), hitS⟩
      have spec := Classical.choose_spec data
      set S := Classical.choose data with hS
      have insideS : S ⊆ U := spec.choose_spec.1
      have sizeS : S.card ≤ t := spec.choose_spec.2.1
      have low := spec.choose_spec.2.2.1
      have hit := spec.choose_spec.2.2.2
      set Y := spec.choose with hY
      have member : ∀ D ∈ components G U S Y, ∃ v ∈ U \ S, sideOf G univ S v = D ∧
          decide (D ∩ Y = ∅) = true := by
        intro D hD
        simp only [components, mem_filter, mem_image] at hD
        obtain ⟨v, hv, hDv⟩ := hD.1
        exact ⟨v, hv, hDv, hD.2⟩
      have kid : ∀ D : Area n, D ∈ components G U S Y →
          ∃ c : Call t p (induced G (D ∪ S)) (D ∪ S) ((D ∩ W) ∪ S), c.Confined := by
        intro D hD
        obtain ⟨v, hv, hDv, disj⟩ := member D hD
        rw [← hDv] at disj
        have hDU : D ⊆ U := by
          rw [← hDv, ← hex]
          exact sideOf_induced_subset (mem_sdiff.mp hv).1
        have hU' : D ∪ S ⊆ U := union_subset hDU insideS
        have subB : (D ∩ W) ∪ S ⊆ D ∪ S :=
          union_subset ((inter_subset_left : D ∩ W ⊆ D).trans (Finset.subset_union_left : D ⊆ D ∪ S))
            (Finset.subset_union_right : S ⊆ D ∪ S)
        have bound := low v hv (of_decide_eq_true disj)
        rw [hDv] at bound
        have sizeB : ((D ∩ W) ∪ S).card ≤ 4*t := (card_union_le _ _).trans (by omega)
        have neU : D ∪ S ≠ U := by
          intro eq
          have wm : W ⊆ D ∪ S := inside.trans_eq eq.symm
          have splitW : W = (W ∩ D) ∪ (W ∩ S) := by
            ext x
            rw [mem_union, mem_inter, mem_inter]
            constructor
            · intro hx
              rcases mem_union.mp (wm hx) with h | h
              · exact Or.inl ⟨hx, h⟩
              · exact Or.inr ⟨hx, h⟩
            · rintro (h | h)
              · exact h.1
              · exact h.1
          have interS : (W ∩ S).card ≤ S.card := card_le_card inter_subset_right
          have bound' : (W ∩ D).card ≤ 3*t := by rw [inter_comm]; exact bound
          have union_le := card_union_le (W ∩ D) (W ∩ S)
          rw [splitW] at marks
          omega
        have lt : (D ∪ S).card < U.card :=
          card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hU', neU⟩)
        have hm' : (D ∪ S).card ≤ m := by omega
        obtain ⟨L', blocks', layout'⟩ := Layout.restrict layout blocks
        rw [inter_eq_right.2 hU'] at layout'
        have sym' : ∀ u v, induced G (D ∪ S) u v = induced G (D ∪ S) v u := induced_sym sym
        have hex' : induced (induced G (D ∪ S)) (D ∪ S) = induced G (D ∪ S) :=
          induced_induced subset_rfl
        exact ih (induced G (D ∪ S)) sym' (D ∪ S) ((D ∩ W) ∪ S) L' hm' hex' subB sizeB blocks'
          layout'
      refine ⟨.split big W S pad.1 marks inside tests sizeS insideS (components G U S Y) ?_ ?_ ?_ ?_ ?_, ?_⟩
      · intro D hD E hE ne
        obtain ⟨v, hv, hDv, _⟩ := member D hD
        obtain ⟨w, hw, hEw, _⟩ := member E hE
        rw [← hDv, ← hEw]
        have apart := sideOf_apart sym (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩)
          (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hw).2⟩)
        exact apart.resolve_left (fun h => ne (by rw [← hDv, ← hEw, h]))
      · intro D hD
        obtain ⟨v, hv, hDv, _⟩ := member D hD
        exact ⟨v, hv, hDv.symm⟩
      · intro D hD
        obtain ⟨v, hv, hDv, _⟩ := member D hD
        rw [← hDv, ← hex]
        exact sideOf_induced_subset (mem_sdiff.mp hv).1
      · intro D hD
        obtain ⟨v, hv, hDv, disj⟩ := member D hD
        rw [← hDv] at disj
        have bound := low v hv (of_decide_eq_true disj)
        rw [hDv] at bound
        exact (card_union_le _ _).trans (by omega)
      · exact fun D hD => (kid D hD).choose
      simp only [Call.Confined]
      refine ⟨?_, fun E hE => (kid E.1 E.2).choose_spec⟩
      -- the leaves are confined: a component off the recursed ones meets the protected marks
      intro v hv notin
      have hDv : sideOf G univ S v ∈ (U \ S).image (fun v => sideOf G univ S v) :=
        mem_image.mpr ⟨v, hv, rfl⟩
      have off : decide (sideOf G univ S v ∩ Y = ∅) ≠ true := fun eq =>
        notin (mem_filter.mpr ⟨hDv, eq⟩)
      have meet : sideOf G univ S v ∩ Y ≠ ∅ := fun empty => off (by simp [empty])
      have inside : sideOf G univ S v ⊆ U := by
        have sub : sideOf (induced G U) univ S v ⊆ U := sideOf_induced_subset (mem_sdiff.mp hv).1
        rwa [hex] at sub
      exact ⟨hit v hv meet, inside⟩

/-- From a layout of the graph with blocks of at most `p` vertices, the guide search
builds a tree of calls from the empty boundary whose leaves are confined. -/
theorem Call.exists_confined (sym : ∀ u v, G u v = G v u) {L : Finset (Area n)}
    (layout : Layout G t L univ) (blocks : ∀ C ∈ L, C.card ≤ p) :
    ∃ c : Call t p G univ ∅, c.Confined :=
  Call.exists_aux t p univ.card G sym univ ∅ L le_rfl (induced_univ G) (empty_subset _)
    (by simp) blocks layout

/-- From a layout of the graph with blocks of at most `p` vertices, the guide search
builds a tree of calls from the empty boundary. -/
theorem Call.exists (sym : ∀ u v, G u v = G v u) {L : Finset (Area n)}
    (layout : Layout G t L univ) (blocks : ∀ C ∈ L, C.card ≤ p) :
    Nonempty (Call t p G univ ∅) :=
  ⟨(Call.exists_confined sym layout blocks).choose⟩

end HasseJump.Frontier.Detour.Guide
