import MathProofs.ErdosGyarfas.DiameterFour.SingleHub44.Cases

/-!
# A single hub at order 43: the generic chart labelling

The chart has the rooted tree of `ChartTree`, one horizontal edge `(a, b)`, and one fold below
parents `18` and `20`.  Rim slots are enumerated by parent and then by slot number.  The first
slot of parent `20` reuses the first fresh label of parent `18`; every other slot receives the
next fresh label, starting at `22`.  Thus the fresh labels end at `42`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub43

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of rim slots below a layer-three parent. -/
def slotCount (a b l : ℕ) : ℕ := if l = a ∨ l = b then 1 else 2

/-- The twelve layer-three parents, in chart order. -/
def parents : List ℕ := List.range' 10 12

/-- The slots that receive a fresh label.  The first slot of parent `20` is the reused fold. -/
def freshSlots (a b : ℕ) : List (ℕ × ℕ) :=
  parents.flatMap fun l =>
    (List.range (slotCount a b l)).filterMap fun j =>
      if l = 20 ∧ j = 0 then none else some (l, j)

/-- The fresh slot supplying the label of a rim slot. -/
def rimSource (l j : ℕ) : ℕ × ℕ := if l = 20 ∧ j = 0 then (18, 0) else (l, j)

/-- The chart label of a rim slot. -/
def rimLabel (a b l j : ℕ) : ℕ := 22 + (freshSlots a b).idxOf (rimSource l j)

/-- The edges outside the rooted tree, in the generator's parent-and-slot order. -/
def X (a b : ℕ) : List (ℕ × ℕ) :=
  (a, b) :: parents.flatMap fun l =>
    (List.range (slotCount a b l)).map fun j => (l, rimLabel a b l j)

/-- The order-43 chart with horizontal edge `(a, b)` and the fold below `18` and `20`. -/
def E (a b : ℕ) : List (ℕ × ℕ) := tree ++ X a b

private theorem mem_parents_iff {l : ℕ} : l ∈ parents ↔ 10 ≤ l ∧ l < 22 := by
  rw [parents, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hl, hl'⟩
    exact ⟨l - 10, by omega, by omega⟩

private theorem mem_freshSlots {a b l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22)
    (hj : j < slotCount a b l) (hre : ¬(l = 20 ∧ j = 0)) : (l, j) ∈ freshSlots a b := by
  apply List.mem_flatMap.mpr
  refine ⟨l, mem_parents_iff.mpr ⟨hl, hl'⟩, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨j, List.mem_range.mpr hj, by simp [hre]⟩

private theorem mem_freshSlots_iff {a b l j : ℕ} : (l, j) ∈ freshSlots a b ↔
    (10 ≤ l ∧ l < 22) ∧ j < slotCount a b l ∧ ¬(l = 20 ∧ j = 0) := by
  constructor
  · intro hs
    obtain ⟨l', hl', hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨j', hj', he⟩ := List.mem_filterMap.mp hs
    have hl := mem_parents_iff.mp hl'
    have hj := List.mem_range.mp hj'
    by_cases hre : l' = 20 ∧ j' = 0
    · simp [hre] at he
    · have e : (l', j') = (l, j) := by simpa [hre] using he
      cases e
      exact ⟨hl, hj, hre⟩
  · rintro ⟨hl, hj, hre⟩
    exact mem_freshSlots hl.1 hl.2 hj hre

private theorem rimSource_mem {a b l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22)
    (hj : j < slotCount a b l) : rimSource l j ∈ freshSlots a b := by
  by_cases hre : l = 20 ∧ j = 0
  · rcases hre with ⟨rfl, rfl⟩
    simpa [rimSource] using
      (mem_freshSlots (a := a) (b := b) (l := 18) (j := 0) (by decide) (by decide)
        (by unfold slotCount; split_ifs <;> decide) (by decide))
  · simpa [rimSource, hre] using mem_freshSlots (a := a) (b := b) hl hl' hj hre

private theorem length_freshSlots {a b : ℕ} (ha : 10 ≤ a) (hab : a < b) (hb : b < 22) :
    (freshSlots a b).length = 21 := by
  have ha' : a < 22 := by omega
  interval_cases a <;> interval_cases b <;> decide +kernel

theorem rimLabel_lt {a b l j : ℕ} (ha : 10 ≤ a) (hab : a < b) (hb : b < 22)
    (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a b l) : rimLabel a b l j < 43 := by
  have hs := rimSource_mem (a := a) (b := b) hl hl' hj
  have hi := List.idxOf_lt_length_iff.mpr hs
  rw [length_freshSlots ha hab hb] at hi
  unfold rimLabel
  omega

/-- Label the order-43 chart at a far-root tree with one horizontal edge and the prescribed fold. -/
theorem exists_labels {h x : V} {f : ℕ → V} (hF : SingleHubFar.FarTree G h x f)
    (H : SingleHubFar.Hyp G h) (_hn : Fintype.card V = 43) (h2 : horiz G x 3 = 2)
    (_b4 : surplus G x 4 = 1) {a b : ℕ} {r : V} (hr : G.dist x r = 4)
    (hr18 : G.Adj r (f 18)) (hr20 : G.Adj r (f 20)) (ha : 10 ≤ a) (hab : a < b)
    (hb : b < 22) (heligible : anc a ≠ anc b ∨ anc a = 3) (habadj : G.Adj (f a) (f b)) :
    ∃ g : ℕ → V, (∀ i < 22, g i = f i) ∧ (∀ e ∈ E a b, e.1 < 43 ∧ e.2 < 43) ∧
      (∀ e ∈ E a b, G.Adj (g e.1) (g e.2)) ∧
      (∀ i ∈ cl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ E a b ∨ (j, i) ∈ E a b) ∧ w = g j) ∧
      (∀ l, 10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w → G.dist x w = 4 →
        ∃ j, j < slotCount a b l ∧ w = g (rimLabel a b l j)) ∧
      (∀ i < 43, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) := by
  classical
  have ha' : a < 22 := by omega
  have hb10 : 10 ≤ b := by omega
  have da : G.dist x (f a) = 3 := (hF.tree.dists_three ha ha').1
  have db : G.dist x (f b) = 3 := (hF.tree.dists_three hb10 hb).1
  have hu : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      (c = f a ∧ d = f b) ∨ (c = f b ∧ d = f a) :=
    fun hc hd hcd => SingleHub44.unique_horizontal da db habadj h2 hc hd hcd
  have hor : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      c = f a ∨ c = f b := by
    intro c d hc hd hcd
    rcases hu hc hd hcd with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have hor_rev : ∀ {c d : V}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d →
      c = f b ∨ c = f a := by
    intro c d hc hd hcd
    rcases hor hc hd hcd with e | e
    · exact Or.inr e
    · exact Or.inl e
  have flat_a : ∀ w, G.Adj (f a) w → G.dist x w = 3 → w = f b :=
    IsTree.one_of_hor hor da
  have flat_b : ∀ w, G.Adj (f b) w → G.dist x w = 3 → w = f a :=
    IsTree.one_of_hor hor_rev db
  have hor_nbr : ∀ {l : ℕ}, l = a ∨ l = b → ∃ u, G.Adj (f l) u ∧ G.dist x u = 3 ∧
      (∀ w, G.Adj (f l) w → G.dist x w = 3 → w = u) ∧
      ((l = a ∧ u = f b) ∨ (l = b ∧ u = f a)) := by
    intro l hl
    by_cases hla : l = a
    · subst l
      exact ⟨f b, habadj, db, flat_a, Or.inl ⟨rfl, rfl⟩⟩
    · have hlb : l = b := hl.resolve_left hla
      subst l
      exact ⟨f a, habadj.symm, da, flat_b, Or.inr ⟨rfl, rfl⟩⟩
  have rim_exists (l : ℕ) : ∃ q : ℕ → V,
      (10 ≤ l → l < 22 → ∀ j, j < slotCount a b l →
        G.Adj (f l) (q j) ∧ G.dist x (q j) = 4) ∧
      (10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w →
        w = f (par l) ∨ (l = a ∧ w = f b) ∨ (l = b ∧ w = f a) ∨
          ∃ j, j < slotCount a b l ∧ w = q j) ∧
      ((l = 18 ∨ l = 20) → q 0 = r) := by
    by_cases hl : 10 ≤ l ∧ l < 22
    · rcases hl with ⟨hl, hl'⟩
      have cub : G.degree (f l) = 3 := SingleHub44.cubic_tree H hF hl'
      by_cases hfold : l = 18 ∨ l = 20
      · have hfoldr : G.Adj (f l) r := by
          rcases hfold with rfl | rfl
          · exact hr18.symm
          · exact hr20.symm
        by_cases hhor : l = a ∨ l = b
        · obtain ⟨u, hlu, du, -, huc⟩ := hor_nbr hhor
          have hru : r ≠ u := by
            intro e
            rw [e, du] at hr
            omega
          have cl := hF.tree.rim_three hl hl' cub hfoldr hlu (by omega) (by omega) hru
          let q : ℕ → V := fun _ => r
          have hc : slotCount a b l = 1 := by simp [slotCount, hhor]
          refine ⟨q, ?_, ?_, fun _ => rfl⟩
          · intro _ _ j hj
            rw [hc] at hj
            have : j = 0 := by omega
            subst j
            exact ⟨hfoldr, hr⟩
          · intro _ _ w hw
            rcases cl w hw with hp | hr' | hu'
            · exact Or.inl hp
            · refine Or.inr (Or.inr (Or.inr ⟨0, by omega, ?_⟩))
              simpa [q] using hr'
            · rcases huc with ⟨hla, hu⟩ | ⟨hlb, hu⟩
              · exact Or.inr (Or.inl ⟨hla, hu'.trans hu⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨hlb, hu'.trans hu⟩))
        · have hla : l ≠ a := fun e => hhor (Or.inl e)
          have hlb : l ≠ b := fun e => hhor (Or.inr e)
          have flat0 := hF.tree.flat_of_hor hor ha' hb hl hl' hla hlb
          have flat : ∀ w, G.Adj (f l) w → G.dist x w = 3 → w = r := by
            intro w hw hd
            exact (flat0 w hw hd).elim
          obtain ⟨s, as, ds, cl⟩ := hF.tree.rim_one H.conn hl hl' cub hfoldr (by omega) flat
          let q : ℕ → V := fun j => if j = 0 then r else s
          have hc : slotCount a b l = 2 := by simp [slotCount, hhor]
          refine ⟨q, ?_, ?_, fun _ => rfl⟩
          · intro _ _ j hj
            rw [hc] at hj
            interval_cases j
            · exact ⟨hfoldr, hr⟩
            · exact ⟨as, ds⟩
          · intro _ _ w hw
            rcases cl w hw with hp | hr' | hs
            · exact Or.inl hp
            · refine Or.inr (Or.inr (Or.inr ⟨0, by omega, ?_⟩))
              simpa [q] using hr'
            · refine Or.inr (Or.inr (Or.inr ⟨1, by omega, ?_⟩))
              simpa [q] using hs
      · by_cases hhor : l = a ∨ l = b
        · obtain ⟨u, hlu, du, flatu, huc⟩ := hor_nbr hhor
          obtain ⟨s, as, ds, cl⟩ := hF.tree.rim_one H.conn hl hl' cub hlu (by omega) flatu
          let q : ℕ → V := fun _ => s
          have hc : slotCount a b l = 1 := by simp [slotCount, hhor]
          refine ⟨q, ?_, ?_, fun h => (hfold h).elim⟩
          · intro _ _ j hj
            exact ⟨as, ds⟩
          · intro _ _ w hw
            rcases cl w hw with hp | hu' | hs
            · exact Or.inl hp
            · rcases huc with ⟨hla, hu⟩ | ⟨hlb, hu⟩
              · exact Or.inr (Or.inl ⟨hla, hu'.trans hu⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨hlb, hu'.trans hu⟩))
            · refine Or.inr (Or.inr (Or.inr ⟨0, by omega, ?_⟩))
              simpa [q] using hs
        · have hla : l ≠ a := fun e => hhor (Or.inl e)
          have hlb : l ≠ b := fun e => hhor (Or.inr e)
          have flat0 := hF.tree.flat_of_hor hor ha' hb hl hl' hla hlb
          obtain ⟨s, t, as, ats, ds, dt, cl⟩ := hF.tree.rim_two H.conn hl hl' cub flat0
          let q : ℕ → V := fun j => if j = 0 then s else t
          have hc : slotCount a b l = 2 := by simp [slotCount, hhor]
          refine ⟨q, ?_, ?_, fun h => (hfold h).elim⟩
          · intro _ _ j hj
            rw [hc] at hj
            interval_cases j
            · exact ⟨as, ds⟩
            · exact ⟨ats, dt⟩
          · intro _ _ w hw
            rcases cl w hw with hp | hs | ht
            · exact Or.inl hp
            · refine Or.inr (Or.inr (Or.inr ⟨0, by omega, ?_⟩))
              simpa [q] using hs
            · refine Or.inr (Or.inr (Or.inr ⟨1, by omega, ?_⟩))
              simpa [q] using ht
    · refine ⟨fun _ => r, ?_, ?_, fun _ => rfl⟩
      · intro h10 h22
        exact (hl ⟨h10, h22⟩).elim
      · intro h10 h22
        exact (hl ⟨h10, h22⟩).elim
  choose R hRadj hRcl hRfold using rim_exists
  have hR18 : R 18 0 = r := hRfold 18 (Or.inl rfl)
  have hR20 : R 20 0 = r := hRfold 20 (Or.inr rfl)
  let g : ℕ → V := fun k =>
    if k < 22 then f k else
      let s := (freshSlots a b).getD (k - 22) (18, 0)
      R s.1 s.2
  have hg_tree : ∀ i < 22, g i = f i := by
    intro i hi
    simp [g, hi]
  have hg_source {s : ℕ × ℕ} (hs : s ∈ freshSlots a b) :
      g (22 + (freshSlots a b).idxOf s) = R s.1 s.2 := by
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]
  have hg_rim {l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a b l) :
      g (rimLabel a b l j) = R l j := by
    have hs := rimSource_mem (a := a) (b := b) hl hl' hj
    unfold rimLabel
    rw [hg_source hs]
    by_cases hre : l = 20 ∧ j = 0
    · rcases hre with ⟨rfl, rfl⟩
      change R 18 0 = R 20 0
      rw [hR18, hR20]
    · simp [rimSource, hre]
  have mem_X_rim {l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a b l) :
      (l, rimLabel a b l j) ∈ X a b := by
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨l, mem_parents_iff.mpr ⟨hl, hl'⟩, ?_⟩
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hErange : ∀ e ∈ E a b, e.1 < 43 ∧ e.2 < 43 := by
    intro e he
    change e ∈ tree ++ X a b at he
    rcases List.mem_append.mp he with ht | hx
    · obtain ⟨-, h22, hp⟩ := tree_spec e ht
      have hp22 := par_lt e.2 h22
      rw [← hp]
      exact ⟨by omega, by omega⟩
    · simp only [X, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨by omega, by omega⟩
      · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hl' := mem_parents_iff.mp hl
        have hj' := List.mem_range.mp hj
        exact ⟨by omega, rimLabel_lt ha hab hb hl'.1 hl'.2 hj'⟩
  have hE : ∀ e ∈ E a b, G.Adj (g e.1) (g e.2) := by
    intro e he
    change e ∈ tree ++ X a b at he
    rcases List.mem_append.mp he with ht | hx
    · exact hF.tree.tree_adj hg_tree e ht
    · simp only [X, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hg_tree a ha', hg_tree b hb]
        exact habadj
      · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hl' := mem_parents_iff.mp hl
        have hj' := List.mem_range.mp hj
        rw [hg_tree l hl'.2, hg_rim hl'.1 hl'.2 hj']
        exact (hRadj l hl'.1 hl'.2 j hj').1
  have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ E a b ∨ (j, i) ∈ E a b) ∧ w = g j := by
    have htreeE : ∀ j < 22, 0 < j → (par j, j) ∈ E a b := fun j hj h0 =>
      List.mem_append_left _ (mem_tree j hj h0)
    have closed0 := hF.tree.closed (E := E a b) hg_tree htreeE
    intro i hi w hw
    simp only [cl, List.mem_range] at hi
    by_cases hi10 : i < 10
    · exact closed0 i hi10 w hw
    have il : 10 ≤ i := by omega
    rw [hg_tree i hi] at hw
    rcases hRcl i il hi w hw with hp | ha' | hb' | ⟨j, hj, rfl⟩
    · refine ⟨par i, Or.inr (htreeE i hi (by omega)), ?_⟩
      exact hp.trans (hg_tree _ (par_lt i hi)).symm
    · rcases ha' with ⟨rfl, hw⟩
      refine ⟨b, Or.inl (List.mem_append_right _ (by simp [X])), ?_⟩
      exact hw.trans (hg_tree b hb).symm
    · rcases hb' with ⟨rfl, hw⟩
      refine ⟨a, Or.inr (List.mem_append_right _ (by simp [X])), ?_⟩
      exact hw.trans (hg_tree a ha').symm
    · exact ⟨rimLabel a b i j, Or.inl (List.mem_append_right _ (mem_X_rim il hi hj)),
        (hg_rim il hi hj).symm⟩
  have hdist_get (k : ℕ) :
      G.dist x (let s := (freshSlots a b).getD k (18, 0); R s.1 s.2) = 4 := by
    let s := (freshSlots a b).getD k (18, 0)
    have hs : s ∈ freshSlots a b ∨ s = (18, 0) := by
      by_cases hk : k < (freshSlots a b).length
      · have he := List.getElem?_eq_getElem hk
        have hsd : s = (freshSlots a b)[k] := by
          simp [s, List.getD_eq_getElem?_getD, he]
        exact Or.inl (hsd ▸ List.getElem_mem hk)
      · have he := List.getElem?_eq_none (by omega : (freshSlots a b).length ≤ k)
        exact Or.inr (by simp [s, List.getD_eq_getElem?_getD, he])
    change G.dist x (R s.1 s.2) = 4
    rcases hs with hs | hs
    · rcases s with ⟨l, j⟩
      have spec := mem_freshSlots_iff.mp hs
      exact (hRadj l spec.1.1 spec.1.2 j spec.2.1).2
    · rw [hs]
      exact (hRadj 18 (by decide) (by decide) 0
        (by unfold slotCount; split_ifs <;> decide)).2
  have hfar : ∀ i < 43, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
    intro i hi hni
    simp only [cl, List.mem_range, not_lt] at hni
    have hi22 : ¬i < 22 := by omega
    have hg0 : g 0 = x := by rw [hg_tree 0 (by decide), hF.tree.root]
    rw [hg0]
    simp only [g, hi22, ↓reduceIte]
    rw [hdist_get (i - 22)]
  have hRim : ∀ l, 10 ≤ l → l < 22 → ∀ w, G.Adj (f l) w → G.dist x w = 4 →
      ∃ j, j < slotCount a b l ∧ w = g (rimLabel a b l j) := by
    intro l hl hl' w hw dw
    rcases hRcl l hl hl' w hw with hp | ha' | hb' | ⟨j, hj, rfl⟩
    · have dp := (hF.tree.dists_three hl hl').2.1
      rw [hp, dp] at dw
      omega
    · rcases ha' with ⟨rfl, rfl⟩
      rw [db] at dw
      omega
    · rcases hb' with ⟨rfl, rfl⟩
      rw [da] at dw
      omega
    · exact ⟨j, hj, (hg_rim hl hl' hj).symm⟩
  exact ⟨g, hg_tree, hErange, hE, hCl, hRim, hfar⟩

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub43
