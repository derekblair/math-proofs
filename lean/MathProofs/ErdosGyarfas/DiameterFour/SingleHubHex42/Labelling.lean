import MathProofs.ErdosGyarfas.DiameterFour.MergedTree

/-!
# A single hub at order 42: the chart of the merged tree

At a far root `x` of a single-hub graph of order `42` with no `C₄` and no `C₈`, the deficit count
leaves four units (`SingleHubHex42`). If some vertex of layer three has two parents, they use
all four: no edge lies inside layers one, two or three, layers one and two have unique parents,
and every vertex of layer four has exactly one parent in layer three. The vertices within
distance three of `x` are then labelled by the merged tree (`MergedTree`), and the rim by the
slots below its labels of layer three: one below the merged vertex `10` and two below each of
the ten ordinary labels, giving the rim labels `21, …, 41`.

The chart `E` is the merged tree `mtree` followed by the rim edges `X`, `(l, rimLabel l j)` for
each slot `j` below the label `l`. `exists_labels` labels the graph by it.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex42

open SimpleGraph Finset MergedTree

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of rim slots below a label of layer three: one below the merged vertex `10`,
two below each ordinary label. -/
def slotCount (l : ℕ) : ℕ := if l = 10 then 1 else 2

/-- The rim slots, by parent and then by slot number. -/
def slots : List (ℕ × ℕ) :=
  MergedTree.parents.flatMap fun l => (List.range (slotCount l)).map fun j => (l, j)

/-- The chart label of a rim slot. Rim labels start at `21`. -/
def rimLabel (l j : ℕ) : ℕ := 21 + slots.idxOf (l, j)

/-- The rim edges of the chart, in slot order. -/
def X : List (ℕ × ℕ) :=
  MergedTree.parents.flatMap fun l => (List.range (slotCount l)).map fun j => (l, rimLabel l j)

/-- The chart of order 42: the merged tree and its rim slots. -/
def E : List (ℕ × ℕ) := MergedTree.mtree ++ X

theorem length_slots : slots.length = 21 := by decide +kernel

theorem mem_slots_iff {s : ℕ × ℕ} :
    s ∈ slots ↔ 10 ≤ s.1 ∧ s.1 < 21 ∧ s.2 < slotCount s.1 := by
  constructor
  · intro hs
    obtain ⟨l, hl, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    obtain ⟨h1, h2⟩ := mem_parents_iff.mp hl
    exact ⟨h1, h2, List.mem_range.mp hj⟩
  · rintro ⟨h1, h2, hj⟩
    rcases s with ⟨l, j⟩
    apply List.mem_flatMap.mpr
    exact ⟨l, mem_parents_iff.mpr ⟨h1, h2⟩, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

theorem mem_X {l j : ℕ} (hl : 10 ≤ l) (hl' : l < 21) (hj : j < slotCount l) :
    (l, rimLabel l j) ∈ X := by
  apply List.mem_flatMap.mpr
  exact ⟨l, mem_parents_iff.mpr ⟨hl, hl'⟩, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

theorem rimLabel_ge (l j : ℕ) : 21 ≤ rimLabel l j := by unfold rimLabel; omega

theorem rimLabel_lt {l j : ℕ} (hl : 10 ≤ l) (hl' : l < 21) (hj : j < slotCount l) :
    rimLabel l j < 42 := by
  have hs : (l, j) ∈ slots := mem_slots_iff.mpr ⟨hl, hl', hj⟩
  have hi := List.idxOf_lt_length_iff.mpr hs
  rw [length_slots] at hi
  unfold rimLabel
  omega

/-- **Labelling.** Under `SingleHubCore.Core` with the hub at distance four from `x`, with the
merged tree labelled at `x` and no edge inside layer three, the graph is labelled by the chart
of order 42: the labels below `21` are those of the tree, chart edges are edges, every
neighbour of a closed label is the vertex of a chart neighbour, every other label is at
distance four from the root, and every vertex of layer four carries a rim label. -/
theorem exists_labels {h x : V} (C : SingleHubCore.Core G h) (hx : G.dist h x = 4)
    {f : ℕ → V} (hM : IsMTree G x f) (h3 : horiz G x 3 = 0) :
    ∃ g : ℕ → V, (∀ i < 21, g i = f i) ∧ (∀ e ∈ E, e.1 < 42 ∧ e.2 < 42) ∧
      (∀ e ∈ E, G.Adj (g e.1) (g e.2)) ∧
      (∀ i ∈ List.range 21, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j) ∧
      (∀ i, 21 ≤ i → i < 42 → 4 ≤ G.dist (g 0) (g i)) ∧
      (∀ w, G.dist x w = 4 → ∃ i, 21 ≤ i ∧ i < 42 ∧ g i = w) := by
  classical
  have hc := C.conn
  have cub : ∀ l < 21, G.degree (f l) = 3 := fun l hl => hM.cubic C hx hl
  -- the rim children of each label of layer three
  have rim_exists (l : ℕ) : ∃ q : ℕ → V, (10 ≤ l → l < 21 → ∀ j, j < slotCount l →
      G.Adj (f l) (q j) ∧ G.dist x (q j) = 4) ∧
      (10 ≤ l → l < 21 → ∀ w, G.Adj (f l) w → G.dist x w = 4 → ∃ j, j < slotCount l ∧ w = q j) := by
    by_cases hl : 10 ≤ l ∧ l < 21
    · obtain ⟨hl, hl'⟩ := hl
      by_cases h10 : l = 10
      · subst h10
        obtain ⟨r, ar, dr, cl⟩ := hM.rim_ten hc (cub 10 (by decide)) h3
        have hs : slotCount 10 = 1 := by simp [slotCount]
        refine ⟨fun _ => r, fun _ _ j hj => ?_, fun _ _ w hw hw4 => ?_⟩
        · rw [hs] at hj
          have : j = 0 := by omega
          subst this
          exact ⟨ar, dr⟩
        · rcases cl w hw with e | e | e
          · rw [e] at hw4
            have := (hM.dist 4 (by decide)).trans (lay_two 4 (by decide) (by decide) (by decide))
            omega
          · rw [e] at hw4
            have := (hM.dist 6 (by decide)).trans (lay_two 6 (by decide) (by decide) (by decide))
            omega
          · exact ⟨0, by simp [slotCount], e⟩
      · obtain ⟨r, r', ar, ar', dr, dr', cl⟩ := hM.rim_two hc (by omega) hl' (cub l hl') h3
        have hs : slotCount l = 2 := by simp [slotCount, h10]
        refine ⟨fun j => if j = 0 then r else r', fun _ _ j hj => ?_, fun _ _ w hw hw4 => ?_⟩
        · rw [hs] at hj
          interval_cases j
          · exact ⟨ar, dr⟩
          · exact ⟨ar', dr'⟩
        · rcases cl w hw with e | e | e
          · rw [e] at hw4
            have := hM.dist_par (by omega) hl'
            omega
          · exact ⟨0, by simp [slotCount, h10], e⟩
          · exact ⟨1, by simp [slotCount, h10], e⟩
    · exact ⟨fun _ => x, fun h1 h2 => (hl ⟨h1, h2⟩).elim, fun h1 h2 => (hl ⟨h1, h2⟩).elim⟩
  choose R hRadj hRcl using rim_exists
  let g : ℕ → V := fun k =>
    if k < 21 then f k else
      let s := slots.getD (k - 21) (10, 0)
      R s.1 s.2
  have hg_tree : ∀ i < 21, g i = f i := by
    intro i hi
    simp [g, hi]
  have hg_slot {s : ℕ × ℕ} (hs : s ∈ slots) : g (21 + slots.idxOf s) = R s.1 s.2 := by
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]
  have hg_rim {l j : ℕ} (hl : 10 ≤ l) (hl' : l < 21) (hj : j < slotCount l) :
      g (rimLabel l j) = R l j := by
    have hs : (l, j) ∈ slots := mem_slots_iff.mpr ⟨hl, hl', hj⟩
    unfold rimLabel
    rw [hg_slot hs]
  have hErange : ∀ e ∈ E, e.1 < 42 ∧ e.2 < 42 := by
    intro e he
    rcases List.mem_append.mp he with ht | hx
    · obtain ⟨h12, h21, -⟩ := mtree_spec e ht
      exact ⟨by omega, by omega⟩
    · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨h1, h2⟩ := mem_parents_iff.mp hl
      exact ⟨by omega, rimLabel_lt h1 h2 (List.mem_range.mp hj)⟩
  have hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2) := by
    intro e he
    rcases List.mem_append.mp he with ht | hx
    · obtain ⟨-, h21, hp⟩ := mtree_spec e ht
      have h0 : 0 < e.2 := mtree_pos e ht
      have hmp : mpar e.2 < 21 := by
        have := mpar_lt e.2 h21 h0
        omega
      rcases hp with rfl | hp
      · rw [hg_tree 6 (by decide), hg_tree 10 (by decide)]
        exact hM.adj₂
      · rw [hp, hg_tree e.2 h21, hg_tree _ hmp]
        exact hM.adj e.2 h0 h21
    · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨h1, h2⟩ := mem_parents_iff.mp hl
      rw [hg_tree l h2, hg_rim h1 h2 (List.mem_range.mp hj)]
      exact (hRadj l h1 h2 j (List.mem_range.mp hj)).1
  have hCl : ∀ i ∈ List.range 21, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j := by
    intro i hi w hw
    simp only [List.mem_range] at hi
    by_cases hi10 : i < 10
    · rw [hg_tree i (by omega)] at hw
      obtain ⟨j, hj, hp, hw'⟩ := hM.nbr i (by omega) w hw
      refine ⟨j, hp.imp (fun h => List.mem_append_left _ h) (fun h => List.mem_append_left _ h), ?_⟩
      rw [hg_tree j hj]
      exact hw'
    · have hi21 : i < 21 := by omega
      rw [hg_tree i hi21] at hw
      have hi3 : G.dist x (f i) = 3 := hM.dist_three (by omega) hi21
      by_cases hd2 : G.dist x w = 2
      · by_cases hi10' : i = 10
        · subst hi10'
          rcases hM.two w hw hd2 with e | e
          · refine ⟨4, Or.inr (List.mem_append_left _ (mem_mtree 10 (by decide) (by decide))), ?_⟩
            rw [hg_tree 4 (by decide)]
            exact e
          · refine ⟨6, Or.inr (List.mem_append_left _ mem_mtree_six_ten), ?_⟩
            rw [hg_tree 6 (by decide)]
            exact e
        · have hmp : mpar i < 21 := by
            have := mpar_lt i hi21 (by omega)
            omega
          refine ⟨mpar i, Or.inr (List.mem_append_left _ (mem_mtree i hi21 (by omega))), ?_⟩
          rw [hg_tree _ hmp]
          exact hM.up i (by omega) hi21 w hw hd2
      · have hd3 : G.dist x w ≠ 3 := fun hd3 => not_adj_of_horiz_eq_zero h3 hi3 hd3 hw
        have hd4 : G.dist x w = 4 := by
          have e0 := dist_adj_le hc x hw.symm
          have e1 := dist_adj_le hc x hw
          omega
        obtain ⟨j, hj, hw'⟩ := hRcl i (by omega) hi21 w hw hd4
        refine ⟨rimLabel i j, Or.inl (List.mem_append_right _ (mem_X (by omega) hi21 hj)), ?_⟩
        rw [hg_rim (by omega) hi21 hj]
        exact hw'
  have hdist_get (k : ℕ) : G.dist x (let s := slots.getD k (10, 0); R s.1 s.2) = 4 := by
    let s := slots.getD k (10, 0)
    have hs : s ∈ slots ∨ s = (10, 0) := by
      by_cases hk : k < slots.length
      · have he := List.getElem?_eq_getElem hk
        have hsd : s = slots[k] := by simp [s, List.getD_eq_getElem?_getD, he]
        exact Or.inl (hsd ▸ List.getElem_mem hk)
      · have he := List.getElem?_eq_none (by rw [length_slots] at hk ⊢; omega : slots.length ≤ k)
        exact Or.inr (by simp [s, List.getD_eq_getElem?_getD, he])
    change G.dist x (R s.1 s.2) = 4
    rcases hs with hs | hs
    · obtain ⟨h1, h2, hj⟩ := mem_slots_iff.mp hs
      exact (hRadj s.1 h1 h2 s.2 hj).2
    · rw [hs]
      exact (hRadj 10 (by decide) (by decide) 0 (by simp [slotCount])).2
  have hfar : ∀ i, 21 ≤ i → i < 42 → 4 ≤ G.dist (g 0) (g i) := by
    intro i h1 h2
    have hg0 : g 0 = x := by rw [hg_tree 0 (by decide), hM.root]
    rw [hg0]
    simp only [g, show ¬ i < 21 by omega, ↓reduceIte]
    rw [hdist_get (i - 21)]
  have hsurj : ∀ w, G.dist x w = 4 → ∃ i, 21 ≤ i ∧ i < 42 ∧ g i = w := by
    intro w hw
    obtain ⟨p, hpw, hp⟩ := exists_parent hc x (by omega : 0 < G.dist x w)
    obtain ⟨l, hl, hl', rfl⟩ := hM.cover₃ hc (by omega : G.dist x p = 3)
    obtain ⟨j, hj, hw'⟩ := hRcl l hl hl' w hpw hw
    exact ⟨rimLabel l j, rimLabel_ge l j, rimLabel_lt hl hl' hj, by rw [hg_rim hl hl' hj]; exact hw'.symm⟩
  exact ⟨g, hg_tree, hErange, hE, hCl, hfar, hsurj⟩

end MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex42
