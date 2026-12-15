import MathProofs.ErdosGyarfas.DiameterFour.ChartTree
import MathProofs.ErdosGyarfas.DiameterFour.Completion

/-!
# Order-41 charts with two edges inside layer three and one fold (`SingleHub41H`)

A chart fixes the full rooted tree of `ChartTree` (`0, …, 21`), two distinct horizontal edges
`(a₁, b₁)` and `(a₂, b₂)` inside layer three (`a₁ < b₁`, `a₂ < b₂`), and one rim fold below
parents `18` and `20`. Neither `18` nor `20` may meet both horizontal edges (`Feasible`), so each
retains at least one rim slot. Slot `(20, 0)` reuses the label of slot `(18, 0)`, leaving `19`
fresh rim labels `22, …, 40`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H

/-- The closed labels of the full-tree chart: `0, …, 21`. -/
def cl : List ℕ := List.range 22

/-- The number of rim slots below a label of layer three. -/
def slotCount (a₁ b₁ a₂ b₂ l : ℕ) : ℕ :=
  2 - (if l = a₁ ∨ l = b₁ then 1 else 0) - (if l = a₂ ∨ l = b₂ then 1 else 0)

/-- Feasibility for a fold below `18` and `20`: each of `18` and `20` retains at least one rim
slot. -/
def Feasible (a₁ b₁ a₂ b₂ : ℕ) : Prop :=
  1 ≤ slotCount a₁ b₁ a₂ b₂ 18 ∧ 1 ≤ slotCount a₁ b₁ a₂ b₂ 20

instance (a₁ b₁ a₂ b₂ : ℕ) : Decidable (Feasible a₁ b₁ a₂ b₂) := by
  unfold Feasible; infer_instance

/-- The twelve labels of layer three, in chart order. -/
def parents : List ℕ := List.range' 10 12

/-- The rim slots that receive a fresh label: slot `(20, 0)` reuses `(18, 0)`. -/
def freshSlots (a₁ b₁ a₂ b₂ : ℕ) : List (ℕ × ℕ) :=
  parents.flatMap fun l =>
    (List.range (slotCount a₁ b₁ a₂ b₂ l)).filterMap fun j =>
      if l = 20 ∧ j = 0 then none else some (l, j)

/-- The fresh slot supplying the label of `(l, j)`. -/
def rimSource (l j : ℕ) : ℕ × ℕ :=
  if l = 20 ∧ j = 0 then (18, 0) else (l, j)

/-- The chart label of a rim slot. -/
def rimLabel (a₁ b₁ a₂ b₂ l j : ℕ) : ℕ :=
  22 + (freshSlots a₁ b₁ a₂ b₂).idxOf (rimSource l j)

/-- The edges outside the rooted tree, in the generator's order. -/
def X (a₁ b₁ a₂ b₂ : ℕ) : List (ℕ × ℕ) :=
  (a₁, b₁) :: (a₂, b₂) :: parents.flatMap fun l =>
    (List.range (slotCount a₁ b₁ a₂ b₂ l)).map fun j => (l, rimLabel a₁ b₁ a₂ b₂ l j)

/-- The order-41 chart with two horizontal edges and fold `(18, 20)`. -/
def E (a₁ b₁ a₂ b₂ : ℕ) : List (ℕ × ℕ) := tree ++ X a₁ b₁ a₂ b₂

/-- The rim labels below the labels of branch `C`. -/
def hubs (a₁ b₁ a₂ b₂ : ℕ) : List ℕ :=
  (freshSlots a₁ b₁ a₂ b₂).filterMap fun s =>
    if 18 ≤ s.1 then some (22 + (freshSlots a₁ b₁ a₂ b₂).idxOf s) else none

theorem mem_parents_iff {l : ℕ} : l ∈ parents ↔ 10 ≤ l ∧ l < 22 := by
  rw [parents, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨hl, hl'⟩; exact ⟨l - 10, by omega, by omega⟩

theorem mem_freshSlots_iff {a₁ b₁ a₂ b₂ l j : ℕ} :
    (l, j) ∈ freshSlots a₁ b₁ a₂ b₂ ↔
      10 ≤ l ∧ l < 22 ∧ j < slotCount a₁ b₁ a₂ b₂ l ∧ ¬(l = 20 ∧ j = 0) := by
  constructor
  · intro hs
    obtain ⟨l', hl', hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨j', hj', he⟩ := List.mem_filterMap.mp hs
    obtain ⟨h1, h2⟩ := mem_parents_iff.mp hl'
    have hj := List.mem_range.mp hj'
    by_cases hre : l' = 20 ∧ j' = 0
    · simp [hre] at he
    · have e : (l', j') = (l, j) := by simpa [hre] using he
      cases e
      exact ⟨h1, h2, hj, hre⟩
  · rintro ⟨h1, h2, hj, hre⟩
    apply List.mem_flatMap.mpr
    refine ⟨l, mem_parents_iff.mpr ⟨h1, h2⟩, ?_⟩
    apply List.mem_filterMap.mpr
    exact ⟨j, List.mem_range.mpr hj, by simp [hre]⟩

theorem rimSource_mem {a₁ b₁ a₂ b₂ l j : ℕ} (hfeas : Feasible a₁ b₁ a₂ b₂)
    (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a₁ b₁ a₂ b₂ l) :
    rimSource l j ∈ freshSlots a₁ b₁ a₂ b₂ := by
  by_cases hre : l = 20 ∧ j = 0
  · simp only [rimSource, hre.1, hre.2, and_self, ↓reduceIte]
    rw [mem_freshSlots_iff]
    exact ⟨by decide, by decide, by have := hfeas.1; omega, by decide⟩
  · simp only [rimSource, hre, ↓reduceIte]
    rw [mem_freshSlots_iff]
    exact ⟨hl, hl', hj, hre⟩

private theorem sum_ind_parents {k : ℕ} (hk1 : 10 ≤ k) (hk2 : k < 22) :
    (parents.map fun l => if l = k then 1 else 0).sum = 1 := by
  have h1 : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem sum_map_add {α : Type} (L : List α) (f g : α → ℕ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]; omega

private theorem length_filterMap_drop0 (l k : ℕ) :
    ((List.range k).filterMap fun j => if l = 20 ∧ j = 0 then none else some (l, j)).length =
      k - if l = 20 ∧ 0 < k then 1 else 0 := by
  by_cases hl : l = 20
  · subst hl
    cases k with
    | zero => simp
    | succ m =>
      rw [List.range_succ_eq_map, List.filterMap_cons]
      simp only [true_and, ↓reduceIte, Nat.zero_lt_succ, Nat.add_sub_cancel]
      have hmap : ((List.range m).map Nat.succ).filterMap
          (fun j => if j = 0 then none else some (20, j)) =
          (List.range m).map (fun j => (20, j + 1)) := by
        induction List.range m with
        | nil => rfl
        | cons x xs _ => simp
      rw [hmap, List.length_map, List.length_range]
  · simp only [hl, false_and, ↓reduceIte, Nat.sub_zero]
    have hmap : (List.range k).filterMap (fun j => some (l, j)) =
        (List.range k).map (fun j => (l, j)) := by
      induction List.range k with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hmap, List.length_map, List.length_range]

theorem length_freshSlots {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 10 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ < 22)
    (ha₂ : 10 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 22)
    (hfeas : Feasible a₁ b₁ a₂ b₂) :
    (freshSlots a₁ b₁ a₂ b₂).length = 19 := by
  have hlen : (freshSlots a₁ b₁ a₂ b₂).length =
      (parents.map fun l =>
        slotCount a₁ b₁ a₂ b₂ l - if l = 20 ∧ 0 < slotCount a₁ b₁ a₂ b₂ l then 1 else 0).sum := by
    simp only [freshSlots, List.length_flatMap, length_filterMap_drop0]
  rw [hlen]
  have h20 : 0 < slotCount a₁ b₁ a₂ b₂ 20 := by have := hfeas.2; omega
  have hpt : ∀ l, (slotCount a₁ b₁ a₂ b₂ l -
        if l = 20 ∧ 0 < slotCount a₁ b₁ a₂ b₂ l then 1 else 0) +
      ((if l = a₁ then 1 else 0) + (if l = b₁ then 1 else 0) +
        (if l = a₂ then 1 else 0) + (if l = b₂ then 1 else 0) +
        (if l = 20 then 1 else 0)) = 2 := by
    intro l
    by_cases hl : l = 20
    · subst hl
      have : (if 20 = 20 ∧ 0 < slotCount a₁ b₁ a₂ b₂ 20 then 1 else 0) = 1 := by simp [h20]
      rw [this]
      unfold slotCount at h20 ⊢
      split_ifs at h20 ⊢ <;> omega
    · simp only [hl, false_and, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      unfold slotCount
      split_ifs <;> omega
  have hsum : (parents.map fun l =>
      (slotCount a₁ b₁ a₂ b₂ l - if l = 20 ∧ 0 < slotCount a₁ b₁ a₂ b₂ l then 1 else 0) +
      ((if l = a₁ then 1 else 0) + (if l = b₁ then 1 else 0) +
        (if l = a₂ then 1 else 0) + (if l = b₂ then 1 else 0) +
        (if l = 20 then 1 else 0))).sum = 24 := by
    rw [List.map_congr_left (fun l _ => hpt l)]
    decide
  rw [sum_map_add, sum_map_add, sum_map_add, sum_map_add, sum_map_add] at hsum
  rw [sum_ind_parents ha₁ (by omega), sum_ind_parents (by omega) hb₁,
    sum_ind_parents ha₂ (by omega), sum_ind_parents (by omega) hb₂,
    sum_ind_parents (k := 20) (by decide) (by decide)] at hsum
  omega

theorem rimLabel_lt {a₁ b₁ a₂ b₂ l j : ℕ}
    (ha₁ : 10 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ < 22)
    (ha₂ : 10 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 22)
    (hfeas : Feasible a₁ b₁ a₂ b₂)
    (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a₁ b₁ a₂ b₂ l) :
    rimLabel a₁ b₁ a₂ b₂ l j < 41 := by
  have hs := rimSource_mem hfeas hl hl' hj
  have hi := List.idxOf_lt_length_iff.mpr hs
  rw [length_freshSlots ha₁ h₁ hb₁ ha₂ h₂ hb₂ hfeas] at hi
  unfold rimLabel; omega

theorem mem_X {a₁ b₁ a₂ b₂ l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22)
    (hj : j < slotCount a₁ b₁ a₂ b₂ l) : (l, rimLabel a₁ b₁ a₂ b₂ l j) ∈ X a₁ b₁ a₂ b₂ := by
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  exact ⟨l, mem_parents_iff.mpr ⟨hl, hl'⟩, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

theorem mem_hubs {a₁ b₁ a₂ b₂ l j : ℕ} (hfeas : Feasible a₁ b₁ a₂ b₂)
    (hl : 18 ≤ l) (hl' : l < 22) (hj : j < slotCount a₁ b₁ a₂ b₂ l) :
    rimLabel a₁ b₁ a₂ b₂ l j ∈ hubs a₁ b₁ a₂ b₂ := by
  have hs := rimSource_mem hfeas (by omega) hl' hj
  have h18 : 18 ≤ (rimSource l j).1 := by unfold rimSource; split_ifs <;> omega
  unfold rimLabel hubs
  apply List.mem_filterMap.mpr
  refine ⟨rimSource l j, hs, ?_⟩
  simp only [h18, ↓reduceIte]

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub41H
