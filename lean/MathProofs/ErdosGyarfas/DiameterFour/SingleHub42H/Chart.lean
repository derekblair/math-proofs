import MathProofs.ErdosGyarfas.DiameterFour.ChartTree
import MathProofs.ErdosGyarfas.DiameterFour.Completion

/-!
# Order-42 charts with two edges inside layer three and no folds

A two-horizontal-edge chart fixes the labelled tree of `ChartTree` below a far root, two distinct
horizontal edges `(a₁, b₁)` and `(a₂, b₂)` inside layer three (`a₁ < b₁`, `a₂ < b₂`), and
distinct rim slots below the labels `10, …, 21`. A layer-three label meeting `k ∈ {0, 1, 2}` of
the two horizontal edges has `2 - k` rim slots, giving `24 - 4 = 20` fresh rim labels `22, …, 41`.

* `slotCount`, `freshSlots`, `rimLabel`, `X`, `E`, `hubs`: the chart data and its C-rim labels.
* `length_freshSlots`: there are always `20` fresh rim slots, so every rim label is `< 42`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H

/-- The number of rim slots below a label of layer three: two minus the number of horizontal
edges incident to it. -/
def slotCount (a₁ b₁ a₂ b₂ l : ℕ) : ℕ :=
  2 - (if l = a₁ ∨ l = b₁ then 1 else 0) - (if l = a₂ ∨ l = b₂ then 1 else 0)

/-- The twelve labels of layer three, in chart order. -/
def parents : List ℕ := List.range' 10 12

/-- The rim slots that receive a label of their own, in parent-and-slot order. -/
def freshSlots (a₁ b₁ a₂ b₂ : ℕ) : List (ℕ × ℕ) :=
  parents.flatMap fun l =>
    (List.range (slotCount a₁ b₁ a₂ b₂ l)).map fun j => (l, j)

/-- The chart label of a rim slot. -/
def rimLabel (a₁ b₁ a₂ b₂ l j : ℕ) : ℕ :=
  22 + (freshSlots a₁ b₁ a₂ b₂).idxOf (l, j)

/-- The edges outside the rooted tree, in the generator's order. -/
def X (a₁ b₁ a₂ b₂ : ℕ) : List (ℕ × ℕ) :=
  (a₁, b₁) :: (a₂, b₂) :: parents.flatMap fun l =>
    (List.range (slotCount a₁ b₁ a₂ b₂ l)).map fun j => (l, rimLabel a₁ b₁ a₂ b₂ l j)

/-- The order-42 chart with two horizontal edges `(a₁, b₁)` and `(a₂, b₂)` and no folds. -/
def E (a₁ b₁ a₂ b₂ : ℕ) : List (ℕ × ℕ) := tree ++ X a₁ b₁ a₂ b₂

/-- The rim labels below the labels of branch `C`. -/
def hubs (a₁ b₁ a₂ b₂ : ℕ) : List ℕ :=
  (freshSlots a₁ b₁ a₂ b₂).filterMap fun s =>
    if 18 ≤ s.1 then some (22 + (freshSlots a₁ b₁ a₂ b₂).idxOf s) else none

theorem mem_parents_iff {l : ℕ} : l ∈ parents ↔ 10 ≤ l ∧ l < 22 := by
  rw [parents, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hl, hl'⟩
    exact ⟨l - 10, by omega, by omega⟩

theorem mem_freshSlots_iff {a₁ b₁ a₂ b₂ : ℕ} {s : ℕ × ℕ} :
    s ∈ freshSlots a₁ b₁ a₂ b₂ ↔ 10 ≤ s.1 ∧ s.1 < 22 ∧ s.2 < slotCount a₁ b₁ a₂ b₂ s.1 := by
  constructor
  · intro hs
    obtain ⟨l, hl, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hs
    cases he
    obtain ⟨h1, h2⟩ := mem_parents_iff.mp hl
    exact ⟨h1, h2, List.mem_range.mp hj⟩
  · rintro ⟨h1, h2, hj⟩
    obtain ⟨l, j⟩ := s
    apply List.mem_flatMap.mpr
    exact ⟨l, mem_parents_iff.mpr ⟨h1, h2⟩, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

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

theorem length_freshSlots {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : 10 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ < 22)
    (ha₂ : 10 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 22) :
    (freshSlots a₁ b₁ a₂ b₂).length = 20 := by
  have hlen : (freshSlots a₁ b₁ a₂ b₂).length = (parents.map (slotCount a₁ b₁ a₂ b₂)).sum := by
    simp [freshSlots, List.length_flatMap]
  rw [hlen]
  have hpt : ∀ l, slotCount a₁ b₁ a₂ b₂ l +
      ((if l = a₁ then 1 else 0) + (if l = b₁ then 1 else 0) +
        (if l = a₂ then 1 else 0) + (if l = b₂ then 1 else 0)) = 2 := by
    intro l
    unfold slotCount
    split_ifs <;> omega
  have hsum : (parents.map fun l => slotCount a₁ b₁ a₂ b₂ l +
      ((if l = a₁ then 1 else 0) + (if l = b₁ then 1 else 0) +
        (if l = a₂ then 1 else 0) + (if l = b₂ then 1 else 0))).sum = 24 := by
    rw [List.map_congr_left (fun l _ => hpt l)]
    decide
  rw [sum_map_add, sum_map_add, sum_map_add, sum_map_add] at hsum
  rw [sum_ind_parents ha₁ (by omega), sum_ind_parents (by omega) hb₁,
    sum_ind_parents ha₂ (by omega), sum_ind_parents (by omega) hb₂] at hsum
  omega

theorem rimLabel_ge (a₁ b₁ a₂ b₂ l j : ℕ) : 22 ≤ rimLabel a₁ b₁ a₂ b₂ l j := by
  unfold rimLabel; omega

theorem rimLabel_lt {a₁ b₁ a₂ b₂ l j : ℕ}
    (ha₁ : 10 ≤ a₁) (h₁ : a₁ < b₁) (hb₁ : b₁ < 22)
    (ha₂ : 10 ≤ a₂) (h₂ : a₂ < b₂) (hb₂ : b₂ < 22)
    (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a₁ b₁ a₂ b₂ l) :
    rimLabel a₁ b₁ a₂ b₂ l j < 42 := by
  have hs : (l, j) ∈ freshSlots a₁ b₁ a₂ b₂ :=
    mem_freshSlots_iff.mpr ⟨hl, hl', by simpa using hj⟩
  have hi := List.idxOf_lt_length_iff.mpr hs
  rw [length_freshSlots ha₁ h₁ hb₁ ha₂ h₂ hb₂] at hi
  unfold rimLabel
  omega

theorem mem_X {a₁ b₁ a₂ b₂ l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22)
    (hj : j < slotCount a₁ b₁ a₂ b₂ l) : (l, rimLabel a₁ b₁ a₂ b₂ l j) ∈ X a₁ b₁ a₂ b₂ := by
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  exact ⟨l, mem_parents_iff.mpr ⟨hl, hl'⟩, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

/-- A rim slot below a label of branch `C` has a label among the hubs. -/
theorem mem_hubs {a₁ b₁ a₂ b₂ l j : ℕ} (hl : 18 ≤ l) (hl' : l < 22)
    (hj : j < slotCount a₁ b₁ a₂ b₂ l) : rimLabel a₁ b₁ a₂ b₂ l j ∈ hubs a₁ b₁ a₂ b₂ := by
  have hs : (l, j) ∈ freshSlots a₁ b₁ a₂ b₂ :=
    mem_freshSlots_iff.mpr ⟨by omega, hl', by simpa using hj⟩
  unfold rimLabel hubs
  apply List.mem_filterMap.mpr
  refine ⟨(l, j), hs, ?_⟩
  simp only [hl, ↓reduceIte]

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub42H
