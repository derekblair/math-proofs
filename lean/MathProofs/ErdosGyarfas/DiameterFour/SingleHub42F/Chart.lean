import Mathlib.Tactic.IntervalCases
import MathProofs.ErdosGyarfas.DiameterFour.ChartTree
import MathProofs.ErdosGyarfas.DiameterFour.Completion

/-!
# Charts with folds below a far root

A chart with folds fixes the labelled tree of `ChartTree` below a root, one horizontal edge
`(a, b)` inside layer three, and the rim slots below the labels `10, …, 21`. A label that meets
the horizontal edge has one rim slot, the others two. A *fold* is a rim vertex below two parents:
its slot below one parent, an *alias source*, is the slot below another, the alias target.

* `aliases t`: the folds of the order-42 charts, by type: below `18, 20` and `18, 21` (`t = 1`),
  or below `18, 20` and `19, 20` (`t = 2`). The first slot of `20` is the first slot of `18`; the
  first slot of `21`, or the second slot of `20`, is the second slot of `18`, or the first slot of
  `19`.
* `freshSlots t a b`: the rim slots that receive a label of their own, in parent-and-slot order;
  `rimLabel`, `X`, `E`: the chart, with rim labels from `22`.
* `hubs t a b`: the rim labels below branch `C`.

The labelling of a graph by such a chart is `SingleHub42F.Labelling`. This module is the
order-43 chart of `SingleHub43.Labelling` with its one alias replaced by a list; that module is
left as it is.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub42F

/-- The folds of the order-42 charts, by type: each alias maps the slot of a fold below one
parent to the slot of that fold below another. -/
def aliases (t : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((20, 0), (18, 0)), if t = 1 then ((21, 0), (18, 1)) else ((20, 1), (19, 0))]

/-- The number of rim slots below a label of layer three: one below an end of the horizontal
edge, two otherwise. -/
def slotCount (a b l : ℕ) : ℕ := if l = a ∨ l = b then 1 else 2

/-- The twelve labels of layer three, in chart order. -/
def parents : List ℕ := List.range' 10 12

/-- The slot `(l, j)` is a slot of a fold below the parent `l`. -/
def IsAlias (t l j : ℕ) : Prop := (l, j) ∈ (aliases t).map Prod.fst

instance (t l j : ℕ) : Decidable (IsAlias t l j) := by unfold IsAlias; infer_instance

/-- The fresh slot supplying the label of the rim slot `s`. -/
def rimSource : List ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ → ℕ × ℕ
  | [], s => s
  | ((k, e) :: rest), s => if s = k then e else rimSource rest s

/-- The rim slots that receive a label of their own. -/
def freshSlots (t a b : ℕ) : List (ℕ × ℕ) :=
  parents.flatMap fun l =>
    (List.range (slotCount a b l)).filterMap fun (j : ℕ) =>
      if IsAlias t l j then none else some (l, j)

/-- The chart label of a rim slot. -/
def rimLabel (t a b l j : ℕ) : ℕ :=
  22 + (freshSlots t a b).idxOf (rimSource (aliases t) (l, j))

/-- The edges outside the rooted tree, in the generator's order. -/
def X (t a b : ℕ) : List (ℕ × ℕ) :=
  (a, b) :: parents.flatMap fun l =>
    (List.range (slotCount a b l)).map fun j => (l, rimLabel t a b l j)

/-- The chart with the folds of type `t` and the horizontal edge `(a, b)`. -/
def E (t a b : ℕ) : List (ℕ × ℕ) := tree ++ X t a b

/-- The rim labels below the labels of branch `C`. -/
def hubs (t a b : ℕ) : List ℕ :=
  (freshSlots t a b).filterMap fun s =>
    if 18 ≤ s.1 then some (22 + (freshSlots t a b).idxOf s) else none

/-- The chart is feasible: the horizontal edge meets neither the vertex that parents both
folds of its type, whose fourth neighbour that fold would be. -/
def Feasible (t a b : ℕ) : Prop :=
  (t = 1 → a ≠ 18 ∧ b ≠ 18) ∧ (t = 2 → a ≠ 20 ∧ b ≠ 20)

theorem mem_parents_iff {l : ℕ} : l ∈ parents ↔ 10 ≤ l ∧ l < 22 := by
  rw [parents, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hl, hl'⟩
    exact ⟨l - 10, by omega, by omega⟩

theorem mem_freshSlots_iff {t a b : ℕ} {s : ℕ × ℕ} :
    s ∈ freshSlots t a b ↔ 10 ≤ s.1 ∧ s.1 < 22 ∧ s.2 < slotCount a b s.1 ∧ ¬ IsAlias t s.1 s.2 := by
  constructor
  · intro hs
    obtain ⟨l, hl, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, hj, he⟩ := List.mem_filterMap.mp hs
    obtain ⟨h1, h2⟩ := mem_parents_iff.mp hl
    by_cases h : IsAlias t l j
    · simp [h] at he
    · have e : s = (l, j) := by simpa [h] using he.symm
      cases e
      exact ⟨h1, h2, List.mem_range.mp hj, h⟩
  · rintro ⟨h1, h2, hj, h⟩
    obtain ⟨l, j⟩ := s
    apply List.mem_flatMap.mpr
    exact ⟨l, mem_parents_iff.mpr ⟨h1, h2⟩,
      List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hj, by simp [h]⟩⟩

theorem aliases_one : aliases 1 = [((20, 0), (18, 0)), ((21, 0), (18, 1))] := by simp [aliases]

theorem aliases_two : aliases 2 = [((20, 0), (18, 0)), ((20, 1), (19, 0))] := by simp [aliases]

theorem isAlias_iff {t l j : ℕ} (ht : t = 1 ∨ t = 2) :
    IsAlias t l j ↔ (l, j) = (20, 0) ∨ (t = 1 ∧ (l, j) = (21, 0)) ∨ (t = 2 ∧ (l, j) = (20, 1)) := by
  rcases ht with rfl | rfl <;> simp [IsAlias, aliases_one, aliases_two]

theorem rimSource_fst {t l j : ℕ} (h : (l, j) = (20, 0)) :
    rimSource (aliases t) (l, j) = (18, 0) := by simp [aliases, rimSource, h]

theorem rimSource_snd₁ {l j : ℕ} (h : (l, j) = (21, 0)) :
    rimSource (aliases 1) (l, j) = (18, 1) := by simp [aliases_one, rimSource, h]

theorem rimSource_snd₂ {l j : ℕ} (h : (l, j) = (20, 1)) :
    rimSource (aliases 2) (l, j) = (19, 0) := by simp [aliases_two, rimSource, h]

theorem rimSource_eq {t l j : ℕ} (ht : t = 1 ∨ t = 2) (h : IsAlias t l j) :
    ∃ e, (e = (18, 0) ∨ (t = 1 ∧ e = (18, 1)) ∨ (t = 2 ∧ e = (19, 0))) ∧
      rimSource (aliases t) (l, j) = e := by
  rcases (isAlias_iff ht).mp h with h20 | ⟨rfl, h21⟩ | ⟨rfl, h201⟩
  · exact ⟨(18, 0), Or.inl rfl, rimSource_fst h20⟩
  · exact ⟨(18, 1), Or.inr (Or.inl ⟨rfl, rfl⟩), rimSource_snd₁ h21⟩
  · exact ⟨(19, 0), Or.inr (Or.inr ⟨rfl, rfl⟩), rimSource_snd₂ h201⟩

theorem rimSource_of_not_alias {t l j : ℕ} (ht : t = 1 ∨ t = 2) (h : ¬ IsAlias t l j) :
    rimSource (aliases t) (l, j) = (l, j) := by
  rcases ht with rfl | rfl
  · have h1 : (l, j) ≠ (20, 0) := fun e => h ((isAlias_iff (Or.inl rfl)).mpr (Or.inl e))
    have h2 : (l, j) ≠ (21, 0) := fun e => h ((isAlias_iff (Or.inl rfl)).mpr (Or.inr (Or.inl ⟨rfl, e⟩)))
    simp [rimSource, aliases_one, h1, h2]
  · have h1 : (l, j) ≠ (20, 0) := fun e => h ((isAlias_iff (Or.inr rfl)).mpr (Or.inl e))
    have h2 : (l, j) ≠ (20, 1) := fun e => h ((isAlias_iff (Or.inr rfl)).mpr (Or.inr (Or.inr ⟨rfl, e⟩)))
    simp [rimSource, aliases_two, h1, h2]

/-- Every alias target is the slot of a fresh vertex below branch `C`, and no alias target is an
alias source. -/
theorem target_mem {t a b : ℕ} (ht : t = 1 ∨ t = 2) (hfeas : Feasible t a b) {e : ℕ × ℕ}
    (he : e = (18, 0) ∨ (t = 1 ∧ e = (18, 1)) ∨ (t = 2 ∧ e = (19, 0))) :
    e ∈ freshSlots t a b ∧ 18 ≤ e.1 := by
  rcases ht with rfl | rfl
  · rcases he with rfl | ⟨-, rfl⟩ | ⟨h, -⟩
    · refine ⟨mem_freshSlots_iff.mpr ⟨by decide, by decide, by unfold slotCount; split <;> omega,
        ?_⟩, by decide⟩
      rw [isAlias_iff (Or.inl rfl)]
      decide
    · obtain ⟨h1, h2⟩ := hfeas.1 rfl
      refine ⟨mem_freshSlots_iff.mpr ⟨by decide, by decide, by unfold slotCount; split <;> omega,
        ?_⟩, by decide⟩
      rw [isAlias_iff (Or.inl rfl)]
      decide
    · omega
  · rcases he with rfl | ⟨h, -⟩ | ⟨-, rfl⟩
    · refine ⟨mem_freshSlots_iff.mpr ⟨by decide, by decide, by unfold slotCount; split <;> omega,
        ?_⟩, by decide⟩
      rw [isAlias_iff (Or.inr rfl)]
      decide
    · omega
    · refine ⟨mem_freshSlots_iff.mpr ⟨by decide, by decide, by unfold slotCount; split <;> omega,
        ?_⟩, by decide⟩
      rw [isAlias_iff (Or.inr rfl)]
      decide

/-- The rim slot supplying a rim label is a fresh slot. -/
theorem rimSource_mem {t a b l j : ℕ} (ht : t = 1 ∨ t = 2) (hfeas : Feasible t a b)
    (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a b l) :
    rimSource (aliases t) (l, j) ∈ freshSlots t a b := by
  by_cases h : IsAlias t l j
  · obtain ⟨e, he, hsrc⟩ := rimSource_eq ht h
    rw [hsrc]
    exact (target_mem ht hfeas he).1
  · rw [rimSource_of_not_alias ht h]
    exact mem_freshSlots_iff.mpr ⟨hl, hl', hj, h⟩

theorem length_freshSlots {t a b : ℕ} (ht : t = 1 ∨ t = 2) (ha : 10 ≤ a) (hab : a < b)
    (hb : b < 22) (hfeas : Feasible t a b) : (freshSlots t a b).length = 20 := by
  have ha' : a < 22 := by omega
  rcases ht with rfl | rfl
  · interval_cases a <;> interval_cases b <;> decide +kernel
  · obtain ⟨h1, h2⟩ := hfeas.2 rfl
    interval_cases a <;> interval_cases b <;> first | decide +kernel | omega

theorem rimLabel_ge (t a b l j : ℕ) : 22 ≤ rimLabel t a b l j := by unfold rimLabel; omega

theorem rimLabel_lt {t a b l j : ℕ} (ht : t = 1 ∨ t = 2) (hfeas : Feasible t a b)
    (ha : 10 ≤ a) (hab : a < b) (hb : b < 22) (hl : 10 ≤ l) (hl' : l < 22)
    (hj : j < slotCount a b l) : rimLabel t a b l j < 42 := by
  have hs := rimSource_mem ht hfeas hl hl' hj
  have hi := List.idxOf_lt_length_iff.mpr hs
  rw [length_freshSlots ht ha hab hb hfeas] at hi
  unfold rimLabel
  omega

theorem mem_X {t a b l j : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hj : j < slotCount a b l) :
    (l, rimLabel t a b l j) ∈ X t a b := by
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  exact ⟨l, mem_parents_iff.mpr ⟨hl, hl'⟩, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

/-- A rim slot below a label of branch `C` has a label among the hubs. -/
theorem mem_hubs {t a b l j : ℕ} (ht : t = 1 ∨ t = 2) (hfeas : Feasible t a b)
    (hl : 18 ≤ l) (hl' : l < 22) (hj : j < slotCount a b l) :
    rimLabel t a b l j ∈ hubs t a b := by
  have hs := rimSource_mem ht hfeas (by omega) hl' hj
  have hC : 18 ≤ (rimSource (aliases t) (l, j)).1 := by
    by_cases h : IsAlias t l j
    · obtain ⟨e, he, hsrc⟩ := rimSource_eq ht h
      rw [hsrc]
      exact (target_mem ht hfeas he).2
    · rw [rimSource_of_not_alias ht h]
      exact hl
  unfold rimLabel hubs
  apply List.mem_filterMap.mpr
  refine ⟨rimSource (aliases t) (l, j), hs, ?_⟩
  simp only [hC, ↓reduceIte]

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub42F
