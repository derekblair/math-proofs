import Mathlib

namespace ModularMarkerOrder

open Set

/-- In a finite type poset, every strict comparison between two non-cover
types has some cover type strictly between the endpoints. -/
theorem hasse_type_separator {T : Type*} [PartialOrder T] [Finite T]
    (H : Set T) (cover : ∀ ⦃a b : T⦄, a ⋖ b → a ∈ H ∨ b ∈ H)
    {a b : T} (ha : a ∉ H) (hb : b ∉ H) (hab : a < b) :
    ∃ c ∈ H, a < c ∧ c < b := by
  obtain ⟨c, hac, hcb⟩ := exists_covBy_le_of_lt hab
  have hc : c ∈ H := (cover hac).resolve_left ha
  have hn : c ≠ b := by
    intro e
    exact hb (e ▸ hc)
  exact ⟨c, hc, hac.lt, lt_of_le_of_ne hcb hn⟩

/-- A marker skeleton summarizes only the extremal representation of each
cover type; individual occurrences need only lie within their interval. -/
structure Skeleton {T L : Type*} [PartialOrder T] [Preorder L]
    (H : Set T) where
  first : T → L
  last : T → L
  interval : ∀ ⦃c⦄, c ∈ H → first c ≤ last c
  coreOrder : ∀ ⦃c d⦄, c ∈ H → d ∈ H → c < d → last c < first d

/-- Position obligations for one occurrence of a type. -/
structure Fits {T L : Type*} [PartialOrder T] [Preorder L]
    {H : Set T} (M : Skeleton (L := L) H) (t : T) (p : L) : Prop where
  inside : t ∈ H → M.first t ≤ p ∧ p ≤ M.last t
  after : t ∉ H → ∀ ⦃c⦄, c ∈ H → c < t → M.last c < p
  before : t ∉ H → ∀ ⦃c⦄, c ∈ H → t < c → p < M.first c

/-- All comparisons between occurrences of distinct comparable types are
preserved. In the outside/outside case only one separator is needed. -/
theorem Skeleton.compare {T L : Type*} [PartialOrder T] [Preorder L]
    {H : Set T} (M : Skeleton (L := L) H)
    (sep : ∀ ⦃a b : T⦄, a ∉ H → b ∉ H → a < b → ∃ c ∈ H, a < c ∧ c < b)
    {a b : T} {p q : L} (ha : Fits M a p) (hb : Fits M b q) (hab : a < b) :
    p < q := by
  by_cases ac : a ∈ H <;> by_cases bc : b ∈ H
  · exact lt_of_le_of_lt (ha.inside ac).2
      (lt_of_lt_of_le (M.coreOrder ac bc hab) (hb.inside bc).1)
  · exact lt_of_le_of_lt (ha.inside ac).2 (hb.after bc ac hab)
  · exact lt_of_lt_of_le (ha.before ac bc hab) (hb.inside bc).1
  · obtain ⟨c, hc, hac, hcb⟩ := sep ac bc hab
    exact lt_trans (lt_of_lt_of_le (ha.before ac hc hac) (M.interval hc))
      (hb.after bc hc hcb)

/-- Hasse coverage is sufficient for the skeleton comparison rule. -/
theorem Skeleton.compare_of_hasseCover {T L : Type*}
    [PartialOrder T] [Finite T] [Preorder L]
    {H : Set T} (M : Skeleton (L := L) H)
    (cover : ∀ ⦃a b : T⦄, a ⋖ b → a ∈ H ∨ b ∈ H)
    {a b : T} {p q : L} (ha : Fits M a p) (hb : Fits M b q) (hab : a < b) :
    p < q :=
  M.compare (fun {_ _} h₁ h₂ h₃ => hasse_type_separator H cover h₁ h₂ h₃) ha hb hab

/-- Lift the marker rule from types to labelled vertices.  Comparisons
inside a single type must be supplied by that module's local order. -/
theorem marker_order_extends {V T L : Type*}
    [PartialOrder V] [PartialOrder T] [Finite T] [Preorder L]
    {H : Set T} (M : Skeleton (L := L) H)
    (cover : ∀ ⦃a b : T⦄, a ⋖ b → a ∈ H ∨ b ∈ H)
    (type : V → T) (pos : V → L)
    (fits : ∀ x, Fits M (type x) (pos x))
    (quotient : ∀ ⦃x y : V⦄, x < y → type x = type y ∨ type x < type y)
    (internal : ∀ ⦃x y : V⦄, x < y → type x = type y → pos x < pos y) :
    ∀ ⦃x y : V⦄, x < y → pos x < pos y := by
  intro x y hxy
  rcases quotient hxy with h | h
  · exact internal hxy h
  · exact M.compare_of_hasseCover cover (fits x) (fits y) h


section Extract
variable {P T : Type*} [Fintype P] [DecidableEq T]
variable (word : P → T) (pos : P → ℕ)

def occurrence (t : T) : Finset ℕ :=
  (Finset.univ.filter (fun i => word i = t)).image pos

theorem mem_occurrence {t : T} {n : ℕ} :
    n ∈ occurrence word pos t ↔ ∃ i, word i = t ∧ pos i = n := by
  simp [occurrence]

def firstAt (t : T) : ℕ :=
  if h : (occurrence word pos t).Nonempty then (occurrence word pos t).min' h else 0

def lastAt (t : T) : ℕ :=
  if h : (occurrence word pos t).Nonempty then (occurrence word pos t).max' h else 0

theorem extrema_attained {t : T} (h : (occurrence word pos t).Nonempty) :
    (∃ i, word i = t ∧ pos i = firstAt word pos t) ∧
      (∃ i, word i = t ∧ pos i = lastAt word pos t) := by
  constructor
  · apply (mem_occurrence word pos).mp
    simpa [firstAt, h] using (occurrence word pos t).min'_mem h
  · apply (mem_occurrence word pos).mp
    simpa [lastAt, h] using (occurrence word pos t).max'_mem h

theorem extrema_bound (i : P) :
    firstAt word pos (word i) ≤ pos i ∧ pos i ≤ lastAt word pos (word i) := by
  have hm : pos i ∈ occurrence word pos (word i) :=
    (mem_occurrence word pos).mpr ⟨i, rfl, rfl⟩
  have h : (occurrence word pos (word i)).Nonempty := ⟨_, hm⟩
  exact ⟨by simpa [firstAt, h] using (occurrence word pos (word i)).min'_le _ hm,
    by simpa [lastAt, h] using (occurrence word pos (word i)).le_max' _ hm⟩

variable [PartialOrder T] (H : Set T)

/-- Every type-order-preserving word with all cover types present gives a
canonical skeleton consisting of its actual first and last occurrences. -/
def markWord
    (present : ∀ t ∈ H, (occurrence word pos t).Nonempty)
    (preserves : ∀ i j, word i < word j → pos i < pos j) :
    Skeleton (L := ℕ) H where
  first := firstAt word pos
  last := lastAt word pos
  interval {_} ht := by
    obtain ⟨i, hi, _⟩ := (extrema_attained word pos (present _ ht)).1
    have h := extrema_bound word pos i
    rw [hi] at h
    exact le_trans h.1 h.2
  coreOrder {_ _} hc hd hcd := by
    obtain ⟨i, hi, ei⟩ := (extrema_attained word pos (present _ hc)).2
    obtain ⟨j, hj, ej⟩ := (extrema_attained word pos (present _ hd)).1
    have h := preserves i j (hi.symm ▸ hj.symm ▸ hcd)
    exact ei ▸ ej ▸ h

theorem markWord_fits
    (present : ∀ t ∈ H, (occurrence word pos t).Nonempty)
    (preserves : ∀ i j, word i < word j → pos i < pos j)
    (i : P) : Fits (markWord word pos H present preserves) (word i) (pos i) := by
  constructor
  · intro _
    exact extrema_bound word pos i
  · intro _ c hc hci
    obtain ⟨j, hj, ej⟩ := (extrema_attained word pos (present _ hc)).2
    have h := preserves j i (hj.symm ▸ hci)
    change lastAt word pos c < pos i
    exact ej ▸ h
  · intro _ c hc hic
    obtain ⟨j, hj, ej⟩ := (extrema_attained word pos (present _ hc)).1
    have h := preserves i j (hj.symm ▸ hic)
    change pos i < firstAt word pos c
    exact ej ▸ h

/-- Marking is inverse on occupied core endpoints: if prescribed markers
are actual occurrences and every occurrence fits the intervals, taking
the extrema recovers the prescribed first and last markers. -/
theorem extrema_recover (M : Skeleton (L := ℕ) H)
    (fits : ∀ i, Fits M (word i) (pos i))
    {t : T} (ht : t ∈ H)
    (hf : M.first t ∈ occurrence word pos t)
    (hl : M.last t ∈ occurrence word pos t) :
    firstAt word pos t = M.first t ∧ lastAt word pos t = M.last t := by
  have h : (occurrence word pos t).Nonempty := ⟨_, hf⟩
  constructor
  · simp only [firstAt, h, dite_true]
    apply le_antisymm ((occurrence word pos t).min'_le _ hf)
    apply (occurrence word pos t).le_min' h
    intro p hp
    obtain ⟨i, hi, e⟩ := (mem_occurrence word pos).mp hp
    have hh := ((fits i).inside (hi.symm ▸ ht)).1
    rwa [hi, e] at hh
  · simp only [lastAt, h, dite_true]
    apply le_antisymm _ ((occurrence word pos t).le_max' _ hl)
    apply (occurrence word pos t).max'_le h
    intro p hp
    obtain ⟨i, hi, e⟩ := (mem_occurrence word pos).mp hp
    have hh := ((fits i).inside (hi.symm ▸ ht)).2
    rwa [hi, e] at hh

#print axioms markWord_fits
#print axioms extrema_recover
end Extract
#print axioms hasse_type_separator
#print axioms Skeleton.compare
#print axioms marker_order_extends
end ModularMarkerOrder
