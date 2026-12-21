import MathProofs.Erdos151.RamseySilentClasses
import Mathlib.Tactic.IntervalCases

/-! The labels of a labeling with thirty-six incidences. Every row has six
entries when every row has at least six. With `t` blanks and `p` singletons,
the other `34 - t - p` vertices carry `36 - p` marks, so every label has at
most three marks and exactly `36 - p - 2 (34 - t - p)` labels have three, when
that number is at most one. A row is its private group and the classes of the
labels of two or three marks that contain the mark. The marks can be renamed so
that the private groups do not increase: the sorted vector is one of a finite
list. -/
open Finset
open scoped Classical
namespace Erdos151
open Frozen

/-! ### The labels -/

/-- The vertices with at least two marks. -/
def Frozen.multi (L : Fin 34 → Finset (Fin 6)) := univ.filter fun x => 2 ≤ (L x).card

/-- The vertices with three marks. -/
def Frozen.triple (L : Fin 34 → Finset (Fin 6)) := univ.filter fun x => (L x).card = 3

theorem Frozen.mem_multi {x : Fin 34} : x ∈ multi L ↔ 2 ≤ (L x).card := by simp [Frozen.multi]

theorem Frozen.mem_triple {x : Fin 34} : x ∈ triple L ↔ (L x).card = 3 := by simp [Frozen.triple]

/-- The singletons are the vertices with one mark. -/
theorem Frozen.once_filter (L : Fin 34 → Finset (Fin 6)) :
    once L = univ.filter (fun x => (L x).card = 1) := by
  ext x
  simpa only [mem_filter, mem_univ, true_and] using Frozen.mem_once

/-- The blanks, the singletons and the vertices with at least two marks are
the disjoint classes of a partition of the vertices. -/
theorem Frozen.card_multi (L : Fin 34 → Finset (Fin 6)) :
    (multi L).card = 34 - (blank L).card - (once L).card := by
  classical
  have h1 := Frozen.once_filter L
  have hsub : Disjoint (univ.filter (fun x => (L x).card = 0)) (univ.filter (fun x => (L x).card = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [mem_filter] at hx0 hx1
    omega
  have hcard01 : ((univ.filter (fun x => (L x).card = 0)) ∪ (univ.filter (fun x => (L x).card = 1))).card =
      (blank L).card + (once L).card := by
    rw [card_union_of_disjoint hsub]
    simp only [h1]
    rfl
  have hunion : univ.filter (fun x => ¬ 2 ≤ (L x).card) =
      (univ.filter (fun x => (L x).card = 0)) ∪ (univ.filter (fun x => (L x).card = 1)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor <;> intro h <;> omega
  have hcm := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 34)))
    (p := fun x => 2 ≤ (L x).card)
  simp only [card_univ, Fintype.card_fin] at hcm
  rw [hunion, hcard01] at hcm
  change #(univ.filter (fun x => 2 ≤ (L x).card)) = _
  omega

/-- The sum over the vertices is the sum over the singletons and the sum over
the vertices with at least two marks. -/
theorem Frozen.sum_split (L : Fin 34 → Finset (Fin 6)) (f : Fin 34 → ℕ) :
    ∑ x, f x = ∑ x ∈ blank L, f x + ∑ x ∈ once L, f x + ∑ x ∈ multi L, f x := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin 34)))
    (p := fun x => 2 ≤ (L x).card) f
  have hpart : univ.filter (fun x => ¬ 2 ≤ (L x).card) = once L ∪ blank L := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, Frozen.mem_once, Frozen.blank]
    constructor <;> intro h <;> omega
  have hd : Disjoint (once L) (blank L) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    rw [Frozen.mem_once] at hx1
    have hx0' : (L x).card = 0 := by
      simpa only [Frozen.blank, mem_filter, mem_univ, true_and] using hx0
    omega
  rw [← hsplit]
  have hm : ∑ x ∈ multi L, f x = ∑ x ∈ univ.filter (fun x => 2 ≤ (L x).card), f x := rfl
  rw [hm, hpart, Finset.sum_union hd]
  omega

/-- The incidences are the singletons and the incidences of the vertices with
at least two marks. -/
theorem Frozen.sum_labels (L : Fin 34 → Finset (Fin 6)) :
    (∑ x, (L x).card) = (once L).card + ∑ x ∈ multi L, (L x).card := by
  classical
  rw [Frozen.sum_split L (fun x => (L x).card)]
  have hz : ∑ x ∈ blank L, (L x).card = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact (mem_filter.mp hx).2
  simp only [hz, zero_add, Finset.card_eq_sum_ones (once L)]
  rw [Finset.sum_congr rfl (fun x hx => (Frozen.mem_once.mp hx).symm)]

/-- Two per vertex, as a sum. -/
theorem Frozen.sum_two (L : Fin 34 → Finset (Fin 6)) :
    2 * (multi L).card = ∑ _x ∈ multi L, 2 := by
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every vertex with at least two marks has at least two incidences. -/
theorem Frozen.two_le (L : Fin 34 → Finset (Fin 6)) :
    2 * (multi L).card ≤ ∑ x ∈ multi L, (L x).card := by
  rw [Frozen.sum_two L]
  refine Finset.sum_le_sum ?_
  intro x hx
  rw [Frozen.mem_multi] at hx
  omega

/-- The incidences of the vertices with at least two marks exceed two per
vertex by the excess `E`. -/
theorem Frozen.sum_multi (L : Fin 34 → Finset (Fin 6)) (hs : (∑ x, (L x).card) = 36) :
    ∑ x ∈ multi L, (L x).card = 2 * (multi L).card +
      (36 - (once L).card - 2 * (34 - (blank L).card - (once L).card)) := by
  have hs' := Frozen.sum_labels L
  rw [hs] at hs'
  have k := Frozen.card_multi L
  have h2 := Frozen.two_le L
  omega

/-- The vertices with at least three marks, among those with at least two. -/
theorem Frozen.count_ge_three (L : Fin 34 → Finset (Fin 6)) :
    (univ.filter fun x => 3 ≤ (L x).card).card = ∑ x ∈ multi L, if 3 ≤ (L x).card then 1 else 0 := by
  classical
  rw [Finset.sum_boole]
  have hs : univ.filter (fun x => 3 ≤ (L x).card) = (multi L).filter (fun x => 3 ≤ (L x).card) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Frozen.multi]
    constructor
    · intro h
      exact ⟨by omega, h⟩
    · intro h
      exact h.2
  rw [hs, Nat.cast_id]

/-- The vertices with at least three marks, and one more for a vertex `x`
with at least four: at least two per vertex, one for three, one for four. -/
theorem Frozen.sum_ge_three (L : Fin 34 → Finset (Fin 6)) (x : Fin 34) (hxm : x ∈ multi L)
    (hbig : 3 < (L x).card) :
    2 * (multi L).card + (univ.filter fun x => 3 ≤ (L x).card).card + 1 ≤ ∑ x' ∈ multi L, (L x').card := by
  classical
  have hN := Frozen.count_ge_three L
  have h1 : ∑ x' ∈ multi L, (2 + (if 3 ≤ (L x').card then 1 else 0) + (if x' = x then 1 else 0)) =
      2 * (multi L).card + (univ.filter fun x => 3 ≤ (L x).card).card + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hN, Frozen.sum_two L]
    have hsing : (multi L).filter (fun b => b = x) = {x} := by
      ext b
      simp only [mem_filter, mem_singleton]
      constructor
      · intro h
        rcases h with ⟨-, rfl⟩
        rfl
      · intro rfl
        exact ⟨hxm, rfl⟩
    simp only [Finset.sum_boole, hsing, card_singleton, Nat.cast_id, Nat.cast_one]
  rw [← h1]
  refine Finset.sum_le_sum ?_
  intro x' hx'
  rw [Frozen.mem_multi] at hx'
  by_cases hxx : x = x'
  · subst hxx
    have h3 : 3 ≤ (L x).card := by omega
    simp only [h3, ite_true]
    omega
  · by_cases h3 : 3 ≤ (L x').card
    · have hxx' : ¬ (x' = x) := fun e => hxx e.symm
      simp only [h3, hxx', ite_true, ite_false]
    · have hxx' : ¬ (x' = x) := fun e => hxx e.symm
      simp only [h3, hxx', ite_false]
      omega

/-- With at most three marks, the incidences are two per vertex and one more
for each vertex with three marks. -/
theorem Frozen.sum_eq_three (L : Fin 34 → Finset (Fin 6)) (h3 : ∀ x, (L x).card ≤ 3) :
    ∑ x ∈ multi L, (L x).card = 2 * (multi L).card + (univ.filter fun x => 3 ≤ (L x).card).card := by
  classical
  have hN := Frozen.count_ge_three L
  have h1 : ∑ x ∈ multi L, (2 + (if 3 ≤ (L x).card then 1 else 0)) =
      2 * (multi L).card + (univ.filter fun x => 3 ≤ (L x).card).card := by
    rw [Finset.sum_add_distrib, hN, Frozen.sum_two L]
  rw [← h1]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [Frozen.mem_multi] at hx
  have hx3 := h3 x
  by_cases hx3' : 3 ≤ (L x).card
  · simp only [hx3', ite_true]
    omega
  · simp only [hx3', ite_false]
    omega

/-- Every label has at most three marks, and the number of labels with three
marks is the excess, when the excess is at most one. -/
theorem Frozen.label_sizes (L : Fin 34 → Finset (Fin 6)) (hs : (∑ x, (L x).card) = 36)
    (hE : 36 - (once L).card - 2 * (34 - (blank L).card - (once L).card) ≤ 1) :
    (∀ x, (L x).card ≤ 3) ∧ (triple L).card = 36 - (once L).card - 2 * (34 - (blank L).card - (once L).card) := by
  classical
  have hex := Frozen.sum_multi L hs
  have k := Frozen.card_multi L
  -- no label has four marks or more: it would count twice in the excess
  have h3 : ∀ x, (L x).card ≤ 3 := by
    intro x
    by_contra! hbig
    have hxm : x ∈ multi L := Frozen.mem_multi.mpr (by omega)
    have hge := Frozen.sum_ge_three L x hxm hbig
    have hN1 : 0 < (univ.filter fun x => 3 ≤ (L x).card).card :=
      Finset.card_pos.mpr ⟨x, by simp only [mem_filter, mem_univ, true_and]; omega⟩
    have hNE : (univ.filter fun x => 3 ≤ (L x).card).card + 1 ≤
        36 - (once L).card - 2 * (34 - (blank L).card - (once L).card) := by omega
    omega
  have hcount : (univ.filter fun x => 3 ≤ (L x).card).card = 36 - (once L).card -
      2 * (34 - (blank L).card - (once L).card) := by
    have heq := Frozen.sum_eq_three L h3
    have hNE : (univ.filter fun x => 3 ≤ (L x).card).card =
        36 - (once L).card - 2 * (34 - (blank L).card - (once L).card) := by omega
    exact hNE
  have hfilter : univ.filter (fun x => 3 ≤ (L x).card) = triple L := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Frozen.mem_triple]
    constructor
    · intro h
      have := h3 x
      omega
    · intro h
      omega
  constructor
  · exact h3
  · rw [← hfilter, hcount]

/-! ### The rows -/

/-- A row is counted by its incidences. -/
theorem Frozen.card_row_sum (L : Fin 34 → Finset (Fin 6)) (a : Fin 6) :
    (row L a).card = ∑ x, if a ∈ L x then 1 else 0 := by
  classical
  rw [Finset.sum_boole]
  rfl

/-- Every row has six entries when every row has at least six and there are
thirty-six incidences. -/
theorem Frozen.rows_six (L : Fin 34 → Finset (Fin 6)) (h6 : ∀ a, 6 ≤ (row L a).card)
    (hs : (∑ x, (L x).card) = 36) (a : Fin 6) : (row L a).card = 6 := by
  have h := Finset.sum_erase_add (univ : Finset (Fin 6)) (mem_univ a) (f := fun b => (row L b).card)
  have hle : ∑ b ∈ univ.erase a, 6 ≤ ∑ b ∈ univ.erase a, (row L b).card :=
    Finset.sum_le_sum (fun b _ => h6 b)
  rw [Finset.sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
    smul_eq_mul] at hle
  rw [Frozen.sum_rows L, hs] at h
  have := h6 a
  omega

/-- The classes of the labels of at least two marks that contain a mark. -/
def Frozen.labelsWith (a : Fin 6) : Finset (Finset (Fin 6)) :=
  univ.filter fun c => 2 ≤ c.card ∧ a ∈ c

/-- The labels with three marks that contain a mark. -/
def Frozen.triplesWith (a : Fin 6) : Finset (Finset (Fin 6)) :=
  univ.filter fun c => c.card = 3 ∧ a ∈ c

/-- No vertex carries a label of four marks or more, when every label has at
most three. -/
theorem Frozen.cls_big (L : Fin 34 → Finset (Fin 6)) (h3 : ∀ x, (L x).card ≤ 3)
    {c : Finset (Fin 6)} (hc : 4 ≤ c.card) : cls L c = ∅ := by
  ext x
  rw [Frozen.mem_cls]
  constructor
  · intro h
    have := h3 x
    rw [h] at this
    omega
  · intro h
    simp at h

/-- A row is its private group and the classes of the labels containing the mark. -/
theorem Frozen.row_split_three (L : Fin 34 → Finset (Fin 6)) (a : Fin 6) :
    row L a = group L a ∪ ((Frozen.labelsWith a).biUnion (cls L)) := by
  classical
  apply Finset.ext
  intro x
  have hmem : x ∈ group L a ∪ (Frozen.labelsWith a).biUnion (cls L) ↔
      L x = {a} ∨ (2 ≤ (L x).card ∧ a ∈ L x) := by
    rw [mem_union, Frozen.group, mem_biUnion]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | ⟨c, hc, hx⟩)
      · exact Or.inl h
      · right
        rw [Frozen.mem_cls.mp hx]
        exact (mem_filter.mp hc).2
    · rintro (h | ⟨h2, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨L x, mem_filter.mpr ⟨mem_univ _, h2, hm⟩, Frozen.mem_cls.mpr rfl⟩
  rw [Frozen.row]
  simp only [mem_filter, mem_univ, true_and]
  rw [hmem]
  constructor
  · intro h
    by_cases h1 : (L x).card = 1
    · left
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
      rw [hc] at h
      have hac : a = c := Finset.mem_singleton.mp h
      rw [hac]
      exact hc
    · right
      have hpos : 1 ≤ (L x).card := Finset.one_le_card.mpr ⟨a, h⟩
      exact ⟨by omega, h⟩
  · intro h
    rcases h with h | ⟨-, h⟩
    · rw [h]
      exact Finset.mem_singleton.mpr rfl
    · exact h

/-- A row is its private group and the classes of the labels containing the mark. -/
theorem Frozen.card_row_split (L : Fin 34 → Finset (Fin 6)) (h3 : ∀ x, (L x).card ≤ 3) (a : Fin 6) :
    (row L a).card = (group L a).card + ∑ b, Frozen.mult L a b +
      ∑ c ∈ Frozen.triplesWith a, (cls L c).card := by
  classical
  have hd : Disjoint (group L a) ((Frozen.labelsWith a).biUnion (cls L)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Frozen.group, mem_filter] at hx1
    obtain ⟨-, hx1⟩ := hx1
    rw [mem_biUnion] at hx2
    obtain ⟨c, hc, hx2⟩ := hx2
    have hcx : c = L x := (Frozen.mem_cls.mp hx2).symm
    rw [hcx, hx1] at hc
    have := (mem_filter.mp hc).2 |>.1
    simp at this

  rw [Frozen.row_split_three, Finset.card_union_of_disjoint hd, add_assoc, add_left_cancel_iff]
  -- the classes of the labels
  have hdisj : (↑(Frozen.labelsWith a) : Set (Finset (Fin 6))).PairwiseDisjoint (cls L) := by
    intro c hc d hd hne
    exact Frozen.cls_disjoint hne
  rw [Finset.card_biUnion hdisj]
  -- split the labels by their sizes
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Frozen.labelsWith a)
    (f := fun c => (cls L c).card) (p := fun c => c.card = 2)
  have h2 : (Frozen.labelsWith a).filter (fun c => c.card = 2) = univ.filter (fun c => c.card = 2 ∧ a ∈ c) := by
    ext c
    simp only [Frozen.labelsWith, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, hmem⟩, h2⟩
      exact ⟨h2, hmem⟩
    · rintro ⟨h2, hmem⟩
      exact ⟨⟨by omega, hmem⟩, h2⟩
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    (s := (Frozen.labelsWith a).filter (fun c => ¬ c.card = 2)) (f := fun c => (cls L c).card)
    (p := fun c => c.card = 3)
  have h3f : ((Frozen.labelsWith a).filter (fun c => ¬ c.card = 2)).filter (fun c => c.card = 3) =
      Frozen.triplesWith a := by
    ext c
    simp only [Frozen.labelsWith, Frozen.triplesWith, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨h2, hmem⟩, hne⟩, h3⟩
      exact ⟨h3, hmem⟩
    · rintro ⟨h3, hmem⟩
      exact ⟨⟨⟨by omega, hmem⟩, by omega⟩, h3⟩
  have hzero : ∀ c ∈ (Frozen.labelsWith a).filter (fun c => ¬ c.card = 2) |>.filter (fun c => ¬ c.card = 3),
      (cls L c).card = 0 := by
    intro c hc
    rw [Finset.card_eq_zero]
    refine Frozen.cls_big L h3 ?_
    simp only [Frozen.labelsWith, mem_filter, mem_univ, true_and] at hc
    omega
  rw [← hsplit, h2, ← hsplit2, h3f, Finset.sum_eq_zero hzero, add_zero, add_right_cancel_iff]
  -- the labels with two marks: one class per other mark
  have hne : ∀ b ∈ univ.erase a, b ≠ a := fun b hb => (mem_erase.mp hb).1
  have hinto : ∀ b ∈ univ.erase a, ({a, b} : Finset (Fin 6)) ∈ (univ : Finset (Finset (Fin 6))).filter (fun c => c.card = 2 ∧ a ∈ c) := by
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _, Finset.card_eq_two.mpr ⟨a, b, by
      have := hne b hb
      omega, by simp⟩, by simp⟩
  have hinj : ∀ b₁ ∈ univ.erase a, ∀ b₂ ∈ univ.erase a,
      ({a, b₁} : Finset (Fin 6)) = {a, b₂} → b₁ = b₂ := by
    intro b₁ hb₁ b₂ hb₂ h
    have ha : b₁ ∈ ({a, b₁} : Finset (Fin 6)) := by simp
    rw [h] at ha
    rcases mem_insert.mp ha with e | e
    · exact absurd e (hne b₁ hb₁)
    · exact mem_singleton.mp e
  have hsurj : ∀ c ∈ (univ : Finset (Finset (Fin 6))).filter (fun c => c.card = 2 ∧ a ∈ c),
      c ∈ (fun b : Fin 6 => ({a, b} : Finset (Fin 6))) '' (univ.erase a) := by
    intro c hc
    have hc' := mem_filter.mp hc
    obtain ⟨h2, hmem⟩ := hc'.2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    rcases mem_insert.mp hmem with rfl | h'
    · exact ⟨y, mem_erase.mpr ⟨by omega, mem_univ y⟩, rfl⟩
    · obtain ⟨rfl⟩ := mem_singleton.mp h'
      exact ⟨x, mem_erase.mpr ⟨by omega, mem_univ x⟩, Finset.pair_comm a x⟩
  have hfeq : ∀ b ∈ univ.erase a, Frozen.mult L a b = (cls L {a, b}).card := by
    intro b hb
    have hab : a ≠ b := (hne b hb).symm
    simp only [Frozen.mult, hab, ite_false]
  rw [← Finset.sum_erase_add (univ : Finset (Fin 6)) (mem_univ a) (f := Frozen.mult L a), Frozen.mult_diag, add_zero,
    Finset.sum_nbij (f := Frozen.mult L a) (g := fun c : Finset (Fin 6) => (cls L c).card)
      (fun b : Fin 6 => ({a, b} : Finset (Fin 6))) hinto
      (fun b₁ hb₁ b₂ hb₂ h => hinj b₁ hb₁ b₂ hb₂ h) (fun c hc => hsurj c hc) (fun b hb => hfeq b hb)]

end Erdos151
