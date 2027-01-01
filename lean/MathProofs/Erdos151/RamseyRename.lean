import MathProofs.Erdos151.RamseyClassSound

/-! Renaming the marks. Applying a permutation of the marks to every
label changes no condition of the frozen test: degrees, disjointness,
rows, classes and the lifted sets are all preserved. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Images under an injection are disjoint exactly when the sets are. -/
theorem disjoint_image_iff {α : Type*} [DecidableEq α] {f : V → α} (hf : Function.Injective f)
    (s t : Finset V) : Disjoint (s.image f) (t.image f) ↔ Disjoint s t := by
  constructor
  · intro h
    refine disjoint_left.mpr fun a ha hb => ?_
    exact disjoint_left.mp h (mem_image.mpr ⟨a, ha, rfl⟩) (mem_image.mpr ⟨a, hb, rfl⟩)
  · intro h
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, e'⟩ := mem_image.mp hy
    rw [hf e'] at hb
    exact disjoint_left.mp h ha hb

/-- An image under a permutation is its own image under the inverse. -/
theorem image_symm_image (σ : V ≃ V) (s : Finset V) : (s.image σ).image σ.symm = s := by
  ext b
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, e⟩
    obtain ⟨a, ha, e'⟩ := Finset.mem_image.mp hc
    rw [← e, ← e', Equiv.symm_apply_apply]
    exact ha
  · intro hb
    exact ⟨σ b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, Equiv.symm_apply_apply σ b⟩

/-- Membership in a renamed set. -/
theorem mem_image_equiv (σ : V ≃ V) {s : Finset V} {a : V} : a ∈ s.image σ ↔ σ.symm a ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, e⟩
    rw [← e, Equiv.symm_apply_apply]
    exact hb
  · intro hb
    exact ⟨σ.symm a, hb, σ.apply_symm_apply a⟩

/-- A renamed set is the image of its inverse renaming. -/
theorem image_eq_iff (σ : V ≃ V) {s c : Finset V} : s.image σ = c ↔ s = c.image σ.symm := by
  constructor
  · intro h
    calc s = (s.image σ).image σ.symm := (image_symm_image σ s).symm
      _ = c.image σ.symm := by rw [h]
  · intro h
    rw [h]
    show (c.image σ.symm).image σ.symm.symm = c
    exact image_symm_image _ _

/-- A renamed set is a singleton of a mark at one renamed mark. -/
theorem image_eq_singleton_iff (σ : V ≃ V) {s : Finset V} {a : V} :
    s.image σ = {a} ↔ s = {σ.symm a} := by
  rw [image_eq_iff σ]
  simp only [Finset.image_singleton]

/-- Inclusion of a renamed set. -/
theorem image_subset_equiv (σ : V ≃ V) {s K : Finset V} :
    s.image σ ⊆ K ↔ s ⊆ K.image σ.symm := by
  constructor
  · intro h b hb
    have h1 : σ b ∈ K := Finset.image_subset_iff.mp h b hb
    rw [mem_image_equiv σ.symm, Equiv.symm_symm]
    exact h1
  · intro h
    rw [Finset.image_subset_iff]
    intro b hb
    have h1 : b ∈ K.image σ.symm := Finset.subset_iff.mp h hb
    rw [mem_image_equiv σ.symm, Equiv.symm_symm] at h1
    exact h1

/-- The conditions of the frozen test. -/
def LayerCond (k lo r eMin eMax : ℕ) (X : Fin q → Finset (Fin q)) (L : Fin q → Finset (Fin d))
    (full : Bool) : Prop :=
  (∀ i, i ∉ X i ∧ (full = true → 0 < (L i).card) ∧ lo ≤ (X i).card + (L i).card ∧
    (X i).card + (L i).card ≤ k ∧ q ≤ (X i).card + r) ∧
  (∀ i j, j ∈ X i → i ∈ X j ∧ Disjoint (X i) (X j) ∧ Disjoint (L i) (L j)) ∧
  (∀ i j, i ≠ j → j ∉ X i → ¬Disjoint (X i) (X j) ∨ ¬Disjoint (L i) (L j)) ∧
  (∀ i j, j ∉ L i → ∃ z ∈ X i, j ∈ L z) ∧
  (∀ j, lo ≤ (univ.filter fun i => j ∈ L i).card + 1 ∧
    (univ.filter fun i => j ∈ L i).card + 1 ≤ k) ∧
  (full = true → 2 * (q + d + 1) + d * d ≤ (∑ i, (L i).card) + d + d * (k + 2) + 2) ∧
  (2 * eMin ≤ ∑ i, (X i).card) ∧ (∑ i, (X i).card) ≤ 2 * eMax ∧
  (∀ I : Finset (Fin q), (∀ i ∈ I, Disjoint I (X i)) → I.card < k ∧ I.card + d ≤ k + (I.biUnion L).card)

set_option synthInstance.maxSize 2048 in
/-- The frozen test is its conditions. -/
theorem layerTest_iff {q d k lo r eMin eMax : ℕ} {X : Fin q → Finset (Fin q)}
    {L : Fin q → Finset (Fin d)} {full : Bool} :
    layerTest k lo r eMin eMax X L full = true ↔ LayerCond k lo r eMin eMax X L full := by
  unfold layerTest LayerCond
  rw [decide_eq_true_eq]

/-- Renaming the labels of a labeling. -/
def Frozen.relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6) :
    Fin 34 → Finset (Fin 6) := fun x => (L x).image σ

theorem Frozen.mem_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6) {x : Fin 34}
    {a : Fin 6} : a ∈ relabel L σ x ↔ σ.symm a ∈ L x := mem_image_equiv σ

theorem Frozen.card_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6) (x : Fin 34) :
    ((relabel L σ x).card) = (L x).card := card_image_of_injective _ σ.injective

/-- The classes of a renamed labeling. -/
theorem Frozen.cls_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6)
    (c : Finset (Fin 6)) : cls (relabel L σ) c = cls L (c.image σ.symm) := by
  ext x
  simp only [mem_cls]
  exact image_eq_iff σ

/-- Renaming twice renames once by the composition. -/
theorem Frozen.relabel_comp (L : Fin 34 → Finset (Fin 6)) (σ τ : Fin 6 ≃ Fin 6) :
    relabel (relabel L σ) τ = relabel L (σ.trans τ) := by
  funext x
  simp only [relabel, Finset.image_image]
  rfl

theorem Frozen.blank_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6) :
    blank (relabel L σ) = blank L := by
  ext x
  simp only [blank, mem_filter, mem_univ, true_and, card_relabel]

theorem Frozen.group_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6) (a : Fin 6) :
    group (relabel L σ) a = group L (σ.symm a) := by
  unfold group
  apply Finset.filter_congr
  intro x _
  exact image_eq_singleton_iff σ

theorem Frozen.twice_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6) :
    twice (relabel L σ) = twice L := by
  ext x
  simp only [twice, mem_filter, mem_univ, true_and, card_relabel]

theorem Frozen.once_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6) :
    once (relabel L σ) = once L := by
  unfold once
  ext x
  simp only [mem_biUnion]
  constructor
  · rintro ⟨a, _, hx⟩
    rw [group_relabel L σ a] at hx
    exact ⟨σ.symm a, mem_univ _, hx⟩
  · rintro ⟨b, _, hx⟩
    refine ⟨σ b, mem_univ _, ?_⟩
    rw [group_relabel L σ (σ b), Equiv.symm_apply_apply]
    exact hx

theorem Frozen.row_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6) (a : Fin 6) :
    row (relabel L σ) a = row L (σ.symm a) := by
  unfold row
  apply Finset.filter_congr
  intro x _
  exact mem_relabel L σ

theorem Frozen.inside_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6)
    (K : Finset (Fin 6)) : inside (relabel L σ) K = inside L (K.image σ.symm) := by
  unfold inside
  apply Finset.filter_congr
  intro x _
  exact image_subset_equiv σ

/-- The sum of the label sizes is unchanged. -/
theorem Frozen.sum_card_relabel (L : Fin 34 → Finset (Fin 6)) (σ : Fin 6 ≃ Fin 6) :
    ∑ x, (relabel L σ x).card = ∑ x, (L x).card :=
  Finset.sum_congr rfl fun x _ => card_relabel L σ x

/-- The frozen test holds after a renaming. -/
theorem Frozen.layerTest_relabel {q d k lo r eMin eMax : ℕ} {X : Fin q → Finset (Fin q)}
    (L : Fin q → Finset (Fin d)) (full : Bool) (σ : Fin d ≃ Fin d) :
    layerTest k lo r eMin eMax X L full = true →
      layerTest k lo r eMin eMax X (fun x => (L x).image σ) full = true := by
  intro h
  rw [layerTest_iff] at h
  rw [layerTest_iff]
  obtain ⟨deg, edge, pair, cross, low, mass, edges, bound, cap⟩ := h
  have hi : Function.Injective σ := σ.injective
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hf => by rw [Finset.sum_congr rfl fun i _ => card_image_of_injective _ hi]; exact mass hf, edges, bound, ?_⟩
  · intro i
    obtain ⟨h1, h2, h3, h4, h5⟩ := deg i
    refine ⟨h1, fun hf => by rw [card_image_of_injective _ hi]; exact h2 hf, ?_, ?_, h5⟩
    · rw [card_image_of_injective _ hi]
      exact h3
    · rw [card_image_of_injective _ hi]
      exact h4
  · intro i j e
    obtain ⟨h1, h2, h3⟩ := edge i j e
    exact ⟨h1, h2, (disjoint_image_iff hi _ _).mpr h3⟩
  · intro i j hne hn
    rcases pair i j hne hn with h | h
    · exact Or.inl h
    · exact Or.inr fun hd => h ((disjoint_image_iff hi _ _).mp hd)
  · intro i j h
    have h' : σ.symm j ∉ L i := fun m => h (mem_image_equiv σ |>.mpr m)
    obtain ⟨z, hz, hm⟩ := cross i (σ.symm j) h'
    exact ⟨z, hz, mem_image_equiv σ |>.mpr hm⟩
  · intro j
    have e : (univ.filter fun i => j ∈ (L i).image σ) = univ.filter fun i => σ.symm j ∈ L i := by
      apply Finset.filter_congr
      intro i _
      exact mem_image_equiv σ
    obtain ⟨h1, h2⟩ := low (σ.symm j)
    rw [e]
    exact ⟨h1, h2⟩
  · intro I hI
    obtain ⟨h1, h2⟩ := cap I hI
    refine ⟨h1, ?_⟩
    have e : (I.biUnion fun x => (L x).image σ) = (I.biUnion L).image σ :=
      (Finset.biUnion_image (s := I) (t := L) (f := σ)).symm
    rw [e, card_image_of_injective _ hi]
    exact h2

/-- The layer conditions hold after a renaming. -/
theorem Frozen.Rows_relabel {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (σ : Fin 6 ≃ Fin 6) (h : Rows A L) : Rows A (relabel L σ) := by
  refine ⟨h.thin, ?_, ?_, ?_⟩
  · intro x y e
    exact (disjoint_image_iff σ.injective _ _).mpr (h.apart x y e)
  · intro x
    rw [card_relabel]
    exact h.degree x
  · intro I i
    have e : I.biUnion (relabel L σ) = (I.biUnion L).image σ :=
      (Finset.biUnion_image (s := I) (t := L) (f := σ)).symm
    rw [e, card_image_of_injective _ σ.injective]
    exact h.marks I i

theorem Frozen.covers_relabel {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (σ : Fin 6 ≃ Fin 6) (h : CoversBlanks A L) : CoversBlanks A (relabel L σ) := by
  intro a x m
  rw [blank_relabel] at m
  obtain ⟨y, hy⟩ := h (σ.symm a) x m
  refine ⟨y, ?_⟩
  rw [← row_relabel L σ a] at hy
  exact hy

theorem Frozen.sees_relabel (σ : Fin 6 ≃ Fin 6) (h : SeesRows A L) : SeesRows A (relabel L σ) := by
  intro x i hi
  rw [mem_relabel] at hi
  obtain ⟨y, hy⟩ := h x (σ.symm i) hi
  refine ⟨y, ?_⟩
  rw [← row_relabel L σ i] at hy
  exact hy

/-- Any two distinct marks have a renaming that moves them to the
marks 0 and 1. -/
theorem Frozen.relabel_four (u v : Fin 6) (huv : u ≠ v) :
    ∃ σ : Fin 6 ≃ Fin 6, σ u = 0 ∧ σ v = 1 := by
  refine ⟨(Equiv.swap u 0).trans (Equiv.swap (Equiv.swap u 0 v) 1), ?_, ?_⟩
  · have hw : Equiv.swap u 0 v ≠ 0 := by
      by_cases v0 : v = 0
      · subst v0
        rw [Equiv.swap_apply_right]
        exact huv
      · rw [Equiv.swap_apply_of_ne_of_ne (by intro e; exact huv e.symm) v0]
        exact v0
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hw) (by decide : (0 : Fin 6) ≠ 1)
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]

end Erdos151
