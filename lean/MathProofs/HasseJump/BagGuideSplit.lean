import MathProofs.HasseJump.BagGuideFirst

/-! # Vertex cuts as shores of the split graph

A source shore has input copies I and output copies O. A cut of capacity at
most t cannot cut a source arc, a sink arc, a graph arc or a protected split
arc, all of capacity t+1. Its capacity is then exactly the number of names
whose input belongs to I but whose output is outside O. This formulation
does not require O to be a subset of I.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour Select

variable {n : ℕ} {G : Fin n → Fin n → Bool} {W U Z A X I O : Area n} {t : ℕ}

/-- The high-capacity constraints and the remaining unit capacity budget. -/
def Shore (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) (Z A I O : Area n) :=
  I ⊆ U \ Z ∧ O ⊆ U \ Z ∧ A ⊆ I ∧ Disjoint (W \ (Z ∪ A)) O ∧
  (∀ x ∈ O, ∀ y ∈ U \ Z, G x y = true → y ∈ I) ∧
  Disjoint W (I \ O) ∧ (I \ O).card ≤ t - Z.card

theorem Shore.cut (h : Shore G U W t Z A I O) (q : (Z, A) ∈ queries W t) :
    Cuts G U W t Z A (I \ O) := by
  obtain ⟨si, _, ai, bo, arcs, off, cap⟩ := h
  obtain ⟨⟨_, ha⟩, _⟩ := mem_queries.mp q
  have guard : Guards (induced G U) O (Z ∪ (I \ O)) := by
    intro x hx y hy e
    right
    by_cases yz : y ∈ Z
    · exact mem_union_left _ yz
    obtain ⟨_, yu, edge⟩ := induced_iff.mp e
    exact mem_union_right _ (mem_sdiff.mpr ⟨arcs x hx y (mem_sdiff.mpr ⟨yu, yz⟩) edge, hy⟩)
  refine ⟨fun _ m => mem_sdiff.mpr ⟨(mem_sdiff.mp (si (mem_sdiff.mp m).1)).1,
    disjoint_right.mp off m⟩, cap, ?_⟩
  intro a ma b mb
  have aoff := disjoint_left.mp off (mem_sdiff.mp (ha ma)).1
  have ao : a ∈ O := by
    by_contra fail
    exact aoff (mem_sdiff.mpr ⟨ai ma, fail⟩)
  exact Guards.separate guard ao (disjoint_left.mp bo mb)
    (fun m => (mem_union.mp m).elim (mem_sdiff.mp (ha ma)).2 aoff)
    (fun m => (mem_union.mp m).elim (fun h => (mem_sdiff.mp mb).2 (mem_union_left _ h))
      (disjoint_left.mp off (mem_sdiff.mp mb).1))

/-- Use reachable outputs and put precisely the additional cut on the input side. -/
theorem Cuts.shore (cut : Cuts G U W t Z A X) (q : (Z, A) ∈ queries W t) (sub : W ⊆ U) :
    ∃ I O, Shore G U W t Z A I O ∧ I \ O = X := by
  obtain ⟨free, cap, sep⟩ := cut
  obtain ⟨⟨hz, ha⟩, _⟩ := mem_queries.mp q
  let O := A.biUnion fun a => sideOf (induced G U) univ (Z ∪ X) a
  have aux : ∀ x ∈ O, x ∈ U ∧ x ∉ Z ∪ X := by
    intro x m
    obtain ⟨a, ma, mx⟩ := mem_biUnion.mp m
    exact ⟨sideOf_induced_subset (sub (mem_sdiff.mp (ha ma)).1) mx,
      (mem_sdiff.mp (Detour.mem_sideOf.mp mx).1).2⟩
  have sx : X ⊆ U \ Z := fun _ m => mem_sdiff.mpr ⟨(mem_sdiff.mp (free m)).1,
    fun h => (mem_sdiff.mp (free m)).2 (hz h)⟩
  have so : O ⊆ U \ Z := fun _ m => mem_sdiff.mpr ⟨(aux _ m).1,
    fun h => (aux _ m).2 (mem_union_left _ h)⟩
  have eq : (O ∪ X) \ O = X := by
    ext x
    have h : x ∈ O → x ∉ X := fun m k => (aux x m).2 (mem_union_right _ k)
    simp only [mem_sdiff, mem_union]
    tauto
  refine ⟨O ∪ X, O, ⟨union_subset so sx, so, ?_, ?_, ?_, ?_, ?_⟩, eq⟩
  · intro a ma
    refine mem_union_left _ (mem_biUnion.mpr ⟨a, ma, ?_⟩)
    have off : a ∉ Z ∪ X := fun m => (mem_union.mp m).elim (mem_sdiff.mp (ha ma)).2
      (fun h => (mem_sdiff.mp (free h)).2 (mem_sdiff.mp (ha ma)).1)
    exact Detour.mem_sideOf.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, off⟩, .inl rfl⟩
  · refine disjoint_left.mpr fun b mb m => ?_
    obtain ⟨a, ma, h⟩ := mem_biUnion.mp m
    rcases (Detour.mem_sideOf.mp h).2 with e | link
    · exact (mem_sdiff.mp mb).2 (mem_union_right _ (e.symm ▸ ma))
    exact sep a ma b mb link
  · intro x hx y hy e
    by_cases hit : y ∈ X
    · exact mem_union_right _ hit
    have edge : induced G U x y = true :=
      induced_iff.mpr ⟨(aux x hx).1, (mem_sdiff.mp hy).1, e⟩
    obtain ⟨a, ma, m⟩ := mem_biUnion.mp hx
    refine mem_union_left _ (mem_biUnion.mpr ⟨a, ma, Detour.mem_sideOf.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _, fun k => (mem_union.mp k).elim (mem_sdiff.mp hy).2 hit⟩,
        .inr ?_⟩⟩)
    obtain ⟨allowed, eq' | link⟩ := Detour.mem_sideOf.mp m
    · subst x
      exact Link.edge edge
    exact link.trans (Link.edge edge) allowed
  · rw [eq]
    exact disjoint_right.mpr fun _ m => (mem_sdiff.mp (free m)).2
  rwa [eq]

theorem first_iff_shore (sub : W ⊆ U) : First (induced G U) W t ↔
    ∃ c ∈ queries W t, ∃ I O, Shore G U W t c.1 c.2 I O := by
  constructor
  · intro f
    obtain ⟨⟨Z,A⟩, q, X, cut⟩ := f.normal
    obtain ⟨I,O,h,_⟩ := Cuts.shore cut q sub
    exact ⟨_, q, I, O, h⟩
  rintro ⟨⟨Z,A⟩, q, I, O, h⟩
  exact Cuts.first q (Shore.cut h q)

end HasseJump.Frontier.Detour.Guide
