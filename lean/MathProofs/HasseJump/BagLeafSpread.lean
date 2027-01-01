import MathProofs.HasseJump.BagLeafClip
import MathProofs.HasseJump.BagGuideGrow

/-! # Components forced towards a child

Compute the components by bounded growth in the induced graph. A set
closed off a bag contains every component it meets after deleting the
bag. At a parent this determines the smallest child union containing
the requested seeds and passing the child edge test.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B D F N P : Area n}
  {s : Target n} {x : Fin n}

def spread (G : Fin n → Fin n → Bool) (U B N : Area n) : Area n :=
  (N \ B).biUnion fun z => growFrom (induced G U) B z n

def forced (G : Fin n → Fin n → Bool) (U B N : Area n) : Area n :=
  B ∪ spread G U B N

theorem mem_spread : x ∈ spread G U B N ↔
    ∃ z ∈ N \ B, x ∈ sideOf (induced G U) univ B z := by
  rw [spread,mem_biUnion]
  constructor
  · rintro ⟨z,m,h⟩
    rw [growFrom_eq_sideOf (mem_sdiff.mp m).2] at h
    exact ⟨z,m,h⟩
  rintro ⟨z,m,h⟩
  exact ⟨z,m,by rw [growFrom_eq_sideOf (mem_sdiff.mp m).2]; exact h⟩

theorem seeds_forced : N ⊆ forced G U B N := by
  intro z hz
  by_cases m : z ∈ B
  · exact mem_union_left _ m
  exact mem_union_right _ (mem_spread.mpr ⟨z,mem_sdiff.mpr ⟨hz,m⟩,mem_sideOf_self m⟩)

theorem ClosedAt.spread_subset (h : ClosedAt G U B F) (seed : N ⊆ F) :
    spread G U B N ⊆ F := by
  have guards : Select.Guards (induced G U) F B := by
    intro x hx y hy e
    by_cases m : x ∈ B
    · exact .inl m
    exact (hy (h x (mem_sdiff.mpr ⟨hx,m⟩) y e)).elim
  intro v hv
  obtain ⟨z,m,hit⟩ := mem_spread.mp hv
  obtain ⟨hz,off⟩ := mem_sdiff.mp m
  exact Guide.Guards.confine guards (seed hz) off hit

theorem forced_closed (sym : ∀ x y, G x y = G y x) :
    ClosedAt G U B (forced G U B N) := by
  intro x hx y e
  by_cases hy : y ∈ B
  · exact mem_union_left _ hy
  obtain ⟨m,off⟩ := mem_sdiff.mp hx
  obtain ⟨z,mz,hit⟩ := mem_spread.mp ((mem_union.mp m).resolve_left off)
  exact mem_union_right _ (mem_spread.mpr ⟨z,mz,sideOf_edge (induced_sym sym) e hit hy
    ⟨z,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp mz).2⟩,rfl⟩⟩)

theorem ClosedAt.remainder (sym : ∀ x y, G x y = G y x)
    (whole : ClosedAt G U B F) (part : ClosedAt G U B D) :
    ClosedAt G U B (B ∪ (F \ D)) := by
  intro x hx y e
  by_cases hy : y ∈ B
  · exact mem_union_left _ hy
  obtain ⟨m,off⟩ := mem_sdiff.mp hx
  obtain ⟨xf,xd⟩ := mem_sdiff.mp ((mem_union.mp m).resolve_left off)
  refine mem_union_right _ (mem_sdiff.mpr ⟨whole x (mem_sdiff.mpr ⟨xf,off⟩) y e,?_⟩)
  intro yd
  exact xd (part y (mem_sdiff.mpr ⟨yd,hy⟩) x (by rw [induced_sym sym y x]; exact e))

/-- Among the names in the parent bag, keep just those already in D. -/
def toward (G : Fin n → Fin n → Bool) (U P D : Area n) : Area n :=
  D ∪ spread G U P D

theorem ClosedAt.toward (sym : ∀ x y, G x y = G y x)
    (h : ClosedAt G U P F) (sub : D ⊆ F) (lift : P ∩ F ⊆ D) :
    Leaf.toward G U P D ⊆ F ∧ ClosedAt G U P (Leaf.toward G U P D) := by
  have inside : Leaf.toward G U P D ⊆ F := union_subset sub (h.spread_subset sub)
  refine ⟨inside,?_⟩
  intro x hx y e
  obtain ⟨m,off⟩ := mem_sdiff.mp hx
  by_cases yp : y ∈ P
  · have yf := h x (mem_sdiff.mpr ⟨inside m,off⟩) y e
    exact mem_union_left _ (lift (mem_inter.mpr ⟨yp,yf⟩))
  have xf : x ∈ forced G U P D := by
    rcases mem_union.mp m with d | hit
    · exact seeds_forced d
    exact mem_union_right _ hit
  have yf := forced_closed (U := U) (B := P) (N := D) sym x (mem_sdiff.mpr ⟨xf,off⟩) y e
  exact mem_union_right _ ((mem_union.mp yf).resolve_left yp)

/-- Keep the child root and every boundary occurrence. Spread the kept
names off the parent before restricting the child witness. -/
theorem clip_child (sym : ∀ x y, G x y = G y x)
    (m : (B,F) ∈ targetRows G U A k s) (pass : allows G U P (B,F) = true)
    (root : B ⊆ D) (sub : D ⊆ F) (keep : F ∩ A ⊆ D) :
    (B,toward G U P D) ∈ targetRows G U A k s ∧
      allows G U P (B,toward G U P D) = true ∧ toward G U P D ⊆ F := by
  rw [allows,decide_eq_true_eq] at pass
  have up : P ∩ F ⊆ B := pass.1
  have closed : ClosedAt G U P F := by
    intro x hx y e
    obtain ⟨_,hy,edge⟩ := induced_iff.mp e
    exact pass.2 x hx y hy edge
  obtain ⟨inside,stay⟩ := closed.toward sym sub (up.trans root)
  have lift : P ∩ toward G U P D ⊆ B := (inter_subset_inter subset_rfl inside).trans up
  refine ⟨clip_target sym m (root.trans subset_union_left) inside
    (keep.trans subset_union_left) ?_,?_,inside⟩
  · intro x hx y e
    obtain ⟨hit,off⟩ := mem_sdiff.mp hx
    exact stay x (mem_sdiff.mpr ⟨hit,fun p => off (lift (mem_inter.mpr ⟨p,hit⟩))⟩) y e
  rw [allows,decide_eq_true_eq]
  refine ⟨lift,?_⟩
  intro x hx y hy e
  obtain ⟨g,_,v,eq⟩ := (mem_fullRows sym).mp m
  have all : F ⊆ U := (Prod.mk.inj eq).2.le.trans v.1
  exact stay x hx y (induced_iff.mpr ⟨all (inside (mem_sdiff.mp hx).1),hy,e⟩)

end HasseJump.Frontier.Detour.Leaf
