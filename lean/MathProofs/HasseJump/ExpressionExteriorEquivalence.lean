import MathProofs.HasseJump.ExpressionExteriorFPT

/-! # Reducing fixed-parameter discovery to finding one permutation

The bound g may be the identity. The same g works in all three
formulations. For the cut condition there is a factor two in one
direction only, and positive palettes are required even on empty orders.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax
open Profiles (width target)
open Cuts.Numeric (Masks)

variable (M : CostModel) (d : Bool) (A : Poset → Prop) (g : ℕ → ℕ)

def Tapes := ∃ w : Poset → Source, Fast M d A w ∧
  ∀ p, A p → ∃ k ≤ g (width d p), ∃ t : Term (Fin p.code.N) (Fin k),
    t.Presents d (target d p) ∧ w p = source t

def Orders := ∃ xs : Poset → List ℕ, Fast M d A xs ∧
  ∀ p, A p → (xs p).Perm (List.range p.code.N) ∧
    AdmitsOn d p (intervals p.code.N (xs p)) (g (width d p))

def Guides := ∃ D : Poset → Masks, Fast M d A D ∧ Usable d A g D

def Layouts := ∃ D : Poset → Masks, Fast M d A D ∧
  ∀ p, A p → ∃ b ≤ g (width d p), Supports d p (D p) b

variable {M d A g}

theorem Tapes.orders (h : Tapes M d A g) : Orders M d A g := by
  obtain ⟨w,gen,good⟩ := h
  have get : PTS M fun s : Source => Coded.leaves s.2.2 := PTS.snd.snd'.comp pts_leaves
  refine ⟨_,gen.post get,fun p hp => ?_⟩
  obtain ⟨k,le,t,pres,eq⟩ := good p hp
  rw [eq]
  exact ⟨leaf_perm pres,(own_order pres).mono le⟩

theorem Orders.guides (h : Orders M d A g) : Guides M d A g := by
  obtain ⟨xs,gen,ok⟩ := h
  exact ⟨_,gen.intervals,fun p hp => (ok p hp).2⟩

theorem Guides.tapes (h : Guides M d A g) : Tapes M d A g := by
  obtain ⟨D,gen,ok⟩ := h
  refine ⟨_,gen.synthesize ok,fun p hp => ?_⟩
  obtain ⟨_,le,_,t,pres,_,e,_⟩ := spec (q := request D p) (ok p hp)
  exact ⟨_,le,t,pres,e⟩

theorem orders_iff : Orders M d A g ↔ Tapes M d A g :=
  ⟨fun h => h.guides.tapes,Tapes.orders⟩

theorem guides_iff : Guides M d A g ↔ Tapes M d A g :=
  ⟨Guides.tapes,fun h => h.orders.guides⟩

theorem exact_discovery : Tapes M d A id ↔ ∃ xs : Poset → List ℕ, Fast M d A xs ∧
    ∀ p, A p → (xs p).Perm (List.range p.code.N) ∧
      AdmitsOn d p (intervals p.code.N (xs p)) (width d p) := orders_iff.symm

theorem Tapes.layouts (h : Tapes M d A g) : Layouts M d A (fun k => g k + g k) := by
  obtain ⟨D,gen,ok⟩ := h.orders.guides
  exact ⟨D,gen,fun p hp => ⟨_,min_le_left _ _,(ok p hp).layout⟩⟩

theorem Layouts.tapes (h : Layouts M d A g) : Tapes M d A (fun k => max 1 (g k)) := by
  obtain ⟨D,gen,ok⟩ := h
  apply Guides.tapes
  refine ⟨D,gen,fun p hp => ?_⟩
  obtain ⟨b,le,s⟩ := ok p hp
  exact s.admits (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (le.trans (le_max_right _ _))

theorem approximate_discovery : (∃ f, Tapes M d A f) ↔ ∃ f, Layouts M d A f := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,h.layouts⟩
  · rintro ⟨f,h⟩
    exact ⟨_,h.tapes⟩

end HasseJump.Clique.Search.Exterior
