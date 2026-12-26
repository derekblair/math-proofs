import MathProofs.HasseJump.DagProfile
import MathProofs.HasseJump.DagBanks
import Mathlib.Data.Fintype.Powerset

/-! # A whole child class takes one parent name

Inside the child, push both sets of colours along the base colour map.
On newly encountered vertices use agreement of outside comparisons.
This also handles recolouring without any increase in the support.
-/

namespace HasseJump.Clique.Dag
open HasseTreedepth Term Finset

abbrev Label (K : Type) := Bank (Profile K)

def width (k : ℕ) := 3 * k * 4^k

theorem label_card (K : Type) [Fintype K] : Fintype.card (Label K) = width (Fintype.card K) := by
  simp only [Label,Bank,Profile,Fintype.card_prod,Fintype.card_finset,Fintype.card_option,
    Fintype.card_bool,width]
  rw [← mul_pow]
  ring

variable {V K : Type} [DecidableEq V] [DecidableEq K] {t u : Term V K}

private theorem grow_image (sub : t.verts ⊆ u.verts)
    {f : K → K} (colors : ∀ x ∈ t.verts, u.color x = f (t.color x))
    {P Q : V → Prop} [DecidablePred P] [DecidablePred Q]
    (inside : (t.verts.filter P).image t.color = (t.verts.filter Q).image t.color)
    (ext : ∀ z ∉ t.verts, P z → Q z) :
    (u.verts.filter P).image u.color ⊆ (u.verts.filter Q).image u.color := by
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨hu,hp⟩ := mem_filter.mp hz
  by_cases h : z ∈ t.verts
  · have hit : t.color z ∈ (t.verts.filter Q).image t.color := by
      rw [← inside]
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨h,hp⟩,rfl⟩
    obtain ⟨a,ha,e⟩ := mem_image.mp hit
    obtain ⟨ha,hq⟩ := mem_filter.mp ha
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨sub ha,hq⟩,by rw [colors a ha,colors z h,e]⟩
  · exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hu,ext z h hp⟩,rfl⟩

variable {lt : V → V → Prop} [DecidableRel lt] {D : V → V → Prop}

theorem stable [IsStrictOrder V lt]
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) (tw : t.Twins D)
    (sub : t.verts ⊆ u.verts) {f : K → K}
    (colors : ∀ x ∈ t.verts, u.color x = f (t.color x))
    {x y : V} (hx : x ∈ t.verts) (hy : y ∈ t.verts) (e : profile lt t x = profile lt t y) :
    profile lt u x = profile lt u y := by
  have agree := fun z hz => (outside reach tw hx hy e (z := z) hz).1
  obtain ⟨base,up,down⟩ := profile_eq.mp e
  apply profile_eq.mpr
  refine ⟨by rw [colors x hx,colors y hy,base],?_,?_⟩
  · exact Subset.antisymm
      (grow_image sub colors up (fun z h => (agree z h).1.mp))
      (grow_image sub colors up.symm (fun z h => (agree z h).1.mpr))
  · exact Subset.antisymm
      (grow_image sub colors down (fun z h => (agree z h).2.mp))
      (grow_image sub colors down.symm (fun z h => (agree z h).2.mpr))

/-- The converted fragment has the covers induced by the cut,
including any supplied only later in the original syntax. -/
structure Compiled (lt : V → V → Prop) [DecidableRel lt] (t : Term V K) (s : Bool)
    (w : Term V (Label K)) : Prop where
  valid : w.Valid
  support : w.verts = t.verts
  colors : ∀ x ∈ t.verts, w.color x = (some s,profile lt t x)
  arcs : ∀ x ∈ t.verts, ∀ y ∈ t.verts, w.edge true x y ↔ Covers lt x y

/-- The edges are finished. The old names still need to be routed. -/
structure Pending (lt : V → V → Prop) [DecidableRel lt] (t : Term V K)
    (w : Term V (Label K)) : Prop where
  valid : w.Valid
  support : w.verts = t.verts
  live : ∀ x ∈ t.verts, (w.color x).1 ≠ none
  same : ∀ x ∈ t.verts, ∀ y ∈ t.verts, w.color x = w.color y → profile lt t x = profile lt t y
  arcs : ∀ x ∈ t.verts, ∀ y ∈ t.verts, w.edge true x y ↔ Covers lt x y

def assign (xs : List V) (lt : V → V → Prop) [DecidableRel lt] (t : Term V K) (s : Bool)
    (w : Term V (Label K)) :=
  route xs (lookup xs w (profile lt t)) s w

variable {w : Term V (Label K)} {s : Bool} {xs : List V}

theorem Pending.assign_spec (h : Pending lt t w) (all : ∀ x, x ∈ xs) (side : Bool) :
    Compiled lt t side (assign xs lt t side w) := by
  have step := route_spec all (lookup xs w (profile lt t)) side h.valid
  refine ⟨step.valid,step.support.trans h.support,?_,fun x hx y hy =>
    (step.arcs x y).trans (h.arcs x hx y hy)⟩
  intro x hx
  exact route_color (name := profile lt t) all side h.valid (by rw [h.support]; exact h.same)
    (by rw [h.support]; exact hx) (h.live x hx)

theorem Compiled.paint_pending [IsStrictOrder V lt] (h : Compiled lt t s w)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (tw : t.Twins D) (i j : K) : Pending lt (.paint i j t) w := by
  refine ⟨h.valid,h.support,?_,?_,h.arcs⟩
  · intro x hx
    rw [h.colors x hx]
    exact Option.some_ne_none _
  · intro x hx y hy e
    rw [h.colors x hx,h.colors y hy] at e
    exact stable (u := .paint i j t) (f := recode i j) reach tw (fun _ h => h)
      (fun _ _ => rfl) hx hy (congrArg Prod.snd e)

end HasseJump.Clique.Dag
