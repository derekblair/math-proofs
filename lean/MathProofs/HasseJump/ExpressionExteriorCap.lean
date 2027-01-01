import MathProofs.HasseJump.ExpressionExteriorLayout

/-! # Feasibility of a list of supports

One listed layout suffices. Conversely, every guided presentation
gives a layout, so even a very large palette can be reduced to n+1.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Finset Term
open Cuts.Numeric (Masks)
open Profiles (target width)

variable {d : Bool} {p : Poset} {D : Masks} {b k : ℕ}

def Supports (d : Bool) (p : Poset) (D : Masks) (b : ℕ) :=
  Layout (target d p) (Listed D) b univ

theorem Supports.admits (h : Supports d p D b) (pos : 0 < k) (le : b ≤ k) :
    AdmitsOn d p D k := by
  let g : Fin p.code.N → Fin k := fun _ => ⟨0,pos⟩
  have names : Cuts.Names (target d p) univ g := by
    intro x _ y _
    exact iff_of_true rfl ((Cuts.same _).mpr (by simp))
  obtain ⟨t,a,guided⟩ := Layout.draw h (Cuts.no_loop d p) pos le names
  refine ⟨t,guided,a.valid,by simp [a.support],?_⟩
  intro x y
  have arcs (u v) := a.arcs u (mem_univ _) v (mem_univ _)
  cases d with
  | true => exact arcs x y
  | false =>
    rw [symmetric_read,arcs,arcs]
    exact ⟨fun z => z.elim id (Cuts.reverse false p rfl y x),Or.inl⟩

theorem AdmitsOn.layout (h : AdmitsOn d p D k) :
    Supports d p D (min (k+k) p.code.N) := by
  obtain ⟨t,g,pres⟩ := h
  have l := layout_of_context pres.context g
  rw [eq_univ_of_forall pres.2.1,Fintype.card_fin] at l
  exact l

theorem AdmitsOn.top (h : AdmitsOn d p D k) : AdmitsOn d p D (p.code.N+1) :=
  h.layout.admits (Nat.succ_pos _) ((min_le_right _ _).trans (Nat.le_succ _))

theorem AdmitsOn.lower (h : AdmitsOn d p D k) : width d p ≤ k := by
  obtain ⟨t,_,pres⟩ := h
  exact ((Profiles.original_spec d p).2.1 k).mp ⟨t,pres⟩

theorem AdmitsOn.mono (h : AdmitsOn d p D k) (le : k ≤ b) : AdmitsOn d p D b := by
  obtain ⟨t,g,pres⟩ := h
  let c : Fin k → Fin b := fun i => ⟨i.val,i.isLt.trans_le le⟩
  have inj : Function.Injective c := fun _ _ e => Fin.ext (congrArg (@Fin.val b) e)
  refine ⟨_,g.number c,Slots.Syntax.Compiler.number_valid inj pres.1,?_,?_⟩
  · rw [Slots.Syntax.Compiler.number_verts]
    exact pres.2.1
  · exact fun x y => (number_edge_iff inj d t x y).trans (pres.2.2 x y)

end HasseJump.Clique.Search.Exterior
