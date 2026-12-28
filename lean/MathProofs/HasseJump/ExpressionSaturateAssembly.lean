import MathProofs.HasseJump.ExpressionSaturateLocal

/-! # Combining witnesses with different local search branches -/

namespace HasseJump.Clique.Search.Saturated.Local
open HasseTreedepth Param Frontier.Exact.Blocks
open Profiles (width target)
open Parts (part name Fragment restore body colours)
open Slots.Syntax (Source source named)

variable (d : Bool) (p : Poset)

def piece (i : ℕ) := restore (members p i) (solve d (part p i))
def pieces := (List.range p.code.N).map (piece d p)
def assemble : Source := (colours (pieces d p),p.code.N,body (pieces d p))

theorem piece_width (i : ℕ) : (piece d p i).1 = width d (part p i) := by
  obtain ⟨t,_,e⟩ := solve_spec d (part p i)
  rw [piece,e] <;> rfl

theorem colours_eq : colours (pieces d p) = width d p := by
  rw [← Parts.palette_eq d p]
  simp only [colours,pieces,Parts.scripts,List.map_map,Function.comp_def,piece_width,
    Parts.script_width]

private theorem one (i : ℕ) :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), Fragment d p [i] t ∧
      (piece d p i).2 = named t := by
  obtain ⟨t,ht,e⟩ := solve_spec d (part p i)
  obtain ⟨u,hu,eq⟩ := Parts.extend (Parts.width_part p i d) ht
  let v := Parts.move (name p i) u
  have mem (x : Fin p.code.N) : x ∈ v.verts ↔ label p x.val = i := by
    rw [show v = Parts.move (name p i) u from rfl,Parts.move_verts,Finset.mem_image]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact Parts.name_label p i a
    · intro h
      obtain ⟨a,rfl⟩ := Parts.locate p i x h
      exact ⟨a,hu.2.1 a,rfl⟩
  refine ⟨v,⟨Parts.move_valid (Parts.inj p i) hu.1,fun x => by simp only [mem,List.mem_singleton],?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨a,rfl⟩ := Parts.locate p i x ((mem x).mp hx)
    obtain ⟨b,rfl⟩ := Parts.locate p i y ((mem y).mp hy)
    exact (Parts.move_edge (Parts.inj p i) d u a b).trans
      ((hu.2.2 a b).trans (Parts.target_iff p i d a b))
  · rw [piece,e]
    change (named t).map (Parts.redirect (members p i)) = named v
    rw [← eq]
    exact Parts.redirect_eq _ (name p i) (fun _ => rfl) u

private theorem fold (is : List ℕ) (nd : is.Nodup) :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), Fragment d p is t ∧
      body (is.map (piece d p)) = named t := by
  induction is with
  | nil =>
    exact ⟨.empty ⟨0,Parts.width_pos p d⟩,⟨trivial,by simp [Term.verts],by simp [Term.verts]⟩,rfl⟩
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨l,a,e⟩ := one d p i
    obtain ⟨r,b,f⟩ := ih tail
    refine ⟨_,Parts.join d p fresh a b,?_⟩
    rw [List.map_cons,Parts.body_cons,e,f] <;> rfl

theorem spec :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      assemble d p = source t := by
  obtain ⟨t,h,e⟩ := fold d p (List.range p.code.N) List.nodup_range
  have full (x) := (h.mem x).mpr (List.mem_range.mpr (label_lt p x))
  refine ⟨t,⟨h.valid,full,fun x y => h.edge x (full x) y (full y)⟩,?_⟩
  rw [assemble,colours_eq,pieces,e] <;> rfl

end HasseJump.Clique.Search.Saturated.Local
