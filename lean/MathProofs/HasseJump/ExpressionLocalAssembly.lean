import MathProofs.HasseJump.ExpressionLocalQuotient

/-! # A named tape from independent searches on the components

Only the local minima matter for the combined palette. The argument
allows different algorithms and different tie choices on every part.
-/

namespace HasseJump.Clique.Search.LocalSupports
open HasseTreedepth Param Slots.Syntax Frontier.Exact.Blocks
open Profiles (width target)
open Parts (part name Fragment restore body colours)

variable (d : Bool) (p : Poset)

def script (i : ℕ) := restore (members p i) (solve d (part p i))
def scripts := (List.range p.code.N).map (script d p)
def assemble : Source := (colours (scripts d p),p.code.N,body (scripts d p))

theorem palette : colours (scripts d p) = width d p := by
  have same (i) : (script d p i).1 = (Parts.script d p i).1 := by
    obtain ⟨t,_,e⟩ := solve_spec d (part p i)
    rw [script,e,Parts.script_width] <;> rfl
  rw [← Parts.palette_eq d p]
  simp only [colours,scripts,Parts.scripts,List.map_map,Function.comp_def,same]

theorem fragment {i k : ℕ} {s : Source}
    (h : PresentsAt d (part p i) s k) (le : k ≤ width d p) :
    ∃ v : Term (Fin p.code.N) (Fin (width d p)),
      Fragment d p [i] v ∧ (restore (members p i) s).2 = named v := by
  obtain ⟨t,pres,rfl⟩ := h
  obtain ⟨u,ok,e⟩ := Parts.extend le pres
  let v := Parts.move (name p i) u
  have mem (x : Fin p.code.N) : x ∈ v.verts ↔ label p x.val = i := by
    change x ∈ (Parts.move (name p i) u).verts ↔ _
    rw [Parts.move_verts,Finset.mem_image]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact Parts.name_label p i a
    · intro m
      obtain ⟨a,rfl⟩ := Parts.locate p i x m
      exact ⟨a,ok.2.1 _,rfl⟩
  refine ⟨v,⟨Parts.move_valid (Parts.inj p i) ok.1,?_,?_⟩,?_⟩
  · intro x
    rw [mem,List.mem_singleton]
  · intro x hx y hy
    obtain ⟨a,rfl⟩ := Parts.locate p i x ((mem x).mp hx)
    obtain ⟨b,rfl⟩ := Parts.locate p i y ((mem y).mp hy)
    exact (Parts.move_edge (Parts.inj p i) d u a b).trans
      ((ok.2.2 a b).trans (Parts.target_iff p i d a b))
  · change (named t).map (Parts.redirect (members p i)) = named v
    rw [← e]
    exact Parts.redirect_eq _ (name p i) (fun _ => rfl) u

theorem spec : PresentsAt d p (assemble d p) (width d p) := by
  have fold (is : List ℕ) (nd : is.Nodup) :
      ∃ t : Term (Fin p.code.N) (Fin (width d p)), Fragment d p is t ∧
        body (is.map (script d p)) = named t := by
    induction is with
    | nil =>
      exact ⟨.empty ⟨0,Parts.width_pos p d⟩,⟨trivial,by simp [Term.verts],by simp [Term.verts]⟩,rfl⟩
    | cons i is ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨l,a,e⟩ := fragment d p (i := i) (solve_spec d (part p i)) (Parts.width_part p i d)
      obtain ⟨r,b,f⟩ := ih tail
      refine ⟨_,Parts.join d p fresh a b,?_⟩
      rw [List.map_cons,Parts.body_cons,script,e,f] <;> rfl
  obtain ⟨t,h,e⟩ := fold (List.range p.code.N) List.nodup_range
  have full (x) := (h.mem x).mpr (List.mem_range.mpr (label_lt p x))
  refine ⟨t,⟨h.valid,full,fun x y => h.edge x (full x) y (full y)⟩,?_⟩
  rw [assemble,palette,scripts,e] <;> rfl

end HasseJump.Clique.Search.LocalSupports
