import MathProofs.HasseJump.ExpressionCoreConnected

/-! # Lifting discoveries on the surviving components

A local tape may use more than its own optimum. It suffices that it
fits the global minimum. Neither the global minimum nor the components
attaining it are inputs to the machine.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Slots.Syntax Frontier.Exact.Blocks
open Profiles (width quotient)
open Parts (part restore colours body)
open LocalSupports (PresentsAt ready quick)

def Fits (d : Bool) (p : Poset) (s : Source) (j : ℕ) :=
  ∃ k ≤ j, PresentsAt d p s k

section
variable {d : Bool} {p : Poset} {s : Source} {j : ℕ}

theorem fits_bounds (h : Fits d p s j) :
    width d p ≤ s.1 ∧ s.1 ≤ j ∧ PresentsAt d p s s.1 := by
  obtain ⟨k,le,t,pres,rfl⟩ := h
  exact ⟨((Profiles.original_spec d p).2.1 k).mp ⟨t,pres⟩,le,t,pres,rfl⟩

theorem expand (h : Fits d (quotient p) s j) : Fits d p (Profiles.inflate p s) j := by
  obtain ⟨k,le,t,pres,rfl⟩ := h
  have lifted := (Profiles.clone_spec (Profiles.project p) d (Profiles.onto p) pres.1).1
  exact ⟨k,le,_,lifted.presents pres (Profiles.target_eq d p),Profiles.inflate_eq p t⟩

end

variable (w : Poset → Source) (p : Poset)

def script (i : ℕ) := restore (members p i) (w (part p i))

def scripts := (List.range p.code.N).map (script w p)

def assemble : Source := (colours (scripts w p),p.code.N,body (scripts w p))

theorem assemble_spec (d : Bool)
    (h : ∀ i < p.code.N, Fits d (part p i) (w (part p i)) (width d p)) :
    PresentsAt d p (assemble w p) (width d p) := by
  have eq : colours (scripts w p) = width d p := by
    apply Nat.le_antisymm
    · apply maxList_le
      intro j hj
      rcases List.mem_cons.mp hj with rfl | m
      · exact Parts.width_pos p d
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact (fits_bounds (h i (List.mem_range.mp hi))).2.1
    · rw [← Parts.palette_eq d p]
      apply (Parts.colours_le_iff d p _).mpr
      refine ⟨le_maxList_of_mem List.mem_cons_self,fun i hi => ?_⟩
      refine (fits_bounds (h i hi)).1.trans (le_maxList_of_mem (List.mem_cons_of_mem 1 ?_))
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,rfl⟩
  have fold (is : List ℕ) (nd : is.Nodup) (sub : ∀ i ∈ is, i < p.code.N) :
      ∃ t : Term (Fin p.code.N) (Fin (width d p)), Parts.Fragment d p is t ∧
        body (is.map (script w p)) = named t := by
    induction is with
    | nil =>
      exact ⟨.empty ⟨0,Parts.width_pos p d⟩,⟨trivial,by simp [Term.verts],by simp [Term.verts]⟩,rfl⟩
    | cons i is ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      obtain ⟨k,le,pres⟩ := h i (sub i List.mem_cons_self)
      obtain ⟨l,a,e⟩ := LocalSupports.fragment d p (i := i) pres le
      obtain ⟨r,b,f⟩ := ih tail (fun j hj => sub j (List.mem_cons_of_mem _ hj))
      refine ⟨_,Parts.join d p fresh a b,?_⟩
      rw [List.map_cons,Parts.body_cons,script,e,f]; rfl
  obtain ⟨t,v,e⟩ := fold (List.range p.code.N) List.nodup_range (fun _ hi => List.mem_range.mp hi)
  have full (x) := (v.mem x).mpr (List.mem_range.mpr (label_lt p x))
  refine ⟨t,⟨v.valid,full,fun x y => v.edge x (full x) y (full y)⟩,?_⟩
  rw [assemble,eq,scripts,e]; rfl

end HasseJump.Clique.Search.Cores
