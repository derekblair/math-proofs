import MathProofs.HasseJump.ExpressionParts
import MathProofs.HasseJump.ExpressionEmbed

/-! # Least palette of a disjoint union from the local discoveries

Read one script for each possible component index. Absent indices give
empty terms. A final empty term and one fork per script implement a
right fold, also on an empty order. All names are global before the fold.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Slots.Syntax Frontier.Exact.Blocks
open Profiles (target width discover discover_spec original_spec)

abbrev Script := ℕ × Tape

def restore (xs : List ℕ) (s : Source) : Script :=
  (s.1,s.2.2.map (redirect xs))

def script (d : Bool) (p : Poset) (i : ℕ) :=
  restore (members p i) (discover d (part p i))

def colours (ss : List Script) := maxList (1 :: ss.map Prod.fst)

def body (ss : List Script) : Tape :=
  ss.flatMap Prod.snd ++ [(0,0,0)] ++ ss.map fun _ => (2,0,0)

def scripts (d : Bool) (p : Poset) := (List.range p.code.N).map (script d p)

def assemble (d : Bool) (p : Poset) : Source :=
  let ss := scripts d p
  (colours ss,p.code.N,body ss)

theorem body_cons (s : Script) (ss : List Script) :
    body (s :: ss) = s.2 ++ body ss ++ [(2,0,0)] := by
  have eq : (ss.map fun _ => ((2,0,0) : OpCode)) ++ [(2,0,0)] =
      (2,0,0) :: ss.map fun _ => ((2,0,0) : OpCode) := by
    induction ss with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.cons_append,ih] <;> rfl
  simp only [body,List.flatMap_cons,List.map_cons,List.append_assoc,eq]

variable (d : Bool) (p : Poset) {k : ℕ}

/-- A fragment is required to get the edges right only on its support. -/
structure Fragment (indices : List ℕ) (t : Term (Fin p.code.N) (Fin k)) : Prop where
  valid : t.Valid
  mem : ∀ x, x ∈ t.verts ↔ label p x.val ∈ indices
  edge : ∀ x ∈ t.verts, ∀ y ∈ t.verts, t.edge d x y ↔ target d p x y

theorem script_width (i : ℕ) : (script d p i).1 = width d (part p i) := by
  obtain ⟨t,_,e,_⟩ := discover_spec d (part p i)
  rw [script,e] <;> rfl

theorem singleton (i : ℕ) (le : (script d p i).1 ≤ k) :
    ∃ t : Term (Fin p.code.N) (Fin k), Fragment d p [i] t ∧
      (script d p i).2 = named t := by
  rw [script_width] at le
  obtain ⟨t,ht,e,_⟩ := discover_spec d (part p i)
  obtain ⟨u,hu,eq⟩ := extend le ht
  let v := move (name p i) u
  have mem (x : Fin p.code.N) : x ∈ v.verts ↔ label p x.val = i := by
    rw [show v = move (name p i) u from rfl,move_verts,Finset.mem_image]
    constructor
    · rintro ⟨a,_,rfl⟩
      exact name_label p i a
    · intro h
      obtain ⟨a,rfl⟩ := locate p i x h
      exact ⟨a,hu.2.1 a,rfl⟩
  refine ⟨v,⟨move_valid (inj p i) hu.1,fun x => by simp only [mem,List.mem_singleton],?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨a,rfl⟩ := locate p i x ((mem x).mp hx)
    obtain ⟨b,rfl⟩ := locate p i y ((mem y).mp hy)
    exact (move_edge (inj p i) d u a b).trans ((hu.2.2 a b).trans (target_iff p i d a b))
  · rw [script,e]
    change (named t).map (redirect (members p i)) = named v
    rw [← eq]
    exact redirect_eq _ (name p i) (fun _ => rfl) u

theorem join {i : ℕ} {is : List ℕ} (fresh : i ∉ is)
    {l r : Term (Fin p.code.N) (Fin k)} (a : Fragment d p [i] l)
    (b : Fragment d p is r) : Fragment d p (i :: is) (.fork l r) := by
  have mem (x) : x ∈ l.verts ↔ label p x.val = i := by rw [a.mem,List.mem_singleton]
  refine ⟨⟨a.valid,b.valid,fun x hx hy => fresh ((mem x).mp hx ▸ (b.mem x).mp hy)⟩,?_,?_⟩
  · intro x
    rw [Term.verts,Finset.mem_union,mem,b.mem,List.mem_cons]
  · intro x hx y _
    rw [Term.edge]
    constructor
    · rintro (⟨u,v,e⟩ | ⟨u,v,e⟩)
      · exact (a.edge x u y v).mp e
      · exact (b.edge x u y v).mp e
    · intro e
      have same := label_target p d e
      rcases Finset.mem_union.mp hx with u | u
      · have v := (mem y).mpr (same.symm.trans ((mem x).mp u))
        exact .inl ⟨u,v,(a.edge x u y v).mpr e⟩
      · have v := (b.mem y).mpr (same ▸ (b.mem x).mp u)
        exact .inr ⟨u,v,(b.edge x u y v).mpr e⟩

theorem fold_spec (pos : 0 < k) (is : List ℕ) (nd : is.Nodup)
    (le : ∀ i ∈ is, (script d p i).1 ≤ k) :
    ∃ t : Term (Fin p.code.N) (Fin k), Fragment d p is t ∧
      body (is.map (script d p)) = named t := by
  induction is with
  | nil =>
    exact ⟨.empty ⟨0,pos⟩,⟨trivial,by simp [Term.verts],by simp [Term.verts]⟩,rfl⟩
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨l,a,e⟩ := singleton d p i (le i List.mem_cons_self)
    obtain ⟨r,b,f⟩ := ih tail (fun j m => le j (List.mem_cons_of_mem i m))
    refine ⟨_,join d p fresh a b,?_⟩
    rw [List.map_cons,body_cons,e,f] <;> rfl

theorem colours_le_iff (k : ℕ) :
    colours (scripts d p) ≤ k ↔ 1 ≤ k ∧ ∀ i < p.code.N, width d (part p i) ≤ k := by
  have e : colours (scripts d p) =
      maxList (1 :: (List.range p.code.N).map fun i => width d (part p i)) := by
    simp only [colours,scripts,List.map_map,Function.comp_def,script_width]
  rw [e]
  constructor
  · intro h
    refine ⟨(le_maxList_of_mem List.mem_cons_self).trans h,fun i hi => ?_⟩
    refine le_trans ?_ h
    exact le_maxList_of_mem (List.mem_cons_of_mem 1
      (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  · rintro ⟨pos,le⟩
    apply maxList_le
    intro j hj
    rcases List.mem_cons.mp hj with rfl | m
    · exact pos
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    exact le i (List.mem_range.mp hi)

theorem assembly_spec :
    ∃ t : Term (Fin p.code.N) (Fin (colours (scripts d p))), t.Presents d (target d p) ∧
      assemble d p = source t := by
  obtain ⟨pos,le⟩ := (colours_le_iff d p _).mp le_rfl
  obtain ⟨t,h,e⟩ := fold_spec d p pos (List.range p.code.N) List.nodup_range
    (fun i hi => (script_width d p i).le.trans (le i (List.mem_range.mp hi)))
  have full (x) := (h.mem x).mpr (List.mem_range.mpr (label_lt p x))
  refine ⟨t,⟨h.valid,full,fun x y => h.edge x (full x) y (full y)⟩,?_⟩
  exact congrArg (fun w => (colours (scripts d p),p.code.N,w)) e

theorem palette_eq : colours (scripts d p) = width d p := by
  obtain ⟨t,h,_⟩ := assembly_spec d p
  exact Nat.le_antisymm ((colours_le_iff d p _).mpr
    ⟨width_pos p d,fun i _ => width_part p i d⟩) (((original_spec d p).2.1 _).mp ⟨t,h⟩)

theorem assemble_spec :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      assemble d p = source t := by
  have h := assembly_spec d p
  rwa [palette_eq] at h

end HasseJump.Clique.Search.Parts
