import MathProofs.HasseJump.ExpressionBand
import MathProofs.HasseJump.ExpressionProfileSearch
import MathProofs.HasseJump.SlotColours

/-! # Discovering a single tape without a table of all colourings

Number the live colours from one and keep zero for retired vertices.
Expand the profile classes only after writing the tape on representatives.
Both readings use the same syntax, names and palette.
-/

namespace HasseJump.Clique.Search.Band
open HasseTreedepth Param
open Slots.Syntax hiding palette

section
variable (q : Poset)

def ink (b : ℕ) : Option (Fin (b+1)) → Fin (b+2)
  | none => 0
  | some i => i.succ

theorem ink_injective (b : ℕ) : Function.Injective (ink b) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact False.elim (Nat.succ_ne_zero j.val (congrArg Fin.val h.symm))
  · exact False.elim (Nat.succ_ne_zero i.val (congrArg Fin.val h))
  · have eq : i.val.succ = j.val.succ := congrArg Fin.val h
    exact congrArg some (Fin.ext (Nat.succ.inj eq))

def colours := (List.range q.code.N).map fun i => i % (spread q + 1) + 1

def program := Sweep.tape (graph q) (List.range q.code.N) (colours q)

def tree := Sweep.emit (V := Fin (graph q).N) (windows q) (graph q).rel (List.finRange (graph q).N)

theorem program_eq : program q = named (Compiler.number (ink (spread q)) (tree q)) := by
  rw [named,Compiler.encode_number]
  refine Sweep.tape_eq (graph q) (windows q) (Fin.val ∘ ink (spread q)) rfl
    (List.range q.code.N) (colours q) ?_ ?_
  · intro v
    have h : v.val < (List.range q.code.N).length := by rw [List.length_range]; exact v.isLt
    rw [List.getD_eq_getElem _ _ h,List.getElem_range] <;> rfl
  · intro v
    have h : v.val < (List.range q.code.N).length := by rw [List.length_range]; exact v.isLt
    rw [colours,getD_map _ _ h,List.getElem_range] <;> rfl

theorem program_spec :
    (Compiler.number (ink (spread q)) (tree q)).Presents true (Covers q.code.rel) ∧
      (program q).length ≤ (q.code.N+1)^2 := by
  have : IsStrictOrder _ q.code.rel := q.isPoset
  have irr (x) (h : (graph q).rel x x) := irrefl_of q.code.rel x ((graph_iff q x x).mp h).1
  obtain ⟨_,len,d,_⟩ := Sweep.emit_spec (V := Fin (graph q).N) (windows q) (graph q).rel (supports q) irr
    (List.finRange (graph q).N) (List.nodup_finRange _) (by simp)
  have a := Compiler.number_presents (ink_injective (spread q)) d
  refine ⟨⟨a.1,a.2.1,fun x y => (a.2.2 x y).trans (graph_iff q x y)⟩,?_⟩
  rw [program_eq,named,Compiler.encode_number,encode_length]
  rw [List.length_finRange] at len
  exact len

def script : Source := (spread q+2,q.code.N,program q)

end

variable (p : Poset)

def band := spread (Profiles.quotient p)

def palette := band p + 2

def discover := Profiles.inflate p (script (Profiles.quotient p))

theorem discover_spec :
    ∃ t : Term (Fin p.code.N) (Fin (palette p)),
      t.Presents true (Covers p.code.rel) ∧ t.Presents false (und (Covers p.code.rel)) ∧
      discover p = source t ∧ (named t).length + 2*(Profiles.quotient p).code.N =
        (program (Profiles.quotient p)).length + 2*p.code.N := by
  let q := Profiles.quotient p
  let u : Term (Fin q.code.N) (Fin (spread q + 2)) := Compiler.number (ink (spread q)) (tree q)
  have he : script q = source u := by rw [script,program_eq] <;> rfl
  have hu : u.Presents true (Covers q.code.rel) := (program_spec q).1
  obtain ⟨pull,len⟩ := Profiles.clone_spec (Profiles.project p) true (Profiles.onto p) hu.1
  have h := pull.presents hu (Profiles.covers_iff p)
  rw [Profiles.full_card hu.2.1,Profiles.full_card h.2.1] at len
  refine ⟨Profiles.clone (Profiles.project p) u,h,⟨h.1,h.2.1,fun x y => ?_⟩,?_,?_⟩
  · exact (symmetric_read (Profiles.clone (Profiles.project p) u) x y).trans
      (or_congr (h.2.2 x y) (h.2.2 y x))
  · rw [discover,he,Profiles.inflate_eq] <;> rfl
  · rw [program_eq]
    simpa only [named,encode_length,u,q] using! len

theorem discover_length :
    (discover p).2.2.length + 2*(Profiles.quotient p).code.N ≤
      ((Profiles.quotient p).code.N+1)^2 + 2*p.code.N := by
  obtain ⟨t,_,_,he,len⟩ := discover_spec p
  rw [he]
  exact len.le.trans (Nat.add_le_add_right (program_spec (Profiles.quotient p)).2 _)

theorem width_le (d : Bool) : Profiles.width d p ≤ palette p := by
  obtain ⟨t,h,g,_⟩ := discover_spec p
  apply ((Profiles.original_spec d p).2.1 _).mp
  cases d
  · exact ⟨t,g⟩
  · exact ⟨t,h⟩

end HasseJump.Clique.Search.Band
