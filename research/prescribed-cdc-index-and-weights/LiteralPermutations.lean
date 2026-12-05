import TerminalMain
import Mathlib.Logic.Equiv.Basic

namespace TripodTerminal

def layout (p : Fin 5→Fin 5) : Array Nat :=
  #[(p 0).val,(p 1).val,(p 2).val,(p 3).val,(p 4).val]

def distinct5 (a b c d e : Nat) : Bool :=
  a != b && a != c && a != d && a != e && b != c && b != d && b != e &&
    c != d && c != e && d != e

def refPerms : List (Array Nat) :=
  (List.range 5).flatMap fun a =>
  (List.range 5).flatMap fun b =>
  (List.range 5).flatMap fun c =>
  (List.range 5).flatMap fun d =>
  (List.range 5).flatMap fun e =>
  if distinct5 a b c d e then [#[a,b,c,d,e]] else []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem distinct_ref_exact : perms.toList = refPerms := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem perms_size : perms.size = 120 := by decide +kernel

theorem distinct_of_injective (p : Fin 5→Fin 5) (h : Function.Injective p) :
    distinct5 (p 0).val (p 1).val (p 2).val (p 3).val (p 4).val=true := by
  have ne (i j : Fin 5) (hh : i≠j) : (p i).val ≠ (p j).val :=
    fun e => hh (h (Fin.ext e))
  unfold distinct5
  simp only [Bool.and_eq_true,bne_iff_ne]
  repeat' (first | apply And.intro | exact ne _ _ (by decide))

theorem perm_witness (p : Fin 5→Fin 5) (h : Function.Injective p) :
    layout p ∈ perms := by
  apply Array.mem_toList_iff.mp
  rw [distinct_ref_exact]
  unfold refPerms
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (p 0).isLt,?_⟩
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (p 1).isLt,?_⟩
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (p 2).isLt,?_⟩
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (p 3).isLt,?_⟩
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (p 4).isLt,?_⟩
  rw [distinct_of_injective p h]
  exact List.mem_cons_self

theorem every_relative_index (p : Fin 5 ≃ Fin 5) :
    ∃ k < 120, perms[k]! = layout p := by
  obtain ⟨i,hi,e⟩ := Array.mem_iff_getElem.mp (perm_witness p p.injective)
  exact ⟨i,perms_size ▸ hi,by simp [getElem!_pos,hi,e]⟩

#print axioms distinct_ref_exact
#print axioms perms_size
#print axioms every_relative_index
end TripodTerminal
