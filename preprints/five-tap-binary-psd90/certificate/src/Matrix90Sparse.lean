import Matrix90KeyDefs
import BlockKernelBound
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
theorem keyCheck_spec (d : Fin 1291) (h : keyCheck d=true) :
    (∀ p ∈ members d,g p=d) ∧ (members d).Nodup ∧ witnessOK d ∧ uniqueOK d := by
  unfold keyCheck at h
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨h1,h2⟩ := h
  refine ⟨?_,of_decide_eq_true h2⟩
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h1 p hp)
theorem cast_fibre
    (hforward : ∀ d p,p ∈ members d → g p = d)
    (hcover : ∀ i j,(i,j)∈members (g (i,j)))
    (hnodup : ∀ d,(members d).Nodup)
    (d : Fin 1291) : fiberWeight g (fun p=>Q p.1 p.2) d = (fibreFast d:ℝ) := by
  have he : (univ.filter (fun p : Fin 90×Fin 90 => g p=d)) = (members d).toFinset := by
    ext p
    simp only [mem_filter,mem_univ,true_and,List.mem_toFinset]
    constructor
    · intro h
      rw [←h]
      exact hcover p.1 p.2
    · exact hforward d p
  unfold fiberWeight fibreFast
  rw [← Finset.sum_filter,he,List.sum_toFinset _ (hnodup d)]
  rw [Int.cast_list_sum]
  simp only [List.map_map,Q,Function.comp_def]
theorem support_witness
    (hforward : ∀ d p,p ∈ members d → g p = d)
    (hcover : ∀ i j,(i,j)∈members (g (i,j)))
    (hnodup : ∀ d,(members d).Nodup)
    (hw : ∀ d,witnessOK d)
    (d : Fin 1291) (h : fiberWeight g (fun p=>Q p.1 p.2) d ≠ 0) :
    ∃ p q : Fin 5×Fin 5,∀ v,diff d v=deltaDigit p q v := by
  have hwd := hw d
  unfold witnessOK at hwd
  cases he : witness d with
  | none =>
    rw [he] at hwd
    exfalso
    exact h (by rw [cast_fibre hforward hcover hnodup,hwd,Int.cast_zero])
  | some w =>
    rw [he] at hwd
    exact ⟨w.1,w.2,hwd⟩
#print axioms keyCheck_spec
#print axioms cast_fibre
#print axioms support_witness
end Stencil90
