import Matrix90FibreData
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
def dotFast (i j : Fin 90) : ℤ := (List.ofFn (fun b : Fin 90 => U i b * U j b)).sum
theorem dotFast_eq (i j : Fin 90) : dotFast i j = ∑ b : Fin 90,U i b * U j b := List.sum_ofFn
def resOK (i j : Fin 90) : Prop := |scale*q i j-dotFast i j-(if i=j then delta else 0)|≤c
instance (i j : Fin 90) : Decidable (resOK i j) := by unfold resOK; infer_instance
theorem resOK_imp (i j : Fin 90) (h : resOK i j) :
    |scale*q i j-(∑ b : Fin 90,U i b*U j b)-(if i=j then delta else 0)|≤c := by
  simpa only [resOK,dotFast_eq] using h
#print axioms dotFast_eq
#print axioms resOK_imp
end Stencil90
