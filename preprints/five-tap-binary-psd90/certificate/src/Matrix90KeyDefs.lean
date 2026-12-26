import Matrix90FibreData
open StencilPSD
namespace Stencil90
def witnessOK (d : Fin 1291) : Prop := match witness d with
  | none=>fibreFast d=0
  | some (p,q)=>∀ v : Fin 5,diff d v=deltaDigit p q v
instance (d : Fin 1291) : Decidable (witnessOK d) := by unfold witnessOK;split <;> infer_instance
def uniqueOK (d : Fin 1291) : Prop := (∀ v : Fin 5,diff d v=0)→d=z
instance (d : Fin 1291) : Decidable (uniqueOK d) := by unfold uniqueOK;infer_instance
def keyCheck (d : Fin 1291) : Bool :=
  (members d).all (fun p=>decide (g p=d)) && decide ((members d).Nodup ∧ witnessOK d ∧ uniqueOK d)
end Stencil90
