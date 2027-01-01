import URMDirectFineStop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
open Linker.Producer
variable {α : Type} {t k : ℕ}

/-- The old dispatch bound is used only to compare observations.
Use the done state and the accumulated meter for the actual return. -/
def finish (f : Ports α) (v : Machine α) : Machine α :=
  let y := execute f (.down v.input v.stack v.clock v.user) v.work
  match y.1 with
  | .done xs s c z => ⟨.done,xs,s,c,z,y.2⟩
  | _ => {v with pc := .bad}

theorem finish_eq (f : Ports α) (o : Outline (t+1) k) (xs : List Bool) (z : α) :
    let v := boot (Sequential.Serial.Memory.Frame.marks (k+1)) (outlineBits o ++ xs) z
    finish f v = finishRun f v := by
  have bill := charge_le o
  have le : charge o+6 ≤ 19*(outlineBits o ++ xs).length := by
    rw [List.length_append]
    omega
  have last := reached f (full_path f o xs z) (fun i => wait_done f i _ _ _ _) _ le
  have endRun := execute_pause f _ _ 4 _ _ _ _ _ last
  simp only [finish,finishRun,expand,boot,endRun,last]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.finish_eq
