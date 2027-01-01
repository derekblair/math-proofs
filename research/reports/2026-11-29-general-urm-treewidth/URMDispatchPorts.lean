import URMDispatchSize
import URMDispatchCopy

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
open KeyBits KeyBits.Canon Sequential
variable {b : ℕ}

/-- The count words choose an entry *before* it receives the width
register or the input. No data are read by the other entries. -/
abbrev Reader (b : ℕ) (α : Type) := Bus (probeWidth b) → List Bool → α
abbrev RowResult (b : ℕ) := Raw.Meter (Readout (Payload b))

def direct (b u v : ℕ) : Reader b (RowResult b) := fun widthReg s =>
  let a := Stream.Fused.tap (rowWidth b u v) widthReg s
  ⟨⟨⟨u,v,a.value.value⟩,a.value.rest,a.value.reads⟩,a.gates,a.tests⟩

def copying (b u v : ℕ) : Reader b (RowResult b × List Bool) := fun widthReg s =>
  let t := tee (rowWidth b u v) widthReg s
  let a := t.1
  (⟨⟨⟨u,v,a.value.value⟩,a.value.rest,a.value.reads⟩,a.gates,a.tests⟩,t.2)

def send {α : Type} (f : ℕ → ℕ → Reader b α) (x y : Bus (depth b))
    (w : Bus (probeWidth b)) (s : List Bool) : α × ℕ :=
  let z := selectPair (grid (depth b) f) x y
  (z.1 w s,z.2)

theorem send_eq {α : Type} (f : ℕ → ℕ → Reader b α) (x y : Bus (depth b))
    (w : Bus (probeWidth b)) (s : List Bool) :
    send f x y w s = (f (number _ x) (number _ y) w s,2*depth b) := by
  simp only [send,select_grid]

theorem direct_eq (x y : Bus (depth b)) (w : Bus (probeWidth b)) (s : List Bool) :
    send (direct b) x y w s =
      let z := Raw.fixed w s
      (⟨⟨⟨number _ x,number _ y,Raw.ports z.value.value⟩,z.value.rest,z.value.reads⟩,
        z.gates,z.tests⟩,2*depth b) := by
  simp only [send_eq,direct,Stream.Fused.tap_eq]

theorem copying_eq (x y : Bus (depth b)) (w : Bus (probeWidth b)) (s : List Bool) :
    send (copying b) x y w s =
      (((send (direct b) x y w s).1,(Raw.fixed w s).value.value),2*depth b) := by
  simp only [send_eq,copying,direct,tee_eq,Stream.Fused.tap_eq]

theorem controller_sites (b : ℕ) :
    sites (sites (fun _ => 1)) (grid (depth b) (direct b)) +
    sites (sites (fun _ => 1)) (grid (depth b) (copying b)) =
      2*footprint (depth b) := by
  rw [grid_sites,grid_sites,two_mul]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.send_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.direct_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.copying_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.controller_sites
