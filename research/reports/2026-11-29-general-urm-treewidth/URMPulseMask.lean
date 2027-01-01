import URMPulseSource
import URMPulsePositions

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open Routing
variable {m : ℕ}

/-- Generate both candidates pointwise. The cleared mask is
shared with the exclusion probe. The three gates per position
are charged separately from the two existing selection buses. -/
def clearAt (a d : Bus m) : Bus m := fun j => d j && !(a j)
def setAt (a q : Bus m) : Bus m := fun j => q j || a j

theorem clear_hot (i : Fin m) (d : Bus m) :
    clearAt (hot i) d = patchBit i false d := by
  funext j
  by_cases h : j = i <;> simp [clearAt,hot,patchBit,h]

theorem set_hot (i : Fin m) (q : Bus m) :
    setAt (hot i) q = patchBit i true q := by
  funext j
  by_cases h : j = i <;> simp [setAt,hot,patchBit,h]

def update (a : Bus m) (take : Bool) (q d cleared : Bus m) : Output (Bus m × Bus m) :=
  let l := selectBus m take (setAt a q) q
  let r := selectBus m take d cleared
  ⟨(l.value,r.value),l.gates+r.gates⟩

theorem update_hot (i : Fin m) (take : Bool) (q d : Bus m) :
    update (hot i) take q d (patchBit i false d) = turn i take q d := by
  simp only [update,set_hot,turn]

theorem order_bits (x : Bus m) :
    (List.finRange m).map x = List.ofFn x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,List.ofFn_succ]
    exact congrArg (List.cons (x 0)) (ih (fun i => x i.succ))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.clear_hot
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.set_hot
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.update_hot
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.order_bits
