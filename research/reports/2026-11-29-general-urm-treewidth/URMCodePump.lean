import URMCodeBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Sequential (emit emit_spec)
variable {h d : ℕ}

/-- Inspect one phase, its single raw marker and the admission bit
if present. The compact stack already has its own stop. -/
def screenOne (gate : (Fin h → Bus d) → Output Bool) (acc : Tally (List Bool))
    (work transfers : ℕ) (w : List Bool × ℕ) : Tally (List Bool) :=
  match w.1 with
  | [] => ⟨acc.value,acc.gates+work,acc.traffic+transfers+w.2,acc.control+1⟩
  | false::_ => ⟨acc.value,acc.gates+work,acc.traffic+transfers+w.2+1,acc.control+2⟩
  | true::s =>
    let r := takeWords h d s
    let z := gate r.value
    let out := if z.value then emit acc.value (true::r.bits) else (acc.value,0)
    ⟨out.1,acc.gates+work+z.gates,acc.traffic+transfers+w.2+r.reads+1+out.2,acc.control+3⟩

def Ready (h : ℕ) (v : Bank d) :=
  Finishes v.1 v.2 ∧ v.2.2.length = h

def advanceBank (v : Bank d) : Bank d := (v.1,(roll v.1 v.2.2).value)

theorem Ready.advance {v : Bank d} (ok : Ready h v) (go : v.2.1 ≠ true) :
    Ready h (advanceBank v) :=
  ⟨finishes_roll ok.1 go,(roll_length v.1 v.2.2).trans ok.2⟩

theorem Ready.loaded {v : Bank d} (ok : Ready h v) :
    Ready h (reload h v).value := by
  rw [reload_eq h v ok.2]
  exact ok

theorem reload_decreases {v : Bank d} (ok : Ready h v) (go : v.2.1 ≠ true) :
    remaining (ok.advance go).loaded.1 < remaining ok.1 := by
  have aux (u : Bank d) (hu : Ready h u) (eq : u = advanceBank v) :
      remaining hu.1 < remaining ok.1 := by
    subst u
    exact remaining_roll ok.1 go
  exact aux _ (ok.advance go).loaded (congrArg Tally.value (reload_eq h _ (ok.advance go).2))

/-- Carry only the fetched bank, stack and meters to the next phase. -/
def pump (gate : (Fin h → Bus d) → Output Bool) (v : Bank d) (ok : Ready h v)
    (acc : Tally (List Bool)) : Tally (List Bool) :=
  if go : v.2.1 = true then screenOne gate acc 0 0 (emit [] [false])
  else
    let z := roll v.1 v.2.2
    let r := reload h (v.1,z.value)
    let out := screenOne gate acc z.gates r.traffic
      (emit [] (true::payload v.2.2))
    pump gate r.value (ok.advance go).loaded out
termination_by remaining ok.1
decreasing_by exact reload_decreases ok go

variable (gate : (Fin h → Bus d) → Output Bool)

theorem pump_reload (v : Bank d) (ok : Ready h v) (k : ℕ → Tally (List Bool)) :
    pump gate (reload h v).value ok.loaded (k (reload h v).traffic) =
      pump gate v ok (k (2*bankWidth h d)) := by
  have aux (r : Tally (Bank d)) (hr : Ready h r.value)
      (eq : r = ⟨v,0,2*bankWidth h d,0⟩) :
      pump gate r.value hr (k r.traffic) = pump gate v ok (k (2*bankWidth h d)) := by
    subst r
    rfl
  exact aux _ ok.loaded (reload_eq h v ok.2)

theorem pump_more (top : Bus d) (xs : Strip d) (ok : Ready h (top,false,xs))
    (acc : Tally (List Bool)) :
    pump gate (top,false,xs) ok acc =
      pump gate (advanceBank (top,false,xs)) (ok.advance (by decide : false ≠ true))
        (screenOne gate acc (h*(10*d+6)) (2*bankWidth h d) (emit [] (true::payload xs))) := by
  rw [pump,dif_neg (by decide : false ≠ true)]
  have price : (roll top xs).gates = h*(10*d+6) := by
    rw [roll_gates,show xs.length = h from ok.2]
  have eq := pump_reload gate _ (ok.advance (by decide : false ≠ true))
    (fun n => screenOne gate acc (roll top xs).gates n (emit [] (true::payload xs)))
  exact eq.trans (by rw [price])

theorem pump_stop (top : Bus d) (xs : Strip d) (ok : Ready h (top,true,xs))
    (bits : List Bool) (g t c : ℕ) :
    pump gate (top,true,xs) ok ⟨bits,g,t,c⟩ = ⟨bits,g,t+2,c+2⟩ := by
  rw [pump,dif_pos rfl] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Ready.advance
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Ready.loaded
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.reload_decreases
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pump_reload
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pump_more
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pump_stop
