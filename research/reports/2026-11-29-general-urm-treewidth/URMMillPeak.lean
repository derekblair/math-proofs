import URMMillCapacity

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

def size : Node → ℕ
  | .dispatch s | .pop s .. | .push s .. | .gate s .. => footprint s

theorem enter_size (s : State) (c : Code) : size (enter s c) = footprint s := by
  cases c <;> rfl

theorem write_size (s : State) (i : Port) (v : Head)
    (h : Spindle.cells (readHead s i) ≤ Spindle.cells v) :
    footprint s ≤ footprint (writeHead s v i) := by
  cases i <;> simp only [footprint,writeHead,readHead] at h ⊢ <;> omega

theorem pop_size {a v : Head} {b : Bool} (h : getBit a = some (b,v)) :
    Spindle.cells a ≤ Spindle.cells v := by
  obtain ⟨xs,f⟩ := a
  cases xs with
  | nil => cases h
  | cons =>
    simp only [getBit] at h
    cases h
    simp only [Spindle.cells,List.length_cons]
    omega

theorem tick_size {x y : Node} {p : ℕ} (go : tick x = some (p,y)) :
    size x ≤ size y := by
  cases x with
  | dispatch s =>
    cases h : s.phase <;> simp only [tick,h] at go <;> cases go <;>
      rw [enter_size] <;> exact le_rfl
  | gate =>
    simp only [tick] at go
    cases go
    rw [enter_size]
    exact le_rfl
  | push s i b c =>
    simp only [tick] at go
    cases go
    rw [enter_size]
    apply write_size
    simp only [Spindle.cells,putBit,List.length_tail,List.length_cons]
    omega
  | pop s i k =>
    cases e : getBit (readHead s i) with
    | none =>
      simp only [tick,e] at go
      cases go
      rw [enter_size]
      exact le_rfl
    | some pair =>
      obtain ⟨b,v⟩ := pair
      simp only [tick,e] at go
      cases go
      rw [enter_size]
      exact write_size s i v (pop_size e)

theorem Atoms.grows {x y : Node} {w : ℕ} (tr : Atoms x w y) : size x ≤ size y := by
  induction tr with
  | nil => exact le_rfl
  | cons go _ ih => exact (tick_size go).trans ih

theorem Atoms.peak {x y : Node} {w : ℕ} (tr : Atoms x w y) (stop : tick y = none) (j : ℕ) :
    size (after j x).1 ≤ size y := by
  revert j
  revert stop
  induction tr with
  | nil =>
    intro stop j
    cases j with
    | zero => exact le_rfl
    | succ => simp only [after,stop,le_refl]
  | cons go tail ih =>
    intro stop j
    cases j with
    | zero => exact (tick_size go).trans tail.grows
    | succ j =>
      simp only [after,go]
      exact ih stop j

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.enter_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.write_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.pop_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.tick_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Atoms.grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Atoms.peak
