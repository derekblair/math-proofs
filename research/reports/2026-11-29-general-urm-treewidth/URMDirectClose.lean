import URMDirectDelay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker Linker.Template Linker.Producer KeyBits.Canon URMChoice
open Sequential.Serial.Memory
variable {b : ℕ}

/-- The raw pile and every insertion probe run on the same
slot tape as the parent scan. No write count is needed here. -/
theorem publish (m : ℕ) (t : Tree b) (c : Clock b) (bits : List Bool)
    (eq : bits = (TableTape.pile (rawStates m t) [false]).1) :
    let y := Frame.rawRun b c.val (bits,0)
    y.slots = Sequential.Serial.Memory.Frame.marks b ∧ y.table.value = (TableTape.packed (keys m t)).val ∧
      y.cost = Frame.stackCost m t := by
  subst bits
  rw [c.property]
  let X := (base m : Word m)
  have good : Sound (mapKeys labelOf (rawRows X t)) := by
    rw [incoming_labels]
    exact incoming_good X t
  have h := Frame.rawRun_eq (rawRows X t) good
  dsimp only at h
  refine ⟨congrArg Frame.Loop.slots h,?_,rfl⟩
  have e := congrArg (fun r : Frame.Loop => r.table.value) h
  change _ = (TableTape.gatherTape (rawStates m t)).value at e
  rw [(TableTape.gather_eq _).1,distinct_raw] at e
  exact e

def nodeFee (a : Param b) (m : ℕ) (t : Tree b) := price a m t + Frame.stackCost m t

structure Result (a : Param b) (m : ℕ) (t : Tree b) (start : Archive) (data stack : List Bool)
    extends Built m t start data where
  trail : Trail b stack (delay m t) (rightDepth t)
  first : Clock b
  second : Clock b
  work : ℕ
  paid : work = total (nodeFee a m) t

/-- Use the single bank returned by the layer for both outputs.
Its local stack cost goes into the archive. The other meter adds
the actual reader, callback and raw collection charges. -/
def close {α : Type} {p : Codec α} {ys : List α} {start d : Archive}
    {prior data stack : List Bool} (a : Param b) (m : ℕ) (t : Tree b)
    (past : Adds start prior d) (prev : ℕ) (f : Bank → Layer b) (step : Bank → Bank)
    (same : ∀ z, (f z).1 = (step z,price a m t))
    (fits : Handles p (layer m t ys) step)
    (order : prior ++ ((series (payloadField b)).write (rawInput m t) ++
      (series p).write ys) = data)
    (bill : prev + nodeFee a m t = total (nodeFee a m) t)
    (trail : Trail b stack (delay m t) (rightDepth t)) : Result a m t start data stack :=
  let r := f fresh
  let z := settle d r.1.1 []
  have h := finish_spec (p := p) (xs := rawStates m t) (ys := ys)
    (f := fun x => (f x).1.1) (by
      have e : (fun x => (f x).1.1) = step := funext fun x => congrArg Prod.fst (same x)
      rw [e]
      exact fits) d []
  let y := Frame.rawRun b r.2.1.val (z.1,0)
  have ok := publish m t r.2.1 z.1 h.1
  ⟨⟨keepSource y.table.value ok.2.1,z.2,by
      rw [← order,← raw_payloads]
      exact join_adds past h.2⟩,
    trail,⟨y.slots,ok.1⟩,r.2.2,prev+(r.1.2+y.cost),by
      have cost : r.1.2 = price a m t := congrArg Prod.snd (same fresh)
      have raw : y.cost = Frame.stackCost m t := ok.2.2
      rw [cost,raw]
      exact bill⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.publish
