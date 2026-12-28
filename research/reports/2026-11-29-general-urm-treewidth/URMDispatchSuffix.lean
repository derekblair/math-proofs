import URMTableRelay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
open Sequential
variable {α : Type}

/-- Erasing the copied ones preserves the entire register trace
at return, even when there was no delimiter. -/
def erase (z : Output (Readout (α × (List Bool → List Bool)))) : Output (Readout α) :=
  ⟨⟨z.value.value.1,z.value.rest,z.value.reads⟩,z.gates⟩

theorem erase_unary (step : α → Output α) (a : α) (f : List Bool → List Bool)
    (s : List Bool) :
    erase (Raw.unary (Raw.saveBit step) (a,f) s) = Raw.unary step a s := by
  induction s generalizing a f with
  | nil => rfl
  | cons x s ih =>
    cases x with
    | false => rfl
    | true =>
      have h := ih (step a).value (fun tail => true::f tail)
      rw [Raw.unary,Raw.unary step,← h] <;> rfl

theorem relay_all (b : ℕ) (s : List Bool) :
    (Raw.relay b s).1 = Raw.fetch b s := by
  simp only [Raw.relay_buffered,Raw.bufferedRelay,Raw.fetch_buffered,Raw.buffered,
    ← erase_unary Raw.increment (digits (depth b) 0) (KeyBits.tag 0) s,erase]
  rw [← erase_unary (Raw.extend (digits (probeWidth b) (1+3*depth b)))
    (digits (depth b) 0,digits (probeWidth b) (b*(2+depth b))) (KeyBits.tag 0)] <;> rfl

def nextRow (b : ℕ) (copy : Bool) (s : List Bool) : RowResult b × ℕ :=
  if copy then
    let a := Raw.routeRelay b s
    (a.1.1,a.2)
  else Raw.routeRow b s

theorem nextRow_eq (b : ℕ) (copy : Bool) (s : List Bool) :
    nextRow b copy s = (Raw.fetch b s,2*depth b) := by
  have first : (Raw.routeRelay b s).1.1 = Raw.fetch b s := relay_all b s
  cases copy
  · simp only [nextRow,Bool.false_eq_true,if_false,Raw.fetch,Raw.routeRow_eq]
  · have cnt : (Raw.routeRelay b s).2 = 2*depth b := by rw [Raw.routeRelay_eq]
    simp only [nextRow,if_true,if_pos (rfl : true = true),first,cnt]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.erase_unary
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.relay_all
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.nextRow_eq
