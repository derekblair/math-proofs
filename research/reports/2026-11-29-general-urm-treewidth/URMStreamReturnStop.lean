import URMStreamReturnRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
open Linker Linker.Template Frames Sequential
open TableTape.Tags (scriptCharge)
variable {b w h n m : ℕ}

/-- Before the final return, even a run observed partway through
the input cannot already have halted. Otherwise the last up state
of the prefix proof would itself be a halted state. -/
theorem before_stop (data : Script b w n m) (ok : Frames.Fits data)
    (buf : Buffer w h n m) (tail l r : List Bool) (saved : Saved)
    (i : ℕ) (lt : i < 2*nodes data) (out : Tally (Readout (Output (Pool w h n m))))
    (l' r' : List Bool) (saved' : Saved) (extra : ℕ) :
    run b i (boot buf (tape data ++ tail) l r saved) ≠ .done out l' r' saved' extra := by
  intro early
  have le : i ≤ span data := by rw [← span_eq] at lt; omega
  have eq := run_prefix data ok buf tail (false::false::l) r.tail.tail saved ⟨0,0,4,0,0⟩
  simp only [boot,put_pair] at early
  rw [← Nat.add_sub_of_le le,run_add,early,run_done] at eq
  cases eq

/-- A bounded observation of the loop. On a valid input the stop
is reached exactly on transition 2D. The fallback is immaterial. -/
def measured (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :
    Tally (Readout (Output (Pool w h n m))) × ℕ :=
  match run b (2*N) (boot buf s [] [] ⟨[],[]⟩) with
  | .done out _ _ _ extra => (out,extra)
  | _ => (⟨⟨⟨⟨buf,[]⟩,0⟩,s,0⟩,0,0,0⟩,0)

theorem measured_eq (data : Script b w n m) (ok : Frames.Fits data) (N : ℕ)
    (le : nodes data ≤ N) (tail : List Bool) (buf : Buffer w h n m) :
    measured b N (tape data ++ tail) buf =
      (⟨⟨assemble data buf,tail,(tape data).length⟩,scriptCharge Frames.gates data,
        4*headers data+8*nodes data,
        scriptPrice data+scriptCharge carries data+headers data+2*nodes data⟩,waiting data buf) := by
  have room : 2*N = 2*nodes data + (2*N-2*nodes data) := by omega
  unfold measured
  rw [room,run_add,run_tape data ok,run_done]

def observe (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :=
  (measured b N s buf).1

theorem observe_eq (data : Script b w n m) (ok : Frames.Fits data) (N : ℕ)
    (le : nodes data ≤ N) (tail : List Bool) (buf : Buffer w h n m) :
    observe b N (tape data ++ tail) buf =
      ⟨⟨assemble data buf,tail,(tape data).length⟩,scriptCharge Frames.gates data,
        4*headers data+8*nodes data,
        scriptPrice data+scriptCharge carries data+headers data+2*nodes data⟩ := by
  rw [observe,measured_eq data ok N le]

/-- Direct comparison with the previous recursive reader. -/
theorem observe_readNode (data : Script b w n m) (ok : Frames.Fits data) (N : ℕ)
    (le : nodes data ≤ N) (tail : List Bool) (buf : Buffer w h n m) :
    let z := readNode b N (tape data ++ tail) buf
    observe b N (tape data ++ tail) buf =
      ⟨z.value,z.gates,z.traffic+8*nodes data,z.control+2*nodes data⟩ := by
  simp only [observe_eq data ok N le,readNode_eq data ok N ((depth_le data).trans le)]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.before_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.observe_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.observe_readNode
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.measured_eq
