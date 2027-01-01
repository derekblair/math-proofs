import URMOperandRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker Linker.Template Sequential
variable {b w h n m : ℕ}

theorem first_halt (data : Script b w n m) (ok : Frames.Fits data)
    (buf : Buffer w h n m) (tail l r : List Bool) (saved : Saved) (f : List Bool)
    (i : ℕ) (lt : i < 2*nodes data) (out : Tally (Readout (Output (Pool w h n m))))
    (l' r' : List Bool) (saved' : Saved) (extra : ℕ) (f' : List Bool) :
    march b i (boot buf (tape data ++ tail) l r saved,f) ≠
      (.done out l' r' saved' extra,f') := by
  intro early
  have le : i ≤ span data := by rw [← span_eq] at lt; omega
  have eq := march_prefix data ok buf tail (false::false::l) r.tail.tail saved ⟨0,0,4,0,0⟩ f
  simp only [boot,put_pair] at early
  rw [← Nat.add_sub_of_le le,march_add,early,march_done] at eq
  cases eq

/-- Expose the free cells for the space bound. Only the first
component is used for linking. -/
def execute (b N : ℕ) (s : List Bool) (buf : Buffer w h n m) :
    Tally (Readout (Output (Pool w h n m))) × ℕ × List Bool :=
  match march b (2*N) (boot buf s [] [] ⟨[],[]⟩,[]) with
  | (.done out _ _ _ extra,f) => (out,extra,f)
  | _ => (⟨⟨⟨⟨buf,[]⟩,0⟩,s,0⟩,0,0,0⟩,0,[])

theorem execute_eq (data : Script b w n m) (ok : Frames.Fits data) (N : ℕ)
    (le : nodes data ≤ N) (tail : List Bool) (buf : Buffer w h n m) :
    execute b N (tape data ++ tail) buf =
      (observe b N (tape data ++ tail) buf,spent data buf,dirt data buf []) := by
  have room : 2*N = 2*nodes data + (2*N-2*nodes data) := by omega
  unfold execute
  rw [room,march_add,march_tape data ok,march_done,observe_eq data ok N le]

theorem execute_spec (data : Script b w n m) (ok : Frames.Fits data) (N : ℕ)
    (le : nodes data ≤ N) (tail : List Bool) (buf : Buffer w h n m) :
    let z := execute b N (tape data ++ tail) buf
    let a := measured b N (tape data ++ tail) buf
    z.1 = a.1 ∧ z.2.1 ≤ 2*a.2 ∧ z.2.2.length = peak data buf := by
  simp only [execute_eq data ok N le,observe,measured_eq data ok N le,dirt_length,
    List.length_nil,max_eq_right (Nat.zero_le _)]
  exact ⟨rfl,spent_le data buf,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.first_halt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.execute_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.execute_spec
