import URMAttachStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Sequential
open OperandTape (Device)
variable {w h n m : ℕ}

def advance (b : ℕ) : Device w h n m → Reading w h n m
  | (.down buf (false::false::s) l r saved a,f) =>
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.actions w n m) [] [] u.value.rest
    let v := seeds (h := h) id x.value.value (start u.value.value)
    through buf v fun out =>
      (.up out x.value.rest l r saved ((a.pay 2 0 0 2).fields u x),f)
  | (.up child s l r saved a,f) => onReturn b child s a saved f (getPair ⟨l,r⟩)
  | z => (IndexTape.advance b z,0)

theorem advance_eq (b : ℕ) (z : Device w h n m) :
    (advance b z).1 = IndexTape.advance b z := by
  obtain ⟨state,f⟩ := z
  cases state with
  | invalid => rfl
  | done => rfl
  | up child s l r saved a => exact return_eq b child s a saved f (getPair ⟨l,r⟩)
  | down buf s l r saved a =>
    rcases s with _ | ⟨i,s⟩
    · rfl
    cases i with
    | true => rfl
    | false =>
      rcases s with _ | ⟨j,s⟩
      · rfl
      cases j with
      | true => rfl
      | false => simp only [advance,seeds_eq,List.map_id,through_eq,IndexTape.advance]

/-- Record all three charges during one traversal. Only the next
device is needed by the machine, including after the final stop. -/
def sample (b : ℕ) : ℕ → Device w h n m → Reading w h n m
  | 0, z => (((z,0),0),0)
  | i+1, z =>
    let a := advance b z
    let r := sample b i a.1.1.1
    (((r.1.1.1,a.1.1.2+r.1.1.2),a.1.2+r.1.2),a.2+r.2)

theorem sample_eq (b i : ℕ) (z : Device w h n m) :
    (sample b i z).1 = IndexTape.sample b i z := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih => simp only [sample,advance_eq,ih,IndexTape.sample]

def fee (b i : ℕ) (z : Device w h n m) := (sample b i z).2

theorem fee_succ (b i : ℕ) (z : Device w h n m) :
    fee b (i+1) z = (advance b z).2 + fee b i (OperandTape.advanceTape b z) := by
  simp only [fee,sample,advance_eq,(IndexTape.advance_agrees b z).1,OperandTape.advanceTape]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.advance_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.sample_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.fee_succ
