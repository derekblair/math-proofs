import URMOperandSpace
import URMStreamReturnStop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker Sequential
open TableTape.Tags (linkRows)
variable {w h n m : ℕ}

/-- Machine.saved.bits is the live part of the operand tape.
The extra list begins under its head. Only the two join returns
change this tape. Saved gate counts remain annotations. -/
abbrev Device (w h n m : ℕ) := Machine w h n m × List Bool

def route (b : ℕ) (child : Output (Pool w h n m)) (s : List Bool) (a : Bill)
    (saved : Saved) (f : List Bool) : Option (Bool × Bool × Head) → Device w h n m
  | some (true,false,p) =>
    let q := putPair true true p
    let z := storeBlock child.value.rows ⟨saved.bits,f⟩
    (.down child.value.buf s q.live q.free ⟨z.1.live,child.gates::saved.counts⟩
      ((a.pay 0 0 8 2).charge z.2),z.1.free)
  | some (true,true,p) =>
    let y := restore w h n m saved.bits f [] 0
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.nested
      (Marks.Head.actions w n m))) [] [] u.value.rest
    let z := linkRows child.value.buf u.value.value
      (binary (unpack y.args) child.value.rows x.value.value)
    (.up (chargeEarlier (saved.counts.headD 0+child.gates) z) x.value.rest p.live p.free
      ⟨y.pos.live,saved.counts.tail⟩ (((a.pay 0 0 4 2).fields u x).charge y.cost),y.pos.free)
  | code => (dispatch b child s a code saved,f)

def advanceTape (b : ℕ) : Device w h n m → Device w h n m
  | (.up child s l r saved a,f) => route b child s a saved f (getPair ⟨l,r⟩)
  | (z,f) => (step b z,f)

/-- Count transitions externally. Neither a depth nor a block length
is passed to the dispatcher. -/
def march (b : ℕ) : ℕ → Device w h n m → Device w h n m
  | 0, z => z
  | i+1, z => march b i (advanceTape b z)

theorem march_add (b i j : ℕ) (z : Device w h n m) :
    march b (i+j) z = march b j (march b i z) := by
  induction i generalizing z with
  | zero => simp only [zero_add,march]
  | succ i ih =>
    rw [Nat.succ_add]
    exact ih (advanceTape b z)

theorem march_one (b : ℕ) (z : Device w h n m) : march b 1 z = advanceTape b z := rfl

theorem march_done (b j : ℕ) (out : Tally (Readout (Output (Pool w h n m))))
    (l r : List Bool) (saved : Saved) (extra : ℕ) (f : List Bool) :
    march b j (.done out l r saved extra,f) = (.done out l r saved extra,f) := by
  induction j <;> simp_all only [march,advanceTape,step]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.march_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.march_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.march_done
