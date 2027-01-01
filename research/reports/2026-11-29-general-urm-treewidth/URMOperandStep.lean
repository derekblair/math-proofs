import URMOperandSpace
import URMStreamReturnStop
import URMJobPairs

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker Sequential
open TableTape.Tags (linkRows_eq)
variable {w h n m : ℕ}

/-- Machine.saved.bits is the live part of the operand tape.
The extra list begins under its head. Only the two join returns
change this tape. Saved gate counts remain annotations. -/
abbrev Device (w h n m : ℕ) := Machine w h n m × List Bool

def route (b : ℕ) (child : Output (Pool w h n m)) (s : List Bool) (a : Bill)
    (saved : Saved) (f : List Bool) : Option (Bool × Bool × Head) → Device w h n m × ℕ
  | some (false,true,p) =>
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.actions w n m)) [] [] u.value.rest
    let z := JobTape.gather child.value.buf u.value.value (unary child.value.rows x.value.value)
    ((.up (chargeEarlier child.gates z.out) x.value.rest p.live p.free saved
      ((a.pay 0 0 4 2).fields u x),f),z.work)
  | some (true,false,p) =>
    let q := putPair true true p
    let z := storeBlock child.value.rows ⟨saved.bits,f⟩
    ((.down child.value.buf s q.live q.free ⟨z.1.live,child.gates::saved.counts⟩
      ((a.pay 0 0 8 2).charge z.2),z.1.free),0)
  | some (true,true,p) =>
    let y := restore w h n m saved.bits f [] 0
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.nested
      (Marks.Head.actions w n m))) [] [] u.value.rest
    let z := JobTape.gather child.value.buf u.value.value
      (binary (unpack y.args) child.value.rows x.value.value)
    ((.up (chargeEarlier (saved.counts.headD 0+child.gates) z.out) x.value.rest p.live p.free
      ⟨y.pos.live,saved.counts.tail⟩ (((a.pay 0 0 4 2).fields u x).charge y.cost),y.pos.free),z.work)
  | code => ((dispatch b child s a code saved,f),0)

def meteredStep (b : ℕ) : Device w h n m → Device w h n m × ℕ
  | (.down buf (false::false::s) l r saved a,f) =>
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.actions w n m) [] [] u.value.rest
    let z := JobTape.gather buf u.value.value (x.value.value.map (startTask h))
    ((.up z.out x.value.rest l r saved ((a.pay 2 0 0 2).fields u x),f),z.work)
  | (.up child s l r saved a,f) => route b child s a saved f (getPair ⟨l,r⟩)
  | (z,f) => ((step b z,f),0)

def advanceTape (b : ℕ) (z : Device w h n m) := (meteredStep b z).1

theorem leaf_step (b : ℕ) (buf : Buffer w h n m) (s l r : List Bool)
    (saved : Saved) (a : Bill) (f : List Bool) :
    advanceTape b (.down buf (false::false::s) l r saved a,f) =
      (step b (.down buf (false::false::s) l r saved a),f) := by
  simp only [advanceTape,meteredStep,step,JobTape.gather_eq,linkRows_eq]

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
  induction j <;> simp_all only [march,advanceTape,meteredStep,step]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.leaf_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.march_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.march_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.march_done
