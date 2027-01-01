import URMDecisionMasks

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {d : ℕ}

/-- Preserve the old index through subtraction. Only the final
carry decides which word survives the switch. -/
def subtractIndex (x y : List Bool) : (List Bool × Bool) × ℕ :=
  let a := portCopy x
  let b := Shuttle.word .subtract a.made y true
  let v := Shuttle.word (.switch b.carry) b.bits a.kept false
  ((v.bits,b.carry),a.extra+b.work+v.work)

theorem subtractIndex_eq (x y : Bus d) :
    subtractIndex (List.ofFn x) (List.ofFn y) =
      (walkDebit (List.ofFn x) (List.ofFn y),55*d+7) := by
  simp only [walkDebit_eq,debitIndex_eq,subtractIndex,portCopy_eq,duplicate_eq,Shuttle.word_eq,pair_eq,
    expected,balance,List.length_ofFn,pairFee,gates,forkFee]
  congr 1 <;> omega

/-- One pop supplies both the inclusion bit and the enable
input of every adder step. -/
def addIndex (xs count acc : List Bool) : (Bool × List Bool × List Bool) × ℕ :=
  let a := Spindle.popZero ⟨xs,[]⟩
  let u := Shuttle.word (.credit a.bit) count acc false
  ((a.bit,a.head.live,u.bits),a.work+u.work)

theorem addIndex_eq (bit : Bool) (xs : List Bool) (x y : Bus d) :
    addIndex (bit::xs) (List.ofFn x) (List.ofFn y) =
      ((bit,xs,creditIndex bit (List.ofFn x) (List.ofFn y)),20*d+5) := by
  simp only [addIndex,Spindle.popZero,getBit,Shuttle.word_eq,pair_eq,expected,creditIndex_eq,offset,add,
    pairFee,gates]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.subtractIndex_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.addIndex_eq
