import URMSieveTally
import URMDrainStepClose

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (cells)
open Routing

variable {d n m : ℕ}

/-- Charge one AND per bit in addition to the fork. The original
word is drained even when every output bit is zero. -/
def limitBits (a : Bool) (s : Head) : List Bool × ℕ :=
  let z := Spindle.ForkStep.execute (.mask a) s [] [] []
  let u := DrainStep.emptyHead z.kept
  (z.made.live,z.work+u.2)

theorem limitBits_eq (a : Bool) (x : Bus d) (f : List Bool) :
    limitBits a ⟨List.ofFn x,f⟩ = (List.ofFn (mask d a x).value,22*d+4) := by
  have mapped : image (fun _ b => a && b) (List.ofFn x) = List.ofFn (mask d a x).value := by
    induction d with
    | zero => simp [image]
    | succ d ih => simp only [List.ofFn_succ,image,ih,mask]
  obtain ⟨kept,made,_,_,paid,_⟩ :=
    Spindle.forkHeads_spec (fun _ b => a && b) ⟨List.ofFn x,f⟩ [] [] []
  have drain := (Spindle.drain_eq ⟨List.ofFn x,f⟩).2.1
  simp only [limitBits,DrainStep.emptyHead_eq,Spindle.ForkStep.execute_mask,kept,made,paid,mapped,drain,List.length_ofFn,forkFee]
  congr 1 <;> omega

/-- The two score comparisons use disjoint copies. A single live
bit and their final carries enable the masked output. They do not
control either the reading of the fields or the final fork. -/
def filterBits (w k : List Bool) (x : Strips) : List Bool × ℕ :=
  let flag := Spindle.popZero ⟨x.flag,[]⟩
  let a := portCopy x.key
  let b := portCopy w
  let l := Mill.compareBits a.made b.made
  let r := Mill.compareBits b.kept a.kept
  let u := tallyBits k x.coeff
  let z := limitBits (flag.bit && (l.1 && r.1)) u.1
  (z.1,flag.work+a.extra+b.extra+l.2+r.2+2+u.2+z.2)

def cost (n m : ℕ) := 82*(n+1)+21*(m+1)*(m+1)+45*(m+1)+25

theorem filterBits_eq (w : Bus (n+1)) (k : Bus (m+1)) (x : Cell n m) :
    filterBits (List.ofFn w) (List.ofFn k) (splitCell x) =
      ((filterCore (List.ofFn w) (List.ofFn k) (splitCell x)).bits,cost n m) := by
  rw [filterCore_eq]
  simp only [filterBits,splitCell,Spindle.popZero,getBit,portCopy_eq,duplicate_eq,
    Mill.compareBits_eq,tallyBits_eq,limitBits_eq,scalar,List.length_ofFn,forkFee,tallyCost,cost]
  congr 1 <;> omega

theorem cost_le (n m : ℕ) : cost n m ≤ 2*scalarFee n m := by
  rw [cost,scalar_closed]
  simp only [mul_assoc]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.limitBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.filterBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.cost_le
