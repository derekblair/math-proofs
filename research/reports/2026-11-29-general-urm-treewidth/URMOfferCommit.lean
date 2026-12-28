import URMOfferPacket
import URMStoragePorts
import URMDrainStepClose

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
open Stream.Returns (Head putBit)
open Sequential (emit emit_spec)
open Sequential.Serial (forkFee duplicate_eq)
open Sequential.Serial.Ribbon.Spindle (drain_eq)
open Sequential.Serial.Ribbon.Raw.Storage (portCopy portCopy_eq prepend_spec)
open Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep (emptyHead emptyHead_eq)

structure Result where
  stack : List Bool
  writes : ℕ
  work : ℕ

/-- On a hit, turn through a blank scratch head into the
existing stack and push the fresh marker last. Otherwise
empty the retained copy without disturbing the stack. -/
def finish (ok : Bool) (n : ℕ) (xs ys : List Bool) : Result :=
  if ok then
    let t := Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.prepend
      ⟨xs,[]⟩ ⟨[],[]⟩ ⟨ys,[]⟩
    ⟨(putBit true t.2.1).live,n+1,t.2.2+2⟩
  else
    let t := emptyHead ⟨xs,[]⟩
    ⟨ys,0,t.2⟩

theorem finish_eq (ok : Bool) (xs ys : List Bool) :
    finish ok xs.length xs ys =
      let out := if ok then emit ys (true::xs) else (ys,0)
      ⟨out.1,out.2,if ok then 10*xs.length+4 else 3*xs.length+1⟩ := by
  cases ok with
  | false =>
    have paid := (drain_eq ⟨xs,[]⟩).2.1
    simp only [finish,Bool.false_eq_true,if_false,emptyHead_eq,paid]
  | true =>
    obtain ⟨_,put,fee,_,_⟩ := prepend_spec ⟨xs,[]⟩ ⟨[],[]⟩ ⟨ys,[]⟩ rfl
    simp only [finish,if_true,Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.prepend_eq,
      putBit,put,fee,emit_spec,List.cons_append,List.length_cons,add_assoc]

/-- Charge the longer exit for every visited code. -/
def keepFee (h d : ℕ) := 28*(h*d)+7

def splitTest (test : List Bool → Output Bool) (n : ℕ) (xs ys : List Bool) :=
  let c := portCopy xs
  let z := test c.made
  let r := finish z.value n c.kept ys
  (z,r,c.extra+r.work)

theorem splitTest_eq (test : List Bool → Output Bool) (xs ys : List Bool) :
    splitTest test xs.length xs ys =
      let z := test xs
      let out := if z.value then emit ys (true::xs) else (ys,0)
      let p := if z.value then 10*xs.length+4 else 3*xs.length+1
      (z,⟨out.1,out.2,p⟩,forkFee xs.length+p) := by
  simp only [splitTest,portCopy_eq,duplicate_eq,finish_eq]

theorem splitTest_le (test : List Bool → Output Bool) (h d : ℕ)
    (xs ys : List Bool) (len : xs.length = h*d) :
    (splitTest test xs.length xs ys).2.2 ≤ keepFee h d := by
  rw [splitTest_eq]
  simp only [forkFee,keepFee,len]
  split <;> omega

theorem fetched_le (test : List Bool → Output Bool) (h d : ℕ)
    (x : Bus (Routing.spanBits d h)) (ys : List Bool) :
    (splitTest test (Routing.spanBits d h) (List.ofFn x) ys).2.2 ≤ keepFee h d := by
  have len : (List.ofFn x).length = h*d := by
    rw [List.length_ofFn,Routing.spanBits_eq]
  simpa only [List.length_ofFn] using splitTest_le test h d (List.ofFn x) ys len

theorem keep_le (h d : ℕ) : keepFee h d ≤ 14*paddedCost h d+7 := by
  unfold keepFee paddedCost
  rw [mul_left_comm 28 h,mul_left_comm 14 h]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

def charged (h d : ℕ) (test : List Bool → Output Bool) (xs : List Bool) : Output Bool :=
  let z := test xs
  ⟨z.value,z.gates+keepFee h d⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.finish_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.splitTest_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.splitTest_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.keep_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.fetched_le
