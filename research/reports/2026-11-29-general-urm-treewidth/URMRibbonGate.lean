import URMRibbonGuard

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks)
open Routing

structure Gate (m : ℕ) where
  force : Bus m
  info : Sizes
  check : Guard
  work : ℕ

/-- The only supplied unary word is the weight bound exponent.
The force mask and bank input are restored after counting. The
separate guard and register lengths are absent from the interface. -/
def inspect {m : ℕ} (bs input : List Bool) (force : Bus m) : Gate m :=
  let a := emit [] (List.ofFn force)
  let b := measure a.1
  let c := scoreMarks bs b.made
  let d := expand c.first c.second
  let e := measure input
  let f := cancel d.bank e.made [] 0
  let u := checkGuard f.first e.kept false 0
  let p := 4*a.2+b.extra+c.cost+d.work+e.extra+f.cost+(5*u.reads+1)
  ⟨(fetch (raw m) b.kept).value,{d with bank := f.second},u,p⟩

def setup (B n m g : ℕ) :=
  4*m+forkFee m+scoreWork B m+sizeWork n m+forkFee (g+bankSize n m)+
    (0+7*bankSize n m+1)+(5*g+1)

theorem inspect_eq {m : ℕ} (B g : ℕ) (input : List Bool) (force : Bus m)
    (len : input.length = g+bankSize (Nat.log 2 m+1+B) m) :
    inspect (marks B) input force =
      let n := Nat.log 2 m+1+B
      let h := HeadTape.screen g input false
      Gate.mk force (sizes n m) ⟨h.1,h.2,g⟩ (setup B n m g) := by
  have c := cancel_eq (bankSize (Nat.log 2 m+1+B) m) g 0 0
  rw [zero_add] at c
  change cancel _ _ [] 0 = _ at c
  simp only [inspect,emit_spec,List.append_nil,measure_eq,List.length_ofFn,
    score_eq,expand_eq,sizes,len,c,guard_eq,zero_add,decode,raw,setup] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.inspect_eq
