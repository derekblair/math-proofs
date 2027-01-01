import URMMillPasses
import URMDrainStepRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

variable {n : ℕ}

/-- Keep the carry only. The difference is drained through
the failed test, including when all its bits are zero. -/
def compareBits (xs ys : List Bool) : Bool × ℕ :=
  DrainStep.word xs ys

theorem compareBits_eq (x y : Bus (n+1)) :
    compareBits (List.ofFn x) (List.ofFn y) =
      ((wins n x y).value,23*(n+1)+3) := by
  have h (v : List Bool) := (Spindle.drain_eq ⟨v,[]⟩).2.1
  simp only [compareBits,DrainStep.word_eq,Shuttle.word_eq,pair_eq,h,expected,List.length_ofFn,wins,pairFee,Decision.gates]
  congr 1 <;> omega

def bias (xs : List Bool) :=
  Spindle.projectFork (Spindle.ForkStep.execute .last ⟨xs,[]⟩ [] [] [])

theorem bias_eq (x : Bus (n+1)) :
    bias (List.ofFn x) =
      ⟨List.ofFn x,List.ofFn (digits (n+1) (2^n)),forkFee (n+1)⟩ := by
  rw [bias,Spindle.ForkStep.execute_last]
  exact (Spindle.fork_project (fun last _ => last) ⟨List.ofFn x,[]⟩ [] [] []).trans (bias_fork x)

def scoreBits (xs ys : List Bool) : List Bool × ℕ :=
  let a := sumBits xs ys
  let b := bias a.1
  let c := sumBits b.kept b.made
  (c.1,a.2+b.extra+c.2)

theorem scoreBits_eq (x y : Bus (n+1)) :
    scoreBits (List.ofFn x) (List.ofFn y) =
      (List.ofFn (scoreSum n x y).value,56*(n+1)+7) := by
  simp only [scoreBits,sumBits_eq,bias_eq,scoreSum,forkFee]
  congr 1 <;> omega

structure Keys where
  prod : List Bool
  best : List Bool
  left : Bool
  right : Bool
  work : ℕ

def keys (l r : Bool) (x y : List Bool) : Keys :=
  let a := portCopy x
  let b := portCopy y
  let p := scoreBits a.made b.made
  let c := portCopy a.kept
  let d := portCopy b.kept
  let u := compareBits c.made d.made
  let e := portCopy c.kept
  let f := portCopy d.kept
  let v := compareBits f.made e.made
  let g := portCopy e.kept
  let h := portCopy f.kept
  let top := muxBits u.1 g.made h.made
  let z := passBoth l r g.kept h.kept top.1
  ⟨p.1,z.1,u.1,v.1,a.extra+b.extra+p.2+c.extra+d.extra+u.2+e.extra+f.extra+v.2+
    g.extra+h.extra+top.2+z.2⟩

theorem keys_eq (l r : Bool) (x y : Bus (n+1)) :
    let a := (wins n x y).value
    let b := (wins n y x).value
    keys l r (List.ofFn x) (List.ofFn y) =
      ⟨List.ofFn (scoreSum n x y).value,
       List.ofFn (bypassBits l r x y (selectBus (n+1) a x y).value),
       a,b,297*(n+1)+43⟩ := by
  simp only [keys,portCopy_eq,duplicate_eq,scoreBits_eq,compareBits_eq,
    muxBits_eq,passBoth_eq,List.length_ofFn,forkFee]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.compareBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.bias_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.scoreBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.keys_eq
