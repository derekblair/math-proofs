import URMForwardOffset

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward
open Routing
variable {m : ℕ}

/-- One running word in place of a pending offset for every decision.
The three natural numbers are observations of work already done. -/
def collect (p : Test m) (x : Bus m) :
    List (Fin m) → Bus m → Bus m → Measured (Bus (m+1)) → Measured (Bus (m+1))
  | [], _, _, acc => acc
  | i::es, q, d, acc =>
    let a := p q (patchBit i false d)
    let s := turn i (x i) q d
    let z := offset (x i) a.out.value acc.out.value
    collect p x es s.value.1 s.value.2
      ⟨⟨z.value,acc.out.gates+a.out.gates+s.gates+z.gates⟩,
        acc.reads+a.reads,acc.writes+a.writes⟩

/-- The addition in this invariant relates two partial sums. The
loop itself runs just the offset block at each decision. -/
theorem collect_eq (p : Test m) (x : Bus m) (es : List (Fin m))
    (q d : Bus m) (acc : Measured (Bus (m+1))) :
    let z := up p es q d x
    collect p x es q d acc =
      ⟨⟨(add (m+1) z.out.value acc.out.value).value,acc.out.gates+z.out.gates⟩,
        acc.reads+z.reads,acc.writes+z.writes⟩ := by
  induction es generalizing q d acc with
  | nil => simp only [collect,up,left_zero,add_zero] <;> rfl
  | cons i es ih =>
    simp only [collect,ih,up,move_offset,offset_gates,add_assoc]
    congr 2 <;> omega

def rank (p : Test m) (es : List (Fin m)) (q d x : Bus m) :=
  collect p x es q d ⟨⟨zero (m+1),0⟩,0,0⟩

theorem rank_eq (p : Test m) (es : List (Fin m)) (q d x : Bus m) :
    rank p es q d x = up p es q d x := by
  simp only [rank,collect_eq,right_zero,zero_add] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward.collect_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Forward.rank_eq
