import URMRosterPulse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits
open Sequential.Serial Sequential.Serial.Ribbon Sequential.Serial.Ribbon.Raw.Storage
open Sequential.Serial.Ribbon.Raw.Storage.Decision

variable {d : ℕ}

/-- One mismatch latch. Charge both terminating observations and
the final complement. -/
def compareAll : List Bool → List Bool → Bool → ℕ → Bool × ℕ
  | [], [], bad, p => (Bool.xor bad true,p+3)
  | [], _::_, _, p | _::_, [], _, p => (false,p+4)
  | a::xs, b::ys, bad, p => compareAll xs ys (bad || Bool.xor a b) (p+8)

theorem compare_eq (x y : Bus d) (bad : Bool) (p : ℕ) :
    compareAll (List.ofFn x) (List.ofFn y) bad p =
      (Bool.xor (bad || (different (List.ofFn x) (List.ofFn y)).value) true,p+8*d+3) := by
  induction d generalizing bad p with
  | zero => simp [compareAll,different]
  | succ d ih =>
    simp only [List.ofFn_succ,compareAll,different,ih,Bool.or_assoc]
    congr 1 <;> omega

theorem high (x : Bus d) : List.ofFn (highZero d x) = List.ofFn x ++ [false] := by
  induction d with
  | zero => simp [highZero,List.ofFn_succ]
  | succ d ih =>
    rw [highZero,List.ofFn_succ,List.ofFn_succ (f := x)]
    simp only [Fin.cases_zero,Fin.cases_succ,ih,List.cons_append]

def extend (xs : List Bool) : List Bool × ℕ :=
  let c := portCopy xs
  let a := Spindle.ForkStep.Turn.prepend ⟨c.made,[]⟩ ⟨[],[]⟩ ⟨[false],[]⟩
  (a.2.1.live,c.extra+2+a.2.2)

theorem extend_eq (x : Bus d) :
    extend (List.ofFn x) = (List.ofFn (highZero d x),28*d+7) := by
  obtain ⟨_,out,fee,_⟩ := prepend_spec ⟨List.ofFn x,[]⟩ ⟨[],[]⟩ ⟨[false],[]⟩ rfl
  simp only [extend,portCopy_eq,duplicate_eq,Spindle.ForkStep.Turn.prepend_eq,
    out,fee,high,List.length_ofFn,forkFee]
  congr 1 <;> omega

theorem zero_digits (d : ℕ) : zero d = digits d 0 := by
  have h := recover_word (zero d)
  rw [number_zero] at h
  exact h.symm

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.compare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.high
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.extend_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.zero_digits
