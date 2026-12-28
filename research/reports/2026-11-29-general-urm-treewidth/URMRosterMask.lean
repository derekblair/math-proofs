import URMCodeBitCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
open KeyBits

/-- Emit an opcode (pass or check) and one immediate. Even a disabled
position pays for its test. The input is a list of grouped records. -/
def write {α : Type} (enable : α → Bool) (test : α → Bool × ℕ) :
    List α → List Bool → ℕ → List Bool × ℕ
  | [], t, p => (t,p+1)
  | x::xs, t, p =>
    let z := test x
    write enable test xs (enable x :: z.1 :: t) (p+z.2+4)

/-- Two pops, complement, disjunction, conjunction. A missing
immediate rejects, but the writer never leaves a partial instruction. -/
def play : List Bool → Bool → ℕ → Bool × ℕ
  | [], v, p => (v,p+1)
  | [_], _, p => (false,p+4)
  | a::b::t, v, p => play t ((Bool.xor a true || b) && v) (p+9)

def fold {α : Type} (enable : α → Bool) (test : α → Bool × ℕ) (xs : List α) :=
  let z := write enable test xs [] 0
  play z.1 true z.2

variable {α I : Type} (enable : α → Bool) (test : α → Bool × ℕ)

theorem written (xs : List α) (t : List Bool) (p : ℕ) :
    (write enable test xs t p).1.length = t.length + 2*xs.length := by
  induction xs generalizing t p with
  | nil => simp [write]
  | cons x xs ih => rw [write,ih,List.length_cons,List.length_cons,List.length_cons]; omega

variable (encode : I → α) (mask : I → Bool) (ref : I → Output Bool) (fee : ℕ)
    (en : ∀ i, enable (encode i) = mask i)
    (ok : ∀ i, test (encode i) = ((ref i).value,fee))

def guardTest (i : I) : Output Bool :=
  ⟨Bool.xor (mask i) true || (ref i).value,(ref i).gates+2⟩

include en ok in
theorem suffix (xs : List I) (t : List Bool) (p : ℕ) :
    let z := write enable test (xs.map encode) t p
    play z.1 true z.2 =
      play t (checkAll (guardTest mask ref) xs).value (p+xs.length*(fee+13)+1) := by
  induction xs generalizing t p with
  | nil => simp [write,checkAll]
  | cons i xs ih =>
    simp only [List.map_cons,write,en,ok,ih,play,checkAll,guardTest,List.length_cons,Nat.succ_mul]
    congr 1 <;> omega

include en ok in
theorem folded (xs : List I) :
    fold enable test (xs.map encode) =
      ((checkAll (guardTest mask ref) xs).value,xs.length*(fee+13)+2) := by
  unfold fold
  rw [suffix enable test encode mask ref fee en ok xs [] 0]
  simp only [play,zero_add,add_assoc]

theorem masked {b q : ℕ} (a : Fin b → Bool) (encode : Token b q → α)
    (ref : Token b q → Output Bool) (fee : ℕ)
    (en : ∀ i, enable (encode i) = live a i)
    (ok : ∀ i, test (encode i) = ((ref i).value,fee)) :
    fold enable test ((positions b q).map encode) =
      ((maskedAll a ref).value,(b+q)*(fee+13)+2) := by
  rw [folded enable test encode (live a) ref fee en ok,(positions_spec b q).2.2] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.written
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.suffix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.folded
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.masked
