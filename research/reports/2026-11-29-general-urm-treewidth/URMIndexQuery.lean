import URMIndexBound

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open TableTape KeyBits KeyBits.Canon

/-- Consume a plain delivered key, even when longer than the query.
The last check sees any excess query bits. The saved prefix moves
back once, in reverse pop order. -/
def plain : List Bool → List Bool → List Bool → Bool → ℕ → ((Bool × List Bool) × ℕ) × ℕ
  | [], key, saved, d, u => (scanQuery key [] saved d,u)
  | _::ys, [], saved, _, u => plain ys [] saved true (u+1)
  | y::ys, x::xs, saved, d, u => plain ys xs (x::saved) (d || Bool.xor x y) (u+1)

theorem plain_eq (ys key saved : List Bool) (d : Bool) (u : ℕ) :
    plain ys key saved d u = (scanQuery key ys saved d,u+ys.length) := by
  induction ys generalizing key saved d u with
  | nil => rfl
  | cons y ys ih =>
    have len : u+1+ys.length = u+(ys.length+1) := by omega
    cases key <;> simp only [plain,ih,scanQuery,empty_scan,List.length_cons,len]

/-- One row test, two end checks per iteration including the last,
one scratch test per restored bit and at exhaustion, one hit test. -/
def inspectKey (key ys : List Bool) : Output (Bool × List Bool) × ℕ :=
  let z := plain ys key [] false 0
  let p := z.1.2
  let u := z.2
  (⟨(Bool.xor z.1.1.1 true,z.1.1.2),2*p+1⟩,2*u+8*p+(1+2*(u+1)+(p+1)+1))

def inspection (q u : ℕ) := 4*u+9*min q u+5

theorem inspect_eq (key ys : List Bool) :
    inspectKey key ys =
      (⟨((compareBits key ys).value,key),(compareBits key ys).gates⟩,
        inspection key.length ys.length) := by
  have counts (u p : ℕ) : 2*u+8*p+(1+2*(u+1)+(p+1)+1) = 4*u+9*p+5 := by omega
  simp only [inspectKey,plain_eq,scanQuery_eq,counts,compareBits,different_cost,
    List.reverse_nil,List.nil_append,List.length_nil,zero_add,inspection] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.plain_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.inspect_eq
