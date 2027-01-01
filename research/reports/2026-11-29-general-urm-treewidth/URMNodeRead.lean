import URMHeaderPeak

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock
open Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)

/-- Pop least significant bit first. Each successful test pays one
for the test, two for the head movement and one for latching the bit.
The caller pays the final empty test. -/
structure Reader where
  head : Head
  reg : List Bool
  work : ℕ

def drain : List Bool → List Bool → List Bool → ℕ → Reader
  | [], f, r, p => ⟨⟨[],f⟩,r,p⟩
  | b::s, f, r, p => drain s (b::f) (b::r) (p+4)

def receive (x : Head) := drain x.live x.free [] 0

theorem drain_eq (s f r : List Bool) (p : ℕ) :
    drain s f r p = ⟨⟨[],s.reverse ++ f⟩,s.reverse ++ r,p+4*s.length⟩ := by
  induction s generalizing f r p with
  | nil => simp [drain]
  | cons b s ih =>
    simp only [drain,ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show p+4+4*s.length = p+4*(s.length+1) by omega]

theorem receive_eq (x : Head) :
    receive x = ⟨⟨[],x.live.reverse ++ x.free⟩,x.live.reverse,4*x.live.length⟩ := by
  simp only [receive,drain_eq,List.append_nil,zero_add]

/-- The value denotes the latched wires in most significant bit
order. Its use as a dimension in the linker remains typed. -/
def value (r : List Bool) := r.foldl (fun n b => bit b + 2*n) 0

theorem value_ofFn {d : ℕ} (x : Bus d) :
    value (List.ofFn x).reverse = number d x := by
  induction d with
  | zero => simp [value,number]
  | succ d ih =>
    rw [List.ofFn_succ,List.reverse_cons,number]
    unfold value
    rw [List.foldl_append]
    exact congrArg (fun n => bit (x 0) + 2*n) (ih (fun i => x i.succ))

/-- Every prefix is made of actual one-bit pops into the register.
No rule can skip a bit or advance past an exhausted tape. -/
inductive Reads : Reader → Reader → Prop where
  | idle (r : Reader) : Reads r r
  | next (b : Bool) (s f r : List Bool) (p : ℕ) {z : Reader} :
      Reads ⟨⟨s,b::f⟩,b::r,p+4⟩ z → Reads ⟨⟨b::s,f⟩,r,p⟩ z

theorem drain_path (s f r : List Bool) (p : ℕ) :
    Reads ⟨⟨s,f⟩,r,p⟩ (drain s f r p) := by
  induction s generalizing f r p with
  | nil => exact .idle _
  | cons b s ih => exact .next b s f r p (ih (b::f) (b::r) (p+4))

theorem Reads.balance {x y : Reader} (h : Reads x y) :
    cells y.head = cells x.head ∧
    y.reg.length+y.head.live.length = x.reg.length+x.head.live.length ∧
    y.work+4*y.head.live.length = x.work+4*x.head.live.length := by
  induction h with
  | idle => exact ⟨rfl,rfl,rfl⟩
  | next b s f r p _ ih =>
    simp only [cells,List.length_cons] at ih ⊢
    refine ⟨?_,?_,?_⟩ <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.drain_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.receive_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.value_ofFn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.drain_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.Reads.balance
