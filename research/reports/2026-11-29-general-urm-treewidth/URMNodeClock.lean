import URMNodeRead
import URMHeaderCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock
open Returns (Head)
open KeyBits (tag tag_length)
open Sequential.Serial.Ribbon.Spindle (cells)

/-- Convert the head as delivered, including its stop. Neither its
unary count nor the binary register length is a parameter. -/
def recover (x : Head) : ℕ × ℕ :=
  let z := convert x [] []
  let r := receive z.spare
  (value r.reg,z.paid+(r.work+1))

def price (N : ℕ) := fee N + (4*(Nat.log 2 N+1)+1)

def room (N : ℕ) := peak N [] [] [] [] + (Nat.log 2 N+1)

theorem recover_eq (N : ℕ) : recover ⟨tag N [],[]⟩ = (N,price N) := by
  obtain ⟨_,_,bits,_,paid,_,_⟩ := convert_eq N [] [] [] []
  have fit := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  simp only [recover,receive_eq,bits,paid,Setup.word,value_ofFn,List.length_ofFn,
    number_digits _ _ fit,price]

theorem price_exact (N : ℕ) :
    price N + 5*weight (Setup.word N).live = 8*N+17*(Nat.log 2 N+1)+4 := by
  have h := fee_exact N
  unfold price
  omega

theorem price_le (N : ℕ) : price N ≤ 25*N+21 := by
  have h := price_exact N
  have w := Nat.log_le_self 2 N
  omega

theorem room_eq (N : ℕ) :
    room N = N+1+max (N/2+1) (Nat.log 2 N+1)+(Nat.log 2 N+1)+(Nat.log 2 N+1) := by
  simp only [room,peak,cells,tag_length,List.length_nil]
  omega

theorem room_le (N : ℕ) : room N ≤ 4*N+4 := by
  have w := Nat.log_le_self 2 N
  rw [room_eq]
  omega

/-- All three converter tapes stay allocated as the register fills.
Every remaining bit accounts for one more cell and four more units.
The single final test is reserved even at the initial cut. -/
def footprint (z : File) (r : Reader) :=
  cells z.input + cells r.head + cells z.saved + r.reg.length

theorem balance (N : ℕ) :
    let z := convert ⟨tag N [],[]⟩ [] []
    ∀ r, Reads ⟨z.spare,[],0⟩ r →
      footprint z r + r.head.live.length = room N ∧
      z.paid+(r.work+1)+4*r.head.live.length = price N := by
  intro z r h
  obtain ⟨a,b,c,_,p,x,y⟩ := convert_eq N [] [] [] []
  have size : cells z.input = N+1 := by
    simp only [cells,z,a,b,List.length_nil,add_zero,zero_add]
  have width : z.spare.live.length = Nat.log 2 N+1 := by
    simp only [z,c,Setup.word,List.length_ofFn]
  obtain ⟨same,bits,work⟩ := h.balance
  change cells r.head = cells z.spare at same
  change r.reg.length+r.head.live.length = 0+z.spare.live.length at bits
  change r.work+4*r.head.live.length = 0+4*z.spare.live.length at work
  rw [width] at bits work
  rw [footprint,same,size,room_eq,price]
  simp only [z,x,y,p,List.length_nil]
  constructor <;> omega

/-- Reachable quotient states, all turn times and the one-bit
readout share a peak attained at the end, including stale cells. -/
def Checked (N : ℕ) : Prop :=
  let z := convert ⟨tag N [],[]⟩ [] []
  let r := receive z.spare
  Header.Checked N [] [] [] [] ∧
    Reads ⟨z.spare,[],0⟩ r ∧ r.head.live = [] ∧
    footprint z r = room N ∧ z.paid+(r.work+1) = price N ∧
    ∀ u, Reads ⟨z.spare,[],0⟩ u →
      footprint z u ≤ room N ∧ z.paid+(u.work+1) ≤ price N

theorem checked (N : ℕ) : Checked N := by
  unfold Checked
  intro z r
  have run : Reads ⟨z.spare,[],0⟩ r := drain_path z.spare.live z.spare.free [] 0
  have empty : r.head.live = [] := by simp only [r,receive_eq]
  obtain ⟨space,work⟩ := balance N r run
  rw [empty,List.length_nil,add_zero] at space
  rw [empty,List.length_nil,mul_zero,add_zero] at work
  refine ⟨Header.checked N [] [] [] [],run,empty,space,work,?_⟩
  intro u h
  obtain ⟨a,b⟩ := balance N u h
  exact ⟨(Nat.le_add_right _ _).trans a.le,(Nat.le_add_right _ _).trans b.le⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.recover_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.price_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.price_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.room_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.room_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.balance
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.NodeClock.checked
