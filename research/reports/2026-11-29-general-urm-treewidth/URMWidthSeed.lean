import URMWidthHalf

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
open KeyBits

/-- These loop extents are layout parameters. The tape contents
are built by unit pushes, starting with a stop. -/
def push : ℕ → List Bool → List Bool
  | 0, s => s
  | n+1, s => true::push n s

def blocks (d : ℕ) : ℕ → List Bool → List Bool
  | 0, s => s
  | n+1, s => push d (blocks d n s)

theorem push_tag (n k : ℕ) (s : List Bool) :
    push n (tag k s) = tag (k+n) s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [push,ih,Nat.add_succ,tag]

theorem blocks_tag (d n k : ℕ) (s : List Bool) :
    blocks d n (tag k s) = tag (k+n*d) s := by
  induction n with
  | zero => rw [blocks,zero_mul,add_zero]
  | succ n ih => rw [blocks,ih,push_tag,Nat.succ_mul,add_assoc]

/-- Charge construction by the actual seed length. Length is a
proof counter and is never used to branch or locate a bit. -/
def load (w : ℕ) (seed : List Bool) : Bus w × ℕ :=
  let z := emit w seed
  (z.1,2*seed.length+z.2)

def ticks (w n : ℕ) := 2*(n+1)+passes w n
def allowance (w n : ℕ) := 2*(n+1)+w*(5*n+7)

theorem load_eq (w n : ℕ) :
    load w (tag n []) = (digits w n,ticks w n) := by
  simp only [load,emit_eq,tag_length,List.length_nil,add_zero,ticks]

theorem ticks_le (w n : ℕ) : ticks w n ≤ allowance w n :=
  Nat.add_le_add_left (passes_le w n) _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.push_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.blocks_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.load_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.ticks_le
