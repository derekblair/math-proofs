import URMHeadSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing
variable {α : Type} {n m d : ℕ}

structure Pick (n m : ℕ) where
  scan : Scan n m
  home : List Bool
  extra : ℕ

/-- The old read is already paid. Each position adds a move and
a push, then a pop and a push on rewind. Each selector adds a
read, a move and three gates. The serial switch fee excludes gates. -/
def sweepFee (n m d k : ℕ) := 7*(k*d) + 5*k + k*(18*cellBits n m+4)

def pick (p : Layout α d) (offer : α → Cell n m) (base : Cell n m)
    (k : ℕ) (a : Bus k) (s : List Bool) : Pick n m :=
  let z := sweepFrom p offer k a base false ⟨[],s⟩
  let h := rewind (k*d) z.2
  ⟨⟨⟨z.1,k*muxPrice n m⟩,k*d⟩,h.src,sweepFee n m d k⟩

theorem pick_eq (p : Layout α d) (offer : α → Cell n m) (base : Cell n m)
    (k : ℕ) (a : Bus k) (s : List Bool) :
    pick p offer base k a s = ⟨sweep p offer base k a s,s,sweepFee n m d k⟩ := by
  obtain ⟨inv,space⟩ := sweep_space p offer k a base false ⟨[],s⟩
  obtain ⟨r,g⟩ := sweep_cost p offer k a base s
  have back := rewind_spec (k*d) (sweepFrom p offer k a base false ⟨[],s⟩).2
    (by simpa using space)
  simp only [pick,back,inv,first_set]
  simp only [Bool.false_eq_true,if_false,← r,← g] <;> rfl

theorem sweepFee_le (n m d k : ℕ) (pos : 1 ≤ d) :
    sweepFee n m d k ≤ 12*(k*d) + 8*(k*muxPrice n m) := by
  have rows : k ≤ k*d := le_mul_of_one_le_right (Nat.zero_le _) pos
  have mux : 18*cellBits n m+4 ≤ 8*muxPrice n m := by
    unfold muxPrice cellBits
    omega
  have wires := Nat.mul_le_mul_left k mux
  rw [← mul_assoc k 8,mul_comm k 8,mul_assoc 8] at wires
  unfold sweepFee
  omega

theorem sweep_paid (p : Layout α d) (offer : α → Cell n m) (base : Cell n m)
    (k : ℕ) (a : Bus k) (s : List Bool) (pos : 1 ≤ d) :
    let z := sweep p offer base k a s
    sweepFee n m d k ≤ 12*z.reads + 8*z.out.gates := by
  obtain ⟨r,g⟩ := sweep_cost p offer k a base s
  simpa only [r,g] using sweepFee_le n m d k pos

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.pick_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.sweepFee_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.sweep_paid
