import URMOperandSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker Linker.Producer Linker.Template
variable {b k h n m : ℕ}

/-- Each right turn may have to retain one entire left table.
A left turn adds no waiting operands. -/
def turns {w : ℕ} : Script b w n m → ℕ
  | .leaf _ _ => 0
  | .one c _ _ => turns c
  | .two l r _ _ => max (turns l) (turns r + 1)

theorem turns_lt {w : ℕ} (data : Script b w n m) :
    turns data < Template.depth data := by
  induction data <;> simp only [turns,Template.depth] <;> omega

def capacity (b w h n m : ℕ) := 1 + 2^attemptBits b * (1+argWidth w h n m)

theorem block_bound (n m : ℕ) (o : Outline b k)
    (buf : Buffer ((k+1)+(k+1)) h n m) :
    (block (assemble (description n m o) buf).value.rows).length ≤
      capacity b ((k+1)+(k+1)) h n m := by
  have le := Nat.mul_le_mul_right (1+argWidth ((k+1)+(k+1)) h n m)
    (assembled_rows n m o buf)
  rw [block_length,capacity]
  rw [mul_add,mul_one] at le
  omega

theorem peak_bound (n m : ℕ) (o : Outline b k)
    (buf : Buffer ((k+1)+(k+1)) h n m) :
    peak (description n m o) buf ≤
      turns (description n m o) * capacity b ((k+1)+(k+1)) h n m := by
  induction o generalizing buf with
  | leaf => simp [description,turns,peak]
  | add x c ih | drop x c ih | edge x _ _ c ih => exact ih buf
  | join l r il ir =>
    let d := capacity b ((k+1)+(k+1)) h n m
    let a := description n m l
    let z := description n m r
    have left := Nat.mul_le_mul_right d (le_max_left (turns a) (turns z + 1))
    have right := Nat.mul_le_mul_right d (le_max_right (turns a) (turns z + 1))
    rw [add_mul,one_mul,add_comm (turns z * d)] at right
    exact max_le ((il buf).trans left)
      ((Nat.add_le_add (block_bound n m l buf) (ir (assemble a buf).value.buf)).trans right)

theorem spent_bound (n m : ℕ) (o : Outline b k)
    (buf : Buffer ((k+1)+(k+1)) h n m) :
    spent (description n m o) buf ≤
      2*(saveLimit ((k+1)+(k+1)) h n m * (total (fun _ => 1) (openTree o) * 2^attemptBits b)) :=
  (spent_le _ buf).trans (Nat.mul_le_mul_left 2 (waiting_limit n m o buf))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.turns_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.block_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.peak_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.spent_bound
