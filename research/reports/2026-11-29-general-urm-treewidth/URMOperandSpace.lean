import URMOperandRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker
variable {b w h n m : ℕ}

/-- The free part retains the written bits after popping. The right
subtree can have extended the tape beyond the waiting block. -/
def dirt : Script b w n m → Buffer w h n m → List Bool → List Bool
  | .leaf _ _, _, f => f
  | .one c _ _, buf, f => dirt c buf f
  | .two l r _ _, buf, f =>
    let a := (assemble l buf).value
    let bits := block a.rows
    bits ++ dirt r a.buf (vacate bits (dirt l buf f))

def peak : Script b w n m → Buffer w h n m → ℕ
  | .leaf _ _, _ => 0
  | .one c _ _, buf => peak c buf
  | .two l r _ _, buf =>
    let a := (assemble l buf).value
    max (peak l buf) ((block a.rows).length + peak r a.buf)

/-- Exact final extent above the caller, including dirty cells that
were already present. -/
theorem dirt_length (data : Script b w n m) (buf : Buffer w h n m) (f : List Bool) :
    (dirt data buf f).length = max f.length (peak data buf) := by
  induction data generalizing buf f with
  | leaf => simp [dirt,peak]
  | one c us xs ih => exact ih buf f
  | two l r us xs il ir =>
    simp only [dirt,peak,List.length_append,ir,vacate_length,il]
    omega

def spent : Script b w n m → Buffer w h n m → ℕ
  | .leaf _ _, _ => 0
  | .one c _ _, buf => spent c buf
  | .two l r _ _, buf =>
    let a := (assemble l buf).value
    spent l buf + spent r a.buf + 2*charge a.rows

theorem spent_le (data : Script b w n m) (buf : Buffer w h n m) :
    spent data buf ≤ 2*waiting data buf := by
  induction data generalizing buf with
  | leaf => exact le_rfl
  | one c us xs ih => exact ih buf
  | two l r us xs il ir =>
    have a := il buf
    have z := ir (assemble l buf).value.buf
    have h := pair_price (assemble l buf).value.rows
    simp only [spent,waiting]
    omega

theorem peak_le (data : Script b w n m) (buf : Buffer w h n m) :
    4*peak data buf ≤ spent data buf := by
  induction data generalizing buf with
  | leaf => exact le_rfl
  | one c us xs ih => exact ih buf
  | two l r us xs il ir =>
    have a := il buf
    have z := ir (assemble l buf).value.buf
    simp only [peak,spent,charge]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.dirt_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.spent_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.peak_le
