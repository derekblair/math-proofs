import URMFrameTracks

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
/-- Consume the final cursor alongside the old contents from
the write pass. This exposes the readback without indexing it. -/
def strip : List Bool → List Bool → ℕ → List Bool × ℕ
  | _::s, _::xs, p => strip s xs (p+5)
  | _, xs, p => (xs,p+1)

theorem strip_eq (n : ℕ) (xs : List Bool) (p : ℕ) :
    strip (marks n) (List.replicate n false ++ xs) p = (xs,p+5*n+1) := by
  induction n generalizing p with
  | zero => simp [strip,marks]
  | succ n ih =>
    rw [marks_succ,List.replicate_succ,List.cons_append,strip,ih]
    congr 1 <;> omega

structure Pair where
  first : List Bool
  second : List Bool
  cost : ℕ

def transfer (xs : List Bool) : Pair :=
  let a := assemble xs
  let z := run a.blank a.writes
  let t := strip a.cursor z.answers (a.cost+z.work)
  ⟨z.memory,t.1,t.2⟩

def toll (n : ℕ) := 49*ramp 0 n+123*n+6

theorem transfer_eq (xs : List Bool) :
    transfer xs = ⟨xs,xs,toll xs.length⟩ := by
  have h := replay_tracks xs
  unfold track at h
  simp only [transfer,assemble_eq,schedule,code_append,h,strip_eq,toll]
  congr 1 <;> omega

theorem toll_le {n k : ℕ} (h : n ≤ k) : toll n ≤ 25*(k*k)+123*k+6 := by
  have a := ramp_eq 0 n
  rw [mul_zero,zero_mul,zero_add] at a
  have b := Nat.mul_le_mul h h
  unfold toll
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.strip_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.transfer_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.toll_le
