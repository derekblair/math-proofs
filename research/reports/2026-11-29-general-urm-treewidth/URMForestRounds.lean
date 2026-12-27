import URMForestRound

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

/-- Only the terminal bits, score words and current frame are inputs.
The number of rounds depends on dimensions alone. -/
def compressRounds (a : Bus v) (s : Fin m → Bus (d+1)) :
    ℕ → Frame v m d → Output (Frame v m d)
  | 0, z => ⟨z,0⟩
  | k+1, z =>
    let u := compressionRound a s z
    let b := compressRounds a s k u.value
    ⟨b.value,b.gates+u.gates⟩

theorem compressRounds_gates (a : Bus v) (s : Fin m → Bus (d+1)) (k : ℕ) (z : Frame v m d) :
    (compressRounds a s k z).gates = k*(commandPrice v m d + editPrice v m d) := by
  induction k generalizing z with
  | zero => simp [compressRounds]
  | succ k ih => simp only [compressRounds,ih,compressionRound_gates,Nat.succ_mul]

theorem compressRounds_stop (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (s : Fin m → Bus (d+1))
    (done : ¬ (URMForestLift.Reduction.candidates t T).Nonempty) (k : ℕ) :
    (compressRounds (maskBits T) s k (frameOf d t)).value = frameOf d t := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [compressRounds,compressionRound_stop hv hm t T s done,ih]

variable {w : Fin m → Weight} {T : Finset (Fin v)} {g t : SmallTree v m} {l : Steps v m}

/-- A reference trace certifies the choices, including the two
opposite tie conventions for scanning and contraction. -/
theorem compressRounds_value (hv : v < 2^d) (hm : m < 2^d)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (tr : Trace w T g l t) (k : ℕ) (len : l.length ≤ k) :
    (compressRounds (maskBits T) (fun j => word d (w j)) k (frameOf d g)).value =
      frameOf d t := by
  induction tr generalizing k with
  | stop h => exact compressRounds_stop hv hm _ T _ h k
  | @alone a x l r hc hx h _ ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      rw [List.length_cons] at len
      simp only [compressRounds,compressionRound_alone hv hm a T (fun j => word d (w j)) x hc hx h,
        ih k (Nat.le_of_succ_le_succ len)]
  | @step a x y i l r hc hx h pick hi pair _ ih =>
    cases k with
    | zero => simp at len
    | succ k =>
      rw [List.length_cons] at len
      simp only [compressRounds,compressionRound_step hv hm a T w hw x y i hc hx h pick hi pair,
        ih k (Nat.le_of_succ_le_succ len)]

theorem compressRounds_trace (hv : v < 2^d) (hm : m < 2^d)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (tr : Trace w T g l t) :
    (compressRounds (maskBits T) (fun j => word d (w j)) v (frameOf d g)).value =
      frameOf d t := by
  apply compressRounds_value hv hm hw tr
  have len := tr.log_card
  have cap := mask_size g.vertices
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressRounds_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressRounds_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressRounds_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressRounds_trace
