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

/-- The expected wires at a given round, padded beyond the last
removal with two disabled zero names. -/
def logCommand (d : ℕ) : Option (Fin v × Option (Fin m)) → (Bool × Bus d) × (Bool × Bus d)
  | none => (nameCommand d (none : Option (Fin v)),nameCommand d (none : Option (Fin m)))
  | some (x,i) => (nameCommand d (some x),nameCommand d i)

/-- Compare both the full frame after k updates and the two command
fields about to be used. This also covers k beyond the end of the log. -/
theorem compressRounds_prefix (hv : v < 2^d) (hm : m < 2^d)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (tr : Trace w T g l t) (k : ℕ) :
    let z := (compressRounds (maskBits T) (fun j => word d (w j)) k (frameOf d g)).value
    z = (replaySteps k l (frameOf d g)).value ∧
      (nextCommand z (maskBits T) (fun j => word d (w j))).value = logCommand d l[k]? := by
  dsimp only
  induction tr generalizing k with
  | @stop a h =>
    have pad : ([] : Steps v m)[k]? = none := by simp
    constructor
    · rw [compressRounds_stop hv hm a T (fun j => word d (w j)) h k,replaySteps_empty]
    · rw [compressRounds_stop hv hm a T (fun j => word d (w j)) h k,pad]
      exact nextCommand_stop hv hm a T (fun j => word d (w j)) h
  | @alone a x l r hc hx h _ ih =>
    cases k with
    | zero =>
      refine ⟨rfl,?_⟩
      rw [List.getElem?_cons_zero]
      exact nextCommand_alone hv hm a T (fun j => word d (w j)) x hc hx h
    | succ k =>
      simp only [compressRounds,replaySteps,List.getElem?_cons_succ,
        compressionRound_alone hv hm a T (fun j => word d (w j)) x hc hx h,update_alone a hv x h]
      exact ih k
  | @step a x y i l r hc hx h pick hi pair _ ih =>
    cases k with
    | zero =>
      refine ⟨rfl,?_⟩
      rw [List.getElem?_cons_zero]
      exact nextCommand_step hv hm a T w hw x i hc hx h pick
    | succ k =>
      simp only [compressRounds,replaySteps,List.getElem?_cons_succ,
        compressionRound_step hv hm a T w hw x y i hc hx h pick hi pair,
        update_step a hv hm x y i hi pair]
      exact ih k

theorem compressRounds_value (hv : v < 2^d) (hm : m < 2^d)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (tr : Trace w T g l t) (k : ℕ) (len : l.length ≤ k) :
    (compressRounds (maskBits T) (fun j => word d (w j)) k (frameOf d g)).value =
      frameOf d t :=
  (compressRounds_prefix hv hm hw tr k).1.trans (replaySteps_value hv hm tr k len)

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
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressRounds_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressRounds_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.compressRounds_trace
