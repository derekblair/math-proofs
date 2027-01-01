import URMTableQuery

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
/-- During a probe, the marker is already on table scratch. Only
the two parts of the query, one flag and the growing table scratch
are needed for comparison. The step count is a cost meter. -/
structure ProbeState where
  key : List Bool
  saved : List Bool
  diff : Bool
  held : List Bool
  steps : ℕ

/-- A table bit goes straight to scratch, even after a mismatch or
after the last query bit. The latter case forces a length mismatch. -/
def probeBit (s : ProbeState) (y : Bool) : ProbeState :=
  match s.key with
  | [] => ⟨[],s.saved,true,y::s.held,s.steps+1⟩
  | x::xs => ⟨xs,x::s.saved,s.diff || Bool.xor x y,y::s.held,s.steps+1⟩

/-- One last query test catches the other length mismatch. -/
def finishProbe (s : ProbeState) : (Bool × List Bool) × ℕ :=
  match s.key with
  | [] => restoreQuery s.diff [] s.saved
  | x::xs => restoreQuery true (x::xs) s.saved

/-- The fold describes the effect of any consumed prefix. It will
only occur in specifications of the two tag loops and fixed loop. -/
theorem probe_saved (ys : List Bool) (s : ProbeState) :
    (ys.foldl probeBit s).held = ys.reverse ++ s.held ∧
    (ys.foldl probeBit s).steps = s.steps + ys.length := by
  induction ys generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    obtain ⟨stack,count⟩ := ih (probeBit s y)
    rw [List.foldl_cons,stack,count,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    constructor
    · cases h : s.key <;> simp only [probeBit,h]
    · cases h : s.key <;> simp only [probeBit,h] <;> omega

/-- The extra unpaired table bits do not affect the reference
comparison. In particular the paired count is the number of pops
during restoration when query scratch was initially empty. -/
theorem finish_fold (ys key saved held : List Bool) (diff : Bool) (n : ℕ) :
    finishProbe (ys.foldl probeBit ⟨key,saved,diff,held,n⟩) =
      scanQuery key ys saved diff := by
  induction ys generalizing key saved held diff n with
  | nil => cases key <;> rfl
  | cons y ys ih =>
    cases key with
    | nil =>
      simp only [List.foldl_cons,probeBit,ih,scanQuery_eq]
      simp [KeyBits.different]
    | cons x xs =>
      simp only [List.foldl_cons,probeBit,ih,scanQuery]

/-- The two query stacks always partition the original query.
This holds beyond the paired prefix as well as inside it. -/
theorem probe_partition (ys : List Bool) (s : ProbeState) :
    let z := ys.foldl probeBit s
    z.saved.reverse ++ z.key = s.saved.reverse ++ s.key := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons,ih]
    cases h : s.key <;>
      simp only [probeBit,h,List.reverse_cons,List.append_assoc,List.singleton_append]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probe_saved
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.finish_fold
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probe_partition
