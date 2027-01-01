import URMTableProbeBit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits

/-- The tag loop compares and saves even the terminating zero.
The accumulator is the dimension seen so far. -/
def probeTag : ℕ → List Bool → ProbeState → ℕ × List Bool × ProbeState
  | n, [], s => (n,[],s)
  | n, false::xs, s => (n,xs,probeBit s false)
  | n, true::xs, s => probeTag (n+1) xs (probeBit s true)

/-- After both tags the remaining loop uses only the width.
There is no temporary list of fixed fields. -/
def probeFixed : ℕ → List Bool → ProbeState → List Bool × ProbeState
  | 0, xs, s => (xs,s)
  | _+1, [], s => ([],s)
  | k+1, x::xs, s => probeFixed k xs (probeBit s x)

def probeFrame (b : ℕ) (xs : List Bool) (s : ProbeState) :=
  let a := probeTag 0 xs s
  let d := probeTag 0 a.2.1 a.2.2
  probeFixed (rowWidth b a.1 d.1) d.2.1 d.2.2

theorem probeTag_eq (k n : ℕ) (xs tail : List Bool) (s : ProbeState) :
    probeTag n (tag k xs ++ tail) s =
      (n+k,xs ++ tail,(tag k []).foldl probeBit s) := by
  induction k generalizing n s with
  | zero => rfl
  | succ k ih =>
    simp only [tag,List.cons_append,probeTag,ih,List.foldl_cons]
    congr 1 <;> omega

theorem probeFixed_eq (xs tail : List Bool) (s : ProbeState) :
    probeFixed xs.length (xs ++ tail) s = (tail,xs.foldl probeBit s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (probeBit s x)

theorem fold_tag (k : ℕ) (xs : List Bool) (s : ProbeState) :
    (tag k xs).foldl probeBit s = xs.foldl probeBit ((tag k []).foldl probeBit s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (probeBit s true)

/-- No validity assumption on the individual fixed bits. This
also permits an empty fixed field and any following suffix. -/
theorem probeFrame_eq (b u v : ℕ) (xs tail : List Bool) (s : ProbeState)
    (len : xs.length = rowWidth b u v) :
    probeFrame b (tag u (tag v xs) ++ tail) s =
      (tail,(tag u (tag v xs)).foldl probeBit s) := by
  simp only [probeFrame,probeTag_eq,zero_add,← len,probeFixed_eq]
  rw [fold_tag u (tag v xs),fold_tag v xs]

theorem probeFrame_key {b : ℕ} (v : State b) (tail : List Bool) (s : ProbeState) :
    probeFrame b (encodeKey v ++ tail) s = (tail,(encodeKey v).foldl probeBit s) := by
  unfold encodeKey
  apply probeFrame_eq
  simp only [List.length_ofFn]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeTag_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeFixed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.fold_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeFrame_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeFrame_key
