import URMTableWordLoops
import URMTableProbeCounts
import URMForestNumbered
import URMWidthBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits
variable {b : ℕ}

/-- Supply the two width words by unary halving. The extents
of the seed blocks and output ports are fixed by capacity. -/
def wordFrame (b : ℕ) :=
  wordTags (WidthBank.start b).1 (WidthBank.stride b).1

theorem wordFrame_digits (b : ℕ) :
    wordFrame b =
      wordTags (digits (probeWidth b) (b*(2+depth b))) (digits (probeWidth b) (1+3*depth b)) := by
  rw [wordFrame,WidthBank.start_eq,WidthBank.stride_eq]

theorem rowWidth_affine {u v : ℕ} (hu : u ≤ 3*b) (hv : v ≤ 3*b) :
    rowWidth b u v = b*(2+depth b)+v*(1+3*depth b) := by
  have cap : b+u+v+1 ≤ 7*b+1 := by omega
  simp only [rowWidth,Routing.spanBits_eq,fieldWidth,max_eq_left cap,depth]
  ring

/-- Match the original reader at every initial state, without
decoding the fields or assuming anything about the suffix. -/
theorem wordFrame_eq {u v : ℕ} (hu : u ≤ 3*b) (hv : v ≤ 3*b)
    (xs tail : List Bool) (s : ProbeState) (len : xs.length = rowWidth b u v) :
    wordFrame b (tag u (tag v xs) ++ tail) s =
      ⟨probeFrame b (tag u (tag v xs) ++ tail) s,5*probeWidth b*(v+xs.length+1)⟩ := by
  have bound := frame_length hu hv
  have room : keyWidth b < 2^probeWidth b :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have fit : xs.length < 2^probeWidth b := by omega
  rw [wordFrame_digits,probeFrame_eq b u v xs tail s len]
  exact wordTags_eq u v _ _ xs tail s ((rowWidth_affine hu hv).symm.trans len.symm) fit

def widthGates (v : State b) :=
  5*probeWidth b*(v.2.1+rowWidth b v.1 v.2.1+1)

theorem wordFrame_key (v : State b) (hv : Good v) (tail : List Bool) (s : ProbeState) :
    wordFrame b (encodeKey v ++ tail) s =
      ⟨probeFrame b (encodeKey v ++ tail) s,widthGates v⟩ := by
  let xs := List.ofFn ((rowField b v.1 v.2.1).bits v.2.2)
  have size : xs.length = rowWidth b v.1 v.2.1 := by simp only [xs,List.length_ofFn]
  have eq := wordFrame_eq hv.2.1 hv.2.2.1 xs tail s size
  rw [size] at eq
  exact eq

/-- The number of adders equals the key length less its first
unary field. The last countdown test replaces the second delimiter. -/
theorem widthGates_length (v : State b) :
    widthGates v = 5*probeWidth b*((encodeKey v).length-(v.1+1)) := by
  simp only [widthGates,encodeKey,tag_length,List.length_ofFn]
  congr 1 <;> omega

/-- Extend the first tag to its maximum length for the size proof.
It changes neither the fixed width nor the number of additions. -/
def widthLimit (b : ℕ) := 5*probeWidth b*(keyWidth b-(3*b+1))

theorem widthGates_bound (v : State b) (hv : Good v) :
    widthGates v ≤ widthLimit b := by
  have len := frame_length (b := b) (le_refl (3*b)) hv.2.2.1
  rw [rowWidth_affine (le_refl (3*b)) hv.2.2.1,← rowWidth_affine hv.2.1 hv.2.2.1] at len
  unfold widthGates widthLimit
  exact Nat.mul_le_mul_left _ (by omega)

theorem widthLimit_eq {u : ℕ} (hu : u ≤ 3*b) :
    widthLimit b = 5*probeWidth b*(3*b+rowWidth b u (3*b)+1) := by
  unfold widthLimit
  rw [rowWidth_affine hu (le_refl (3*b))]
  have len : keyWidth b =
      3*b+1+(3*b+(b*(2+depth b)+3*b*(1+3*depth b))+1) := by
    unfold keyWidth depth
    ring
  rw [len]
  congr 1 <;> omega

/-- The maximal charge depends on the second tag alone. This
statement concerns bounded frames, without assuming reachability. -/
theorem wordFrame_max {u v : ℕ} (hu : u ≤ 3*b) (hv : v ≤ 3*b)
    (xs tail : List Bool) (s : ProbeState) (len : xs.length = rowWidth b u v) :
    (wordFrame b (tag u (tag v xs) ++ tail) s).gates = widthLimit b ↔ v = 3*b := by
  rw [wordFrame_eq hu hv xs tail s len,widthLimit_eq hu]
  change 5*probeWidth b*(v+xs.length+1) = 5*probeWidth b*(3*b+rowWidth b u (3*b)+1) ↔ _
  rw [len]
  constructor
  · intro eq
    by_contra ne
    have span : rowWidth b u v ≤ rowWidth b u (3*b) := by
      rw [rowWidth_affine hu hv,rowWidth_affine hu (le_refl (3*b))]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _
    have small : v+rowWidth b u v+1 < 3*b+rowWidth b u (3*b)+1 := by omega
    have pos : 0 < 5*probeWidth b := by unfold probeWidth; positivity
    exact (Nat.mul_lt_mul_of_pos_left small pos).ne eq
  · intro eq
    rw [eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordFrame_digits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.rowWidth_affine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordFrame_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordFrame_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.widthGates_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.widthGates_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.widthLimit_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.wordFrame_max
