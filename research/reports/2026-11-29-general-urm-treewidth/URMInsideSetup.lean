import URMInsideDims
import URMInsidePair

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory
open KeyBits
variable {b : ℕ} (a : Head) (ha : a.live.length = b)

/-- The enclosing pass already counts the original parameter.
Keep the three other fork heads even while consuming one of them. -/
def dimensionExtra (i : ℕ) :=
  forkExtra a i + Frame.capacityCells (clock a).made.live

include ha in
theorem dimensionExtra_le (i : ℕ) : dimensionExtra a i ≤ 39*b+6 := by
  have fork := forkExtra_le a i
  have cap := Frame.capacityCells_le b
  rw [dimensionExtra,(clock_eq a).2.1,ha]
  omega

theorem stamped_le (u : Program.State b) (hu : Good u) :
    39*b+6+cells (Feeder.stamp (encodeKey u)) ≤ loadLimit b := by
  have length := key_length u hu
  rw [Feeder.stamp_eq]
  simp only [marked,loadLimit,cells,keyWidth,List.length_cons,
    List.length_append,List.length_nil] at length ⊢
  omega

/-- Keep each marked source during dimension generation. The
next observation starts at the two generated clocks. Scratch from
setup is separate from the scratch of inspection and loading. -/
def preparedSingle (i : ℕ) (k : List Bool) :=
  max (dimensionExtra a i + cells (Feeder.stamp k)) (singleCells a i k)

def preparedPair (i j : ℕ) (k l : List Bool) :=
  max (dimensionExtra a i + cells (Feeder.stamp k) + cells (Feeder.stamp l))
    (checkedCells a i j k l)

include ha in
theorem preparedSingle_le (i : ℕ) (u : Program.State b) (hu : Good u) :
    preparedSingle a i (encodeKey u) ≤ loadLimit b := by
  have start := dimensionExtra_le a ha i
  have one := stamped_le u hu
  rw [preparedSingle]
  exact max_le (by omega) (singleCells_le a ha i u hu)

include ha in
theorem preparedPair_le (i j : ℕ) (u v : Program.State b) (hu : Good u) (hv : Good v) :
    preparedPair a i j (encodeKey u) (encodeKey v) ≤ 2*loadLimit b+1 := by
  have start := dimensionExtra_le a ha i
  have one := stamped_le u hu
  have two := stamped_le v hv
  rw [preparedPair]
  exact max_le (by omega) (checkedCells_le a ha i j u v hu hv)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.dimensionExtra_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.stamped_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.preparedSingle_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.preparedPair_le
