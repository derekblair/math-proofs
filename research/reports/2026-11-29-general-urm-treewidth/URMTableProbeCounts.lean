import URMTableProbeFrame

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
open KeyBits KeyBits.Canon
variable {b : ℕ}

/-- The count returned by query restoration is the size of the
paired stack immediately before the first pop. -/
theorem finish_count (s : ProbeState) :
    (finishProbe s).2 = s.saved.length := by
  cases h : s.key <;> simp only [finishProbe,h,restoreQuery,shiftBits_eq,zero_add]

theorem paired_prefix (xs key held : List Bool) :
    (xs.foldl probeBit ⟨key,[],false,true::held,0⟩).saved.length =
      min key.length xs.length := by
  simp only [← finish_count,finish_fold,scanQuery_eq,List.length_nil,zero_add]

/-- The two meters used in probeRecord give exactly the tests of
the two tag loops and the fixed loop, and the paired positions. -/
theorem probeFrame_counts (v : State b) (key held tail : List Bool) :
    let z := (probeFrame b (encodeKey v ++ tail) ⟨key,[],false,true::held,0⟩).2
    z.steps+1 = tagChecks (payload v) + (rowWidth b v.1 v.2.1 + 1) ∧
    (finishProbe z).2 = min key.length (encodeKey v).length := by
  have n := (probe_saved (encodeKey v) ⟨key,[],false,true::held,0⟩).2
  constructor
  · simp only [probeFrame_key,n,zero_add]
    simp only [tagChecks,payload,encodeKey,tag_length,List.length_ofFn]
    omega
  · simp only [probeFrame_key,finish_count,paired_prefix]

/-- Separate from the stacks, either partial dimension and any
remaining fixed width fit in the same word size on good records.
This gives storage capacity only. Computing the width is separate. -/
def probeWidth (b : ℕ) := Nat.log 2 (keyWidth b) + 1

theorem probe_registers (v : State b) (hv : Good v) (u e k : ℕ)
    (hu : u ≤ v.1) (he : e ≤ v.2.1) (hk : k ≤ rowWidth b v.1 v.2.1) :
    let w := probeWidth b
    number w (digits w u) = u ∧ number w (digits w e) = e ∧ number w (digits w k) = k := by
  have room : keyWidth b < 2^probeWidth b :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have len := key_length v hv
  simp only [encodeKey,tag_length,List.length_ofFn] at len
  exact ⟨number_digits (probeWidth b) u (by omega),number_digits (probeWidth b) e (by omega),
    number_digits (probeWidth b) k (by omega)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.finish_count
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.paired_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probeFrame_counts
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.probe_registers
