import URMMemoryGrowth

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth

/-- The premise concerns a supplied trace. It does not produce a
trace from a gate count or pay to decide which addresses to issue. -/
def Covers (p k t R Z : ℕ) : Prop :=
  ∀ {xs dst out : List Bool} {ops : List Access}, Trace xs ops dst out →
    xs.length ≤ (R+Z)^(p+1) → ops.length ≤ (R+Z)^(p+1) →
    Z + (run xs (encodeOps ops)).work ≤ ceiling k t R

theorem cover {k t R Z : ℕ} (p : ℕ) (two : 2 ≤ R) (paid : Z ≤ ceiling k t R) :
    Covers p (degree k p) t R Z := by
  intro xs dst out ops h space count
  let u := (R+Z)^(p+1)
  have up : R+Z ≤ u := by
    calc
      R+Z = (R+Z)^1 := by rw [pow_one]
      _ ≤ u := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ p+1)
  have pos : 1 ≤ u := by omega
  have more : u ≤ u*u := le_mul_of_one_le_right (Nat.zero_le _) pos
  have b : (run xs (encodeOps ops)).work ≤ 52*(u*u) := run_bound h space count pos
  apply le_trans _ (absorb_square two paid p)
  change Z + (run xs (encodeOps ops)).work ≤ 53*(u*u)
  omega

/-- For every fixed polynomial degree the same enlarged degree
covers either walk with one additional tape replay. -/
theorem uniform_memory (p : ℕ) :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m + 1 + B
      let y := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := Pulse.preparation t B td a Q D
      let R := (Allocation.namedInput B td a Q D).length+B+2
      (∀ i, Covers p k t R (old + invoice x n y.guard y.program.value selector
        (Pulse.cost m) (downFee m) (fun z => z.unrank i))) ∧
      (∀ M, Covers p k t R (old + invoice x n y.guard y.program.value selector
        (Pulse.cost m+4*m) (upFee m) (fun z => z.rank M))) := by
  obtain ⟨k,h⟩ := uniform_serial
  refine ⟨degree k p,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  exact ⟨fun i => cover p two (lo i),fun M => cover p two (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.cover
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.uniform_memory
