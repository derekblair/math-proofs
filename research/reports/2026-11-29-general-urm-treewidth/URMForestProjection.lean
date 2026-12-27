import URMForestPresence
import URMForestParity

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
open URMForestLift.Reduction.Output (values)
variable {b v m : ℕ} (old T : Finset (Fin v)) (H : Finset (Fin m))
  (u : Fin v → ℕ) (w : Fin m → Weight)

/-- The old edge mask is full, even if the scan discarded occurrences.
The new mask is the set of names left after compression. -/
def vanished (d k : ℕ) : Output Bool :=
  let a := visibleAt old univ u w d k
  let z := visibleAt T H u w d k
  ⟨a.value && Bool.xor z.value true,a.gates+z.gates+2⟩

theorem vanished_gates (d k : ℕ) :
    (vanished old T H u w d k).gates = 2*((v+m)*(2*d+3)+1)+2 := by
  simp only [vanished,visibleAt_gates,two_mul]

theorem vanished_iff {d : ℕ} (hu : ∀ x, u x < 2^d) (hw : ∀ i, (ofLex (w i)).1 < 2^d)
    (k : ℕ) (hk : k < 2^d) :
    (vanished old T H u w d k).value = true ↔
      k ∈ values old univ u w \ values T H u w := by
  have flip (x : Bool) : Bool.xor x true = true ↔ ¬ x = true := by cases x <;> decide
  simp only [vanished,Bool.and_eq_true,flip,visibleAt_iff old univ u w hu hw k hk,
    visibleAt_iff T H u w hu hw k hk,mem_sdiff]

def projectionBit (b : ℕ) :=
  parityChain (vanished old T H u w (depth b)) (7*b+1+1)

def projectionPrice (b v m : ℕ) :=
  (7*b+1+1)*(2*((v+m)*(2*depth b+3)+1)+3)

theorem projectionBit_gates (b : ℕ) :
    (projectionBit old T H u w b).gates = projectionPrice b v m :=
  parityChain_gates (vanished old T H u w (depth b)) _
    (vanished_gates old T H u w (depth b)) (7*b+1+1)

/-- No inclusion hypothesis is needed. Repeated pins and inactive
padding are handled by the two membership tests on the same scale. -/
theorem projectionBit_spec (hu : ∀ x, u x ≤ 7*b+1) (hw : ∀ i, (ofLex (w i)).1 ≤ 7*b+1) :
    polarity (projectionBit old T H u w b).value =
      URMSignedRank.charge (values old univ u w) (values T H u w) := by
  have sub : values old univ u w \ values T H u w ⊆ range (7*b+1+1) := by
    intro k hk
    apply mem_range.mpr
    rcases mem_union.mp (mem_sdiff.mp hk).1 with left | right
    · obtain ⟨x,_,rfl⟩ := mem_image.mp left
      exact Nat.lt_succ_of_le (hu x)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp right
      exact Nat.lt_succ_of_le (hw i)
  have h := parityChain_spec (values old univ u w \ values T H u w)
    (vanished old T H u w (depth b)) (7*b+1+1)
    (fun k hk => vanished_iff old T H u w (d := depth b)
      (fun x => (hu x).trans_lt (capacity b)) (fun i => (hw i).trans_lt (capacity b))
      k ((Nat.le_of_lt_succ hk).trans_lt (capacity b)))
  rw [inter_eq_right.mpr sub] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.vanished_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.vanished_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.projectionBit_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.projectionBit_spec
