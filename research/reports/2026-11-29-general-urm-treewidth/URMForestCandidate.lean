import URMForestFirstName
import URMForestDegree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

/-- Scan the whole vertex array in increasing name order. -/
def nextVertex (z : Frame v m d) (a : Bus v) : Output (Bool × Bus d) :=
  let h := eligible z a
  let x := firstName d (fun i => (h i).value)
  ⟨x.value,(∑ i, (h i).gates)+x.gates⟩

def vertexPrice (v m d : ℕ) := v*eligiblePrice m d + firstPrice v d

theorem nextVertex_gates (z : Frame v m d) (a : Bus v) :
    (nextVertex z a).gates = vertexPrice v m d := by
  simp only [nextVertex,eligible_gates,firstName_gates,sum_const,card_univ,
    nsmul_eq_mul,Nat.cast_id,Fintype.card_fin,vertexPrice]

theorem nextVertex_none (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (h : ¬ (URMForestLift.Reduction.candidates t T).Nonempty) :
    (nextVertex (frameOf d t) (maskBits T)).value = nameCommand d (none : Option (Fin v)) := by
  refine firstName_none d (fun x => (eligible (frameOf d t) (maskBits T) x).value) ?_
  exact fun x hx => h ⟨x,(eligible_iff hv hm t T x).mp hx⟩

theorem nextVertex_some (hv : v < 2^d) (hm : m < 2^d) (t : SmallTree v m)
    (T : Finset (Fin v)) (h : (URMForestLift.Reduction.candidates t T).Nonempty) :
    (nextVertex (frameOf d t) (maskBits T)).value =
      nameCommand d (some ((URMForestLift.Reduction.candidates t T).min' h)) := by
  refine firstName_some d (fun x => (eligible (frameOf d t) (maskBits T) x).value)
    ((URMForestLift.Reduction.candidates t T).min' h) ?_ ?_
  · exact (eligible_iff hv hm t T _).mpr (min'_mem _ h)
  · exact fun x hx => min'_le _ _ ((eligible_iff hv hm t T x).mp hx)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextVertex_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextVertex_none
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.nextVertex_some
