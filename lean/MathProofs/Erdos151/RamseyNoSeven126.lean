import MathProofs.Erdos151.RamseyBlankPartitionTests
import MathProofs.Erdos151.RamseyCrowdedNeighbors
import MathProofs.Erdos151.RamseyUnionSpare

/-! The last excess-seven combinations at 126 edges would force
both one and two as bounds in opposite directions on the number
of triple neighbors of a common row entry. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem no_seven126 (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 252)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 75) : False := by
  let r := residual_of_layer ok
  have h := of_layer r ok
  have mass_eq := r.mass_eq.trans m
  have p := seven_excess h mass_eq excess
  have s := ((blank_partition_pass h (covers_blanks ok) mass_eq.ge).2 mass_eq excess).1
  obtain ⟨K,J,heavy⟩ := crowded_sides p h s
  obtain ⟨a,b,ne,left,right,many,x,i,both,light⟩ := heavy.rows h
  have used := union_spare ok r mass_eq s ne left right many
  have := shared_neighbors h mass_eq p.size used i both
  omega

end Erdos151.MarkSums.TripleBlocks
