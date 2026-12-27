import MathProofs.Erdos151.RamseyCrowdedNeighbors
import MathProofs.Erdos151.RamseyUnionSpare

/-! Seven triples cannot use just two complementary partitions if
every double fits on a side. The edge count is unrestricted. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem seven_cover (ok : layerTest 9 6 30 118 134 X L false = true)
    (size : (triples L).card = 7) {x y : Point}
    (i : x ∈ triples L) (j : y ∈ triples L) (out : y ∉ block L (L x))
    (full : block L (L x) ∪ block L (L y) = triples L)
    (cover : SideCover L (L x) (L y)) : False := by
  let r := residual_of_layer ok
  have h := of_layer r ok
  obtain ⟨K,J,heavy⟩ := orient_seven size i j out full cover
  obtain ⟨a,b,ne,left,right,many,z,u,both,light⟩ := heavy.rows h
  have := cover.bound h (mem_triple.mp i) (mem_triple.mp j)
  have := union_charge ok r ne left right many
  have := shared_degree h size (a := a) (b := b) (by omega) u both
  omega

end Erdos151.MarkSums.TripleBlocks
