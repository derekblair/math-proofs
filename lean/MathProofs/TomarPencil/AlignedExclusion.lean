import MathProofs.TomarPencil.GridCoverage

/-! The parallel rejection problem and its consequences for arbitrary
axes, without a pencil or a concentration assumption. -/
namespace TomarPencil
open Finset

section Rejection
variable {P L : Type*} [DecidableEq P] [DecidableEq L]

theorem uniformSeven : UniformSeven P L := uniform_iff_seven.mp uniformCases

theorem cliqueCases : CliqueCases P L := cliques_of_uniform uniformCases

theorem packingCases : PackingCases P L := packing_of_cliques cliqueCases

theorem parallelCases : ParallelCases P L := cliques_iff_parallel.mp cliqueCases

/-- A skeleton that avoids rejection is already regular. -/
theorem TD.Skeleton.reject_aligned {T : TD P L} {S : T.Skeleton}
    (h : S.AlignedTriplet) : S.Rejected := by
  by_contra n
  exact n (aligned_of_parallel parallelCases T S h (regular_of_not_rejected n))

theorem TD.Extension.no_aligned_triplet {T : TD P L} (E : T.Extension) :
    ¬ E.toSkeleton.AlignedTriplet :=
  fun h => TD.Skeleton.no_extension (TD.Skeleton.reject_aligned h) E rfl

end Rejection

namespace Axis
variable {P L : Type*} [DecidableEq P] {A : Arc P L} (F : Axis A)

/-- A fifth plane through the axis cannot occur. Its point off the axis
belongs to a covering plane, which already shares the four axis points. -/
theorem mem_of_contains {X : Finset P} (closed : A.Closed X) (sub : A.block F.line ⊆ X) :
    X ∈ F.planes := by
  obtain ⟨x,hx,n⟩ := not_subset.mp (show ¬ X ⊆ A.block F.line from by
    intro h
    have k := card_le_card h
    rw [closed.size,A.block_card F.sec] at k
    contradiction)
  obtain ⟨Y,hy,xy⟩ := F.cover _ (closed.sub hx)
  by_cases e : X = Y
  · exact e.symm ▸ hy
  have eq := Arc.meet_eq closed (F.closed _ hy) e (A.block_card F.sec) sub (F.common _ hy)
  exact (n (eq ▸ (mem_inter.mpr ⟨hx,xy⟩ : x ∈ X ∩ Y))).elim

/-- Distinct axes are disjoint on the arc. If they meet, the first
cover contains a plane on the second line. It must belong to both
covers, producing an aligned triplet in an actual extension. -/
theorem disjoint (G : Axis A) (ne : F.line ≠ G.line) :
    Disjoint (A.block F.line) (A.block G.line) := by
  classical
  apply disjoint_left.mpr
  intro o h k
  obtain ⟨X,hX,g⟩ := F.contains_line h k G.sec
  have gx := G.mem_of_contains (F.closed _ hX) g
  exact F.extension.no_aligned_triplet
    ⟨o,h,F.crossing_with G h k ne hX gx (F.straight h)⟩

end Axis
end TomarPencil
