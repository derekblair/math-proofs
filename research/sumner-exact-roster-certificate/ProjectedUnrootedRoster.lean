import ActualRootedRoster
import SyntaxTree

namespace SumnerSignedRoster
open SumnerUnrooted

/-- The finite quotient of the complete rooted roster taken by the exact
unrooted/global-reversal key. The key definition uses classical choice. -/
noncomputable def projectedUnrootedRoster (n : Nat) : Finset Nat :=
  (rootedRoster n).image (fun t => canonicalKey (syntaxOrientedTree t))

theorem projectedRoster_sound (n k : Nat) (h : k ∈ projectedUnrootedRoster n) :
    ∃ t : Forest, Nat.card (Vertex t) = n ∧ canonicalKey (syntaxOrientedTree t) = k := by
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
  exact ⟨t,(vertex_card_eq_order t).trans (rootedRoster_exact n t |>.mp ht |>.1),he⟩

theorem projectedRoster_complete {V : Type*} [Finite V] (T : OrientedTree V) :
    canonicalKey T ∈ projectedUnrootedRoster (Nat.card V) := by
  obtain ⟨p⟩ := T.tree.isConnected.nonempty
  obtain ⟨t,⟨ht,R,_⟩,_⟩ := actual_rooted_unique_rep T p
  have e : DirIso T.arcs (syntaxOrientedTree t).arcs := ⟨R.vertices,R.arc_iff⟩
  have he := (canonicalKey_iff_iso_reverse T (syntaxOrientedTree t)).mpr (Or.inl ⟨e⟩)
  exact Finset.mem_image.mpr ⟨t,ht,he.symm⟩

/-- Exact equality of entries is equivalent to unrooted isomorphism or
reversal on every pair of represented semantic trees. -/
theorem projectedRoster_exact_equivalence {t u : Forest} :
    canonicalKey (syntaxOrientedTree t) = canonicalKey (syntaxOrientedTree u) ↔
      IsoOrReverse (syntaxOrientedTree t) (syntaxOrientedTree u) :=
  canonicalKey_iff_iso_reverse _ _

#print axioms projectedRoster_sound
#print axioms projectedRoster_complete
#print axioms projectedRoster_exact_equivalence
end SumnerSignedRoster
