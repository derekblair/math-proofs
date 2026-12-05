import RosterCertificate
import LeafPeelKey

namespace SumnerSignedRoster
open SumnerUnrooted

/-- A selected key is the literal packed syntax of some actual root and
orientation. Decoding it preserves the full semantic orbit. -/
theorem selectedLiteral_decodes {V : Type*} [Finite V] (T : OrientedTree V) (S : V → Prop)
    (hs : ∃ p, S p) :
    ∃ u, decodePacked (Nat.card V) (selectedKey T S) = some u ∧
      canonicalKey T = canonicalKey (syntaxOrientedTree u) := by
  obtain ⟨b,p,_,hk⟩ := selectedKey_attains T S hs
  let t := chosenTerm (T.mode b) p
  let A := chosenModel (T.mode b) p
  obtain ⟨F⟩ := normalize_iso t
  have hcard : Nat.card V = order (normalize t) := by
    rw [← vertex_card_eq_order]
    exact Nat.card_congr (A.vertices.trans F.vertices.symm)
  refine ⟨normalize t, ?_, (canonicalKey_iff_iso_reverse _ _).mpr ?_⟩
  · rw [← hk, hcard]
    exact decode_order_packed (normalize t)
  · let N : DirIso (T.mode b).arcs (syntaxOrientedTree (normalize t)).arcs :=
      ⟨A.vertices.trans F.vertices.symm, fun x y => by
        refine (A.arc_iff x y).trans ?_
        simpa only [Equiv.apply_symm_apply] using
          (F.arc_iff (F.vertices.symm (A.vertices x)) (F.vertices.symm (A.vertices y))).symm⟩
    cases b
    · exact Or.inl ⟨N⟩
    · exact Or.inr ⟨N.reverse⟩

/-- All complete rooted terms mapped through the mathematical leaf-peeling
selector suffice to certify sparse key coverage. This does not evaluate the
optimized external generator or prove its key list contains that image. -/
theorem peeledKeyImage_covers {n : Nat} {rows : Finset Nat}
    (included : ∀ t ∈ rootedRoster n, peeledKey (syntaxOrientedTree t) ∈ rows) :
    OrbitCovered n rows := by
  intro q hq
  obtain ⟨t,ht,hq⟩ := Finset.mem_image.mp hq
  let T := syntaxOrientedTree t
  obtain ⟨u,hd,hu⟩ := selectedLiteral_decodes T _ (peeledCenters_nonempty T.tree)
  have hc := (vertex_card_eq_order t).trans ((rootedRoster_exact n t).mp ht).1
  exact ⟨peeledKey T, included t ht, u, hc ▸ hd, hu.symm.trans hq⟩

#print axioms selectedLiteral_decodes
#print axioms peeledKeyImage_covers
end SumnerSignedRoster
