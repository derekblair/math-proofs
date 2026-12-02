import Mathproofs.Combinatorics.TournamentDiameterFourPureOriginalLabels

/-! Original-label diameter-four case assembly. The one outstanding mixed
    placement is an explicit premise here, not an unconditional result. -/
namespace Sumner.DiameterFour

open Sumner.MedianOrders

variable {D V : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]

/-- An actual signed aligned leaf, with the center and all leaf multiplicities
    in the original rooted-tree encoding. -/
def EncodedAligned {G : SimpleGraph D} {c : D} (R : RootedLeafCore G c)
    (A : D → D → Prop) (E : EncodedRootedWings A R.core) : Prop :=
  ∃ k : ↥R.core,
    (k.val = c ∧ 0 < E.inCount k + E.outCount k) ∨
    (A k.val c ∧ 0 < E.inCount k) ∨ (A c k.val ∧ 0 < E.outCount k)

/-- Once the mixed aligned branch has been embedded, this theorem handles
    every genuine finite source tree of diameter at most four. No indexing,
    exact host size or starting center is assumed. -/
theorem diameter_four_with_mixed_bridge {G : SimpleGraph D}
    (tree : G.IsTree) (diameter : G.diam ≤ 4) (order : 2 ≤ Fintype.card D)
    (A : D → D → Prop) (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (B : V → V → Prop) [DecidableRel B] (T : Tournament B)
    (host : Finset V) (budget : 2 * Fintype.card D - 2 ≤ host.card)
    (mixed : ∀ {c : D} (R : RootedLeafCore G c) (E : EncodedRootedWings A R.core),
      (∃ k : ↥R.core, A k.val c) → (∃ k : ↥R.core, A c k.val) →
      EncodedAligned R A E →
      ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val) :
    ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val := by
  classical
  obtain ⟨c,R,E,_,shape⟩ := encode_oriented_diameter_four tree diameter A orient asymm
  by_cases noArm : ∀ k : ↥R.core, k.val = c
  · have star (u : D) : u = c ∨ G.Adj c u := by
      by_cases hu : u ∈ R.core
      · exact Or.inl (noArm ⟨u,hu⟩)
      · have he : R.parent u = c := noArm ⟨R.parent u,R.parentIn u hu⟩
        exact Or.inr (((R.leafEdge u hu c).mpr he.symm).symm)
    exact original_signed_star_into_tournament tree A orient asymm c star order B T host budget
  · have arm : ∃ k : ↥R.core, k.val ≠ c := not_forall.mp noArm
    by_cases allOut : ∀ k : ↥R.core, k.val = c ∨ A c k.val
    · exact original_pure_into_tournament R A E orient asymm true
        (fun k h => (allOut k).resolve_left h) arm B T host budget
    by_cases allIn : ∀ k : ↥R.core, k.val = c ∨ A k.val c
    · exact original_pure_into_tournament R A E orient asymm false
        (fun k h => (allIn k).resolve_left h) arm B T host budget
    have coreAdj (k : ↥R.core) (h : k.val ≠ c) : G.Adj c k.val :=
      (R.coreEdge c R.center k.val k.property).mpr ⟨Or.inl rfl,h.symm⟩
    have enter : ∃ k : ↥R.core, A k.val c := by
      by_contra h
      apply allOut
      intro k
      by_cases hk : k.val = c
      · exact Or.inl hk
      · rcases (orient c k.val).mp (coreAdj k hk) with out | inn
        · exact Or.inr out
        · exact (h ⟨k,inn⟩).elim
    have leave : ∃ k : ↥R.core, A c k.val := by
      by_contra h
      apply allIn
      intro k
      by_cases hk : k.val = c
      · exact Or.inl hk
      · rcases (orient c k.val).mp (coreAdj k hk) with out | inn
        · exact (h ⟨k,out⟩).elim
        · exact Or.inr inn
    rcases shape with o | i | al | cr
    · exact (allOut o).elim
    · exact (allIn i).elim
    · exact mixed R E enter leave al
    · exact original_fully_crossed_into_tournament R A E orient asymm arm
        cr.1 cr.2.1 cr.2.2 B T host budget

#print axioms Sumner.DiameterFour.diameter_four_with_mixed_bridge
end Sumner.DiameterFour
