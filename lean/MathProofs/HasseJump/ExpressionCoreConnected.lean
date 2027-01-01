import MathProofs.HasseJump.ExpressionLocalAdaptive

/-! # Connectivity after taking the profile quotient of a Hasse component

The preimage of a component of the quotient is closed under Hasse
adjacency in the original order. A nonempty preimage therefore contains
the entire original component. Empty component indices are allowed.
-/

namespace HasseJump.Clique.Search.Cores
open HasseTreedepth Param Frontier.Exact.Blocks

def Connected (p : Poset) :=
  ∀ x y : Fin p.code.N, label p x.val = label p y.val

theorem connected (p : Poset) (i : ℕ) :
    Connected (Profiles.quotient (Parts.part p i)) := by
  let q := Parts.part p i
  let mark (a : Fin q.code.N) := label (Profiles.quotient q) (Profiles.project q a).val
  intro x y
  obtain ⟨a,rfl⟩ := Profiles.onto q x
  obtain ⟨b,rfl⟩ := Profiles.onto q y
  let R := (Finset.univ.filter fun c : Fin q.code.N => mark a = mark c).image (Parts.name p i)
  have sub : R ⊆ group p i := by
    intro u hu
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hu
    exact (mem_group p i _).mpr (Parts.name_label p i c)
  have closed : ∀ u ∈ R, ∀ v, HasseAdj p.code.rel u v → v ∈ R := by
    intro u hu v e
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨z,rfl⟩ := Parts.locate p i v ((label_edge p e).symm.trans (Parts.name_label p i c))
    have adj : HasseAdj (Profiles.quotient q).code.rel
        (Profiles.project q c) (Profiles.project q z) := by
      rcases e with l | r
      · exact .inl ((Profiles.covers_iff q c z).mpr ((Parts.covers p i c z).mpr l))
      · exact .inr ((Profiles.covers_iff q z c).mpr ((Parts.covers p i z c).mpr r))
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hc).2.trans (label_edge _ adj)⟩,rfl⟩
  have ne : R.Nonempty := ⟨Parts.name p i a,Finset.mem_image.mpr
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩⟩
  have hb : Parts.name p i b ∈ R := by
    rw [← closed_eq p sub closed ne]
    exact (mem_group p i _).mpr (Parts.name_label p i b)
  obtain ⟨c,hc,eq⟩ := Finset.mem_image.mp hb
  have same : mark a = mark c := (Finset.mem_filter.mp hc).2
  exact same.trans (congrArg mark (Parts.inj p i eq))

end HasseJump.Clique.Search.Cores
