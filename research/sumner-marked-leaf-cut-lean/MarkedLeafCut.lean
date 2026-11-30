import TreeAttachment
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

open scoped BigOperators

namespace SumnerMarked
open SimpleGraph SumnerTree
variable {V : Type*} {G : SimpleGraph V}

abbrev ParentCore (p : V) : Set V := {p}
abbrev Out (G : SimpleGraph V) (p : V) := G.induce (ParentCore p)ᶜ
abbrev Component (G : SimpleGraph V) (p : V) := (Out G p).ConnectedComponent

theorem core_connected (p : V) : (G.induce (ParentCore p)).Connected := by
  refine {preconnected := fun a b => ?_, nonempty := ⟨⟨p, rfl⟩⟩}
  have eq : a = b := Subtype.ext (a.property.trans b.property.symm)
  subst b
  exact Reachable.refl _

noncomputable def attachment (p : V) (ht : G.IsTree) (C : Component G p) : ↑C.supp :=
  (Classical.choose (indexedAttachment (ParentCore p) ht (core_connected p) C)).2

theorem attachment_adj (p : V) (ht : G.IsTree) (C : Component G p) :
    G.Adj p (attachment p ht C).val.val := by
  let w := Classical.choose (indexedAttachment (ParentCore p) ht (core_connected p) C)
  have h := (Classical.choose_spec (indexedAttachment (ParentCore p) ht (core_connected p) C)).1
  have hp : w.1.val = p := w.1.property
  change G.Adj p w.2.val.val
  change G.Adj w.1.val w.2.val.val at h
  rw [hp] at h
  exact h

theorem attachment_unique (p : V) (ht : G.IsTree) (C : Component G p) (x : C.supp)
    (hx : G.Adj p x.val.val) : x = attachment p ht C :=
  congrArg Prod.snd ((Classical.choose_spec
    (indexedAttachment (ParentCore p) ht (core_connected p) C)).2 (⟨p,rfl⟩,x) hx)

def outsideNeighbor {p : V} (x : G.neighborSet p) : ↑(ParentCore p)ᶜ :=
  ⟨x.val, fun hx => x.property.ne (Set.mem_singleton_iff.mp hx).symm⟩

def neighborComponent (p : V) (x : G.neighborSet p) : Component G p :=
  (Out G p).connectedComponentMk (outsideNeighbor x)

/-- A parent neighbor uniquely indexes the rooted connected component in
the complement whose attachment is precisely that neighbor. -/
noncomputable def neighborsEquivComponents (p : V) (ht : G.IsTree) :
    G.neighborSet p ≃ Component G p where
  toFun := neighborComponent p
  invFun C := ⟨(attachment p ht C).val.val, attachment_adj p ht C⟩
  left_inv x := by
    apply Subtype.ext
    have he := attachment_unique p ht (neighborComponent p x)
      ⟨outsideNeighbor x, rfl⟩ x.property
    exact (congrArg (fun a => a.val.val) he).symm
  right_inv C := by
    have e := (attachment p ht C).property
    change (Out G p).connectedComponentMk (attachment p ht C).val = C
    exact e

theorem attachment_at_neighbor (p : V) (ht : G.IsTree) (x : G.neighborSet p) :
    (attachment p ht (neighborComponent p x)).val.val = x.val :=
  congrArg Subtype.val ((neighborsEquivComponents p ht).left_inv x)

theorem rooted_component_tree (p : V) (ht : G.IsTree) (C : Component G p) :
    C.toSimpleGraph.IsTree :=
  ⟨C.connected_toSimpleGraph, (ht.IsAcyclic.induce (ParentCore p)ᶜ).induce C.supp⟩

/-- The mark is a leaf whose only neighbor is its specified parent. -/
def MarkedLeaf (G : SimpleGraph V) (p mark : V) : Prop :=
  ∀ x, G.Adj mark x ↔ x = p

def markedNeighbor {p mark : V} (h : MarkedLeaf G p mark) : G.neighborSet p :=
  ⟨mark, ((h p).mpr rfl).symm⟩

def markedComponent {p mark : V} (h : MarkedLeaf G p mark) : Component G p :=
  neighborComponent p (markedNeighbor h)

private theorem isolated_walk_end {U : Type*} {H : SimpleGraph U} {m y : U}
    (hi : ∀ z, ¬ H.Adj m z) (w : H.Walk m y) : y = m := by
  cases w with
  | nil => rfl
  | @cons _ z _ h _ => exact (hi z h).elim

theorem marked_component_singleton {p mark : V} (h : MarkedLeaf G p mark)
    (x : (markedComponent h).supp) : x.val.val = mark := by
  let m := outsideNeighbor (markedNeighbor h)
  have hM : m ∈ (markedComponent h).supp := rfl
  have hi : ∀ z, ¬ (Out G p).Adj m z := by
    intro z hz
    have hp : z.val = p := (h z.val).mp hz
    exact z.property (Set.mem_singleton_iff.mpr hp)
  obtain ⟨w⟩ := (markedComponent h).reachable_of_mem_supp hM x.property
  exact congrArg Subtype.val (isolated_walk_end hi w)

theorem marked_component_subsingleton {p mark : V} (h : MarkedLeaf G p mark) :
    Subsingleton ↑(markedComponent h).supp := by
  constructor
  intro x y
  exact Subtype.ext (Subtype.ext
    ((marked_component_singleton h x).trans (marked_component_singleton h y).symm))

/-- The definition allows either sign on the marked leaf's incident edge. -/
def Opposite (arc : V → V → Prop) (p mark v : V) : Prop :=
  (arc p mark ∧ arc v p) ∨ (arc mark p ∧ arc p v)

abbrev OppositeNeighbors (arc : V → V → Prop) (G : SimpleGraph V) (p mark : V) :=
  { x : G.neighborSet p // Opposite arc p mark x.val }

abbrev OppositeComponents (arc : V → V → Prop) (p mark : V) (ht : G.IsTree) :=
  { C : Component G p // Opposite arc p mark (attachment p ht C).val.val }

noncomputable def oppositeEquiv (arc : V → V → Prop) (p mark : V) (ht : G.IsTree) :
    OppositeNeighbors arc G p mark ≃ OppositeComponents arc p mark ht :=
  (neighborsEquivComponents p ht).subtypeEquiv (fun x => by
    change Opposite arc p mark x.val ↔
      Opposite arc p mark (attachment p ht (neighborComponent p x)).val.val
    rw [attachment_at_neighbor])

theorem opposite_count [Finite V] (arc : V → V → Prop) (p mark : V) (ht : G.IsTree)
    (d : Nat) (hd : Nat.card (OppositeNeighbors arc G p mark) = d) :
    Nat.card (OppositeComponents arc p mark ht) = d :=
  (Nat.card_congr (oppositeEquiv arc p mark ht)).symm.trans hd

theorem marked_is_not_opposite (arc : V → V → Prop) {p mark : V} (ht : G.IsTree)
    (h : MarkedLeaf G p mark) (anti : ∀ {x y}, arc x y → ¬ arc y x) :
    ¬ Opposite arc p mark (attachment p ht (markedComponent h)).val.val := by
  rw [show (attachment p ht (markedComponent h)).val.val = mark from
    attachment_at_neighbor p ht (markedNeighbor h)]
  rintro (⟨a,b⟩ | ⟨a,b⟩) <;> exact anti a b

noncomputable def oppositeIndex [Finite V] (arc : V → V → Prop) (p mark : V)
    (ht : G.IsTree) (d : Nat) (hd : Nat.card (OppositeNeighbors arc G p mark) = d) :
    Fin d ≃ OppositeComponents arc p mark ht := by
  classical
  letI : Fintype (OppositeNeighbors arc G p mark) := Fintype.ofFinite _
  letI : Fintype (OppositeComponents arc p mark ht) :=
    Fintype.ofEquiv _ (oppositeEquiv arc p mark ht)
  exact (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    exact opposite_count arc p mark ht d hd)).symm

theorem marked_component_card_one {p mark : V} (h : MarkedLeaf G p mark) :
    Nat.card ↑(markedComponent h).supp = 1 := by
  letI := marked_component_subsingleton h
  letI : Nonempty ↑(markedComponent h).supp := ⟨⟨outsideNeighbor (markedNeighbor h), rfl⟩⟩
  exact Nat.card_unique

def SameSign (arc : V → V → Prop) (p mark v : V) : Prop :=
  (arc p mark ∧ arc p v) ∨ (arc mark p ∧ arc v p)

theorem component_sign_class (arc : V → V → Prop) {p mark : V} (h : MarkedLeaf G p mark)
    (ht : G.IsTree) (C : Component G p)
    (cover : ∀ {x y}, G.Adj x y → arc x y ∨ arc y x)
    (anti : ∀ {x y}, arc x y → ¬ arc y x) :
    SameSign arc p mark (attachment p ht C).val.val ↔
      ¬ Opposite arc p mark (attachment p ht C).val.val := by
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩) (⟨c,d⟩ | ⟨c,d⟩)
    · exact anti b d
    · exact anti a c
    · exact anti a c
    · exact anti b d
  · intro ho
    rcases cover (markedNeighbor h).property with hm | hm <;>
      rcases cover (attachment_adj p ht C) with hc | hc
    · exact Or.inl ⟨hm,hc⟩
    · exact (ho (Or.inl ⟨hm,hc⟩)).elim
    · exact (ho (Or.inr ⟨hm,hc⟩)).elim
    · exact Or.inr ⟨hm,hc⟩

abbrev CutVertices (G : SimpleGraph V) (p : V) :=
  (ParentCore p) ⊕ (Σ C : Component G p, ↑C.supp)

/-- Rooted component assembly: use their internal oriented relations and
just one oriented edge from/to the parent at each recorded attachment. -/
def Rejoin (arc : V → V → Prop) (p : V) (ht : G.IsTree) :
    CutVertices G p → CutVertices G p → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr ⟨C,x⟩ =>
      x = attachment p ht C ∧ arc p (attachment p ht C).val.val
  | .inr ⟨C,x⟩, .inl _ =>
      x = attachment p ht C ∧ arc (attachment p ht C).val.val p
  | .inr ⟨C,x⟩, .inr ⟨D,y⟩ =>
      C = D ∧ arc x.val.val y.val.val

/-- The reconstructed orientation is exactly the original one, up to the
explicit vertex equivalence. Branches have no hidden cross-edges. -/
theorem rejoin_exact (arc : V → V → Prop) (p : V) (ht : G.IsTree)
    (sound : ∀ {x y}, arc x y → G.Adj x y)
    (x y : CutVertices G p) :
    Rejoin arc p ht x y ↔
      arc ((decomposeVertices (G := G) (ParentCore p)).symm x)
          ((decomposeVertices (G := G) (ParentCore p)).symm y) := by
  rcases x with x | ⟨C,x⟩ <;> rcases y with y | ⟨D,y⟩
  · change False ↔ arc x.val y.val
    have hx : x.val = p := x.property
    have hy : y.val = p := y.property
    rw [hx,hy]
    exact ⟨False.elim, fun h => G.loopless p (sound h)⟩
  · change (y = attachment p ht D ∧ arc p (attachment p ht D).val.val) ↔ arc x.val y.val.val
    have hx : x.val = p := x.property
    rw [hx]
    constructor
    · rintro ⟨rfl,h⟩; exact h
    · intro h
      have hh := attachment_unique p ht D y (sound h)
      exact ⟨hh, hh ▸ h⟩
  · change (x = attachment p ht C ∧ arc (attachment p ht C).val.val p) ↔ arc x.val.val y.val
    have hy : y.val = p := y.property
    rw [hy]
    constructor
    · rintro ⟨rfl,h⟩; exact h
    · intro h
      have hh := attachment_unique p ht C x (sound h).symm
      exact ⟨hh, hh ▸ h⟩
  · change (C = D ∧ arc x.val.val y.val.val) ↔ arc x.val.val y.val.val
    exact ⟨And.right, fun h => ⟨Classical.byContradiction
      (fun hne => indexedNoCross (ParentCore p) hne x y (sound h)), h⟩⟩

abbrev OtherSame (arc : V → V → Prop) {p mark : V} (h : MarkedLeaf G p mark)
    (ht : G.IsTree) :=
  { C : Component G p // C ≠ markedComponent h ∧
    ¬ Opposite arc p mark (attachment p ht C).val.val }

/-- Every component appears exactly once: one of d opposite attachments,
the unique marked singleton, or an additional same-sign attachment. -/
noncomputable def signedComponentSplit [Finite V] (arc : V → V → Prop) {p mark : V}
    (h : MarkedLeaf G p mark) (ht : G.IsTree)
    (anti : ∀ {x y}, arc x y → ¬ arc y x)
    (d : Nat) (hd : Nat.card (OppositeNeighbors arc G p mark) = d) :
    Component G p ≃ Fin d ⊕ (Unit ⊕ OtherSame arc h ht) := by
  classical
  let os : Set (Component G p) := { C | Opposite arc p mark (attachment p ht C).val.val }
  have hmark : markedComponent h ∈ osᶜ := marked_is_not_opposite arc ht h anti
  let middle : ↑osᶜ ≃ Unit ⊕ OtherSame arc h ht :=
  { toFun := fun C => if hh : C.val = markedComponent h then .inl () else
      .inr ⟨C.val, hh, C.property⟩
    invFun := fun w => match w with
      | .inl _ => ⟨markedComponent h, hmark⟩
      | .inr C => ⟨C.val, C.property.2⟩
    left_inv := by
      intro C
      by_cases hm : C.val = markedComponent h
      · simp only [dif_pos hm]
        exact Subtype.ext hm.symm
      · simp [hm]
    right_inv := by
      rintro (_ | C)
      · simp
      · simp [C.property.1] }
  exact (Equiv.sumCompl os).symm.trans
    (Equiv.sumCongr (oppositeIndex arc p mark ht d hd).symm middle)

/-- Vertex budget for the actual rooted branches, including the marked one. -/
theorem component_vertex_budget [Finite V] (p : V)
    [Fintype (Component G p)] :
    Nat.card V = 1 + ∑ C : Component G p, Nat.card ↑C.supp := by
  haveI : Subsingleton ↑(ParentCore p) := ⟨fun a b =>
    Subtype.ext (a.property.trans b.property.symm)⟩
  haveI : Nonempty ↑(ParentCore p) := ⟨⟨p, rfl⟩⟩
  have hh := Nat.card_congr (decomposeVertices (G := G) (ParentCore p))
  have hu : Nat.card ↑(ParentCore p) = 1 := Nat.card_unique
  rw [Nat.card_sum, hu, Nat.card_sigma] at hh
  exact hh

/-- Each retained rooted component is strictly smaller, as needed for recursion
on the original tree order. -/
theorem component_order_lt [Finite V] (p : V) [Fintype (Component G p)]
    (C : Component G p) : Nat.card ↑C.supp < Nat.card V := by
  rw [component_vertex_budget (G := G) p]
  have hh : Nat.card ↑C.supp ≤ ∑ D : Component G p, Nat.card ↑D.supp :=
    Finset.single_le_sum (f := fun D => Nat.card ↑D.supp) (fun D _ => Nat.zero_le _)
      (Finset.mem_univ C)
  omega

#print axioms signedComponentSplit
#print axioms component_vertex_budget
#print axioms component_order_lt
#print axioms oppositeIndex
#print axioms marked_component_card_one
#print axioms component_sign_class
#print axioms rejoin_exact
#print axioms neighborsEquivComponents
#print axioms rooted_component_tree
#print axioms marked_component_singleton
#print axioms opposite_count
#print axioms marked_is_not_opposite
end SumnerMarked
