namespace EGRotation
open Equiv.Perm

variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

theorem signed_next_tail (R : Rotation G) (tw : G.edgeSet→Bool) (s : Flag G) :
    (signedAdvance G R tw s).1.fst=s.1.snd := by
  obtain ⟨d,b⟩ := s
  change (if !(b ^^ tw (edgeLabel G d)) then R.ports.symm d.symm else R.ports d.symm).fst=d.snd
  split
  · have h := R.sameTail (R.ports.symm d.symm)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  · exact R.sameTail d.symm

theorem signed_next_turn (R : Rotation G) (tw : G.edgeSet→Bool) (s : Flag G) :
    (signedAdvance G R tw s).1.snd≠s.1.fst := by
  obtain ⟨d,b⟩ := s
  intro h
  have he : (signedAdvance G R tw (d,b)).1=d.symm :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (signed_next_tail G R tw (d,b)) h)
  change (if !(b ^^ tw (edgeLabel G d)) then R.ports.symm d.symm else R.ports d.symm)=d.symm at he
  split at he
  · exact R.move d.symm ((Equiv.symm_apply_eq _).mp he).symm
  · exact R.move d.symm he

noncomputable def traverse (R : Rotation G) (tw : G.edgeSet→Bool) : Flag G→Prop :=
  chosen (signedAdvance G R tw) (cross G tw)

theorem traverse_reverse (R : Rotation G) (tw : G.edgeSet→Bool) (x : Flag G) :
    traverse G R tw (cross G tw x) ↔ ¬traverse G R tw x :=
  chosen_reverse (signedAdvance G R tw) (cross G tw) (cross_involutive G tw)
    (reflection_not_same_face (signedAdvance G R tw) (cross G tw) (signed_reflection G R tw)
      (noFlagFixedByCross G tw) (noFlagCrossEqualsAdvance G R tw)) x

set_option maxHeartbeats 3000000 in
theorem chosen_edge_double (R : Rotation G) (tw : G.edgeSet→Bool) (e : G.edgeSet) :
    Nat.card {x : {x : Flag G // traverse G R tw x} // x.val.1.edge=e.val}=2 := by
  classical
  let A := {x : Flag G // x.1.edge=e.val}
  let B := {d : G.Dart // d.edge=e.val}
  let C := {x : Flag G // x.1.edge=e.val ∧ traverse G R tw x}
  let D := {x : {x : Flag G // traverse G R tw x} // x.val.1.edge=e.val}
  let all : A ≃ B × Bool := {
    toFun := fun x => (⟨x.val.1,x.property⟩,x.val.2)
    invFun := fun x => ⟨(x.1.val,x.2),x.1.property⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl }
  have ac : Nat.card A=4 := by
    rw [Nat.card_congr all,Nat.card_prod]
    have hb : Nat.card B=2 := Nat.card_eq_fintype_card.trans (each_edge_has_two_darts G e)
    have hb' : Nat.card Bool=2 := Nat.card_eq_fintype_card.trans rfl
    rw [hb,hb']
  let half := taggedChoice (cross G tw) (cross_involutive G tw) (traverse G R tw)
    (traverse_reverse G R tw) (fun s => s.1.edge)
    (fun s => s.1.edge_symm) e.val
  have hc := Nat.card_congr half
  change Nat.card A = Nat.card (C × Bool) at hc
  rw [Nat.card_prod,ac] at hc
  have hb : Nat.card Bool=2 := Nat.card_eq_fintype_card.trans rfl
  rw [hb] at hc
  let eqv : D ≃ C := {
    toFun := fun x => ⟨x.val.val,x.property,x.val.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.2⟩,x.property.1⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl }
  have heq : Nat.card D=Nat.card C := Nat.card_congr eqv
  have hc2 : Nat.card C=2 := by omega
  exact heq.trans hc2

set_option maxHeartbeats 3000000 in
noncomputable def signedData (R : Rotation G) (tw : G.edgeSet→Bool) :
    Labelled.Data G (S:={x : Flag G // traverse G R tw x}) := by
  classical
  let P := restricted (signedAdvance G R tw) (cross G tw) (signed_reflection G R tw)
  refine ⟨P,?_,fun x => x.val.1,?_,?_,?_⟩
  · intro x he
    have h := congrArg (fun x : {x : Flag G // traverse G R tw x} => x.val.1.fst) he
    have ht := signed_next_tail G R tw x.val
    exact x.val.1.fst_ne_snd (h.symm.trans ht)
  · intro x
    exact signed_next_tail G R tw x.val
  · intro x
    exact signed_next_turn G R tw x.val
  · exact chosen_edge_double G R tw

#print axioms signed_next_turn
#print axioms chosen_edge_double
#print axioms signedData
end EGRotation
