namespace EGRotation
open EGCellCounts
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]

noncomputable def Rotation.boundaries (R : Rotation G) : Face (advance G R) → List V :=
  rings (advance G R) (fun d : G.Dart => d.fst)

noncomputable def Rotation.darts (R : Rotation G) : Slot (R.boundaries G) ≃ G.Dart :=
  fromRingSlots (advance G R) (fun d : G.Dart => d.fst) (advance_moves G R)

theorem Rotation.ring_occurrence (R : Rotation G) (s : Slot (R.boundaries G)) :
    slotPair (R.boundaries G) s = (R.darts G s).toProd := by
  let p := advance G R
  let z : G.Dart→V := (fun d : G.Dart => d.fst)
  let g := R.darts G
  rw [slotPair_vertices]
  change (vertex (rings p z) s,vertex (rings p z) (step (rings p z) s)) = _
  rw [label_slot p z (advance_moves G R),label_slot p z (advance_moves G R),
      slot_successor p z (advance_moves G R)]
  change ((g s).fst,(advance G R (g s)).fst) = (g s).toProd
  rw [advance_tail]

theorem Rotation.boundary_adjacency (R : Rotation G) :
    ∀ i a b, (a,b)∈pairs (R.boundaries G i) → G.Adj a b := by
  intro i a b h
  obtain ⟨k,hk,he⟩ := List.getElem_of_mem h
  let s : Slot (R.boundaries G) := ⟨i,⟨k,by simpa only [pairs_length] using hk⟩⟩
  have hs : slotPair (R.boundaries G) s = (a,b) := he
  rw [R.ring_occurrence G] at hs
  have h := (R.darts G s).adj
  rw [show (R.darts G s).fst=a from congrArg Prod.fst hs,
      show (R.darts G s).snd=b from congrArg Prod.snd hs] at h
  exact h

theorem Rotation.boundary_nonbacktracking (R : Rotation G) :
    ∀ s, vertex (R.boundaries G) ((step (R.boundaries G)).symm s) ≠
           vertex (R.boundaries G) (step (R.boundaries G) s) := by
  intro s h
  let p := advance G R
  let z : G.Dart → V := (fun d : G.Dart => d.fst)
  let t := (step (R.boundaries G)).symm s
  let g := R.darts G
  have h1 : p (g t)=g s := by
    calc
      p (g t) = g (step (R.boundaries G) t) :=
        (slot_successor p z (advance_moves G R) t).symm
      _ = g s := congrArg g ((step (R.boundaries G)).apply_symm_apply s)
  have h2 : p (g s)=g (step (R.boundaries G) s) :=
    (slot_successor p z (advance_moves G R) s).symm
  change vertex (rings p z) t = vertex (rings p z) (step (rings p z) s) at h
  rw [label_slot p z (advance_moves G R),label_slot p z (advance_moves G R)] at h
  change (g t).fst=(g (step (R.boundaries G) s)).fst at h
  apply advance_does_not_turn_back G R (g t)
  change (p (g t)).snd = (g t).fst
  rw [h1,← advance_tail G R (g s),h2]
  exact h.symm

theorem Rotation.two_boundary_occurrences (R : Rotation G) (e : G.edgeSet) :
    Fintype.card {s : Slot (R.boundaries G) //
      slotEdge G (R.boundaries G) (R.boundary_adjacency G) s=e}=2 := by
  classical
  let g := R.darts G
  have same (s : Slot (R.boundaries G)) :
      slotEdge G (R.boundaries G) (R.boundary_adjacency G) s=e ↔ (g s).edge=e.val := by
    rw [Subtype.ext_iff]
    change Sym2.mk (slotPair (R.boundaries G) s)=_ ↔ _
    rw [R.ring_occurrence G]
    rfl
  let f : {s : Slot (R.boundaries G) //
      slotEdge G (R.boundaries G) (R.boundary_adjacency G) s=e} ≃
      {d : G.Dart // d.edge=e.val} :=
    (Equiv.subtypeEquivRight same).trans (Equiv.subtypeEquiv g fun _ => Iff.rfl)
  exact (Fintype.card_congr f).trans (each_edge_has_two_darts G e)

#print axioms Rotation.ring_occurrence
#print axioms Rotation.boundary_nonbacktracking
#print axioms Rotation.two_boundary_occurrences
end EGRotation
