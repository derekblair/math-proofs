namespace EGRotation
namespace Labelled
open EGCellCounts
variable {V S : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
  [Fintype S] [DecidableEq S]
structure Data where
  next : Equiv.Perm S
  fixedFree : ∀ s, next s ≠ s
  dart : S→G.Dart
  tail : ∀ s, (dart (next s)).fst=(dart s).snd
  turn : ∀ s, (dart (next s)).snd≠(dart s).fst
  two : ∀ e : G.edgeSet, Nat.card {s : S // (dart s).edge=e.val}=2

noncomputable def Data.boundaries (R : Data G (S:=S)) : Face (R.next) → List V :=
  rings (R.next) (fun s => (R.dart s).fst)

noncomputable def Data.darts (R : Data G (S:=S)) : Slot (R.boundaries G) ≃ S :=
  fromRingSlots (R.next) (fun s => (R.dart s).fst) R.fixedFree

theorem Data.ring_occurrence (R : Data G (S:=S)) (s : Slot (R.boundaries G)) :
    slotPair (R.boundaries G) s = (R.dart (R.darts G s)).toProd := by
  let p := R.next
  let z : S→V := (fun s => (R.dart s).fst)
  let g := R.darts G
  rw [slotPair_vertices]
  change (vertex (rings p z) s,vertex (rings p z) (step (rings p z) s)) = _
  rw [label_slot p z R.fixedFree,label_slot p z R.fixedFree,
      slot_successor p z R.fixedFree]
  change ((R.dart (g s)).fst,(R.dart (R.next (g s))).fst) = (R.dart (g s)).toProd
  rw [R.tail]

theorem Data.boundary_adjacency (R : Data G (S:=S)) :
    ∀ i a b, (a,b)∈pairs (R.boundaries G i) → G.Adj a b := by
  intro i a b h
  obtain ⟨k,hk,he⟩ := List.getElem_of_mem h
  let s : Slot (R.boundaries G) := ⟨i,⟨k,by simpa only [pairs_length] using hk⟩⟩
  have hs : slotPair (R.boundaries G) s = (a,b) := he
  rw [R.ring_occurrence G] at hs
  have h := (R.dart (R.darts G s)).adj
  rw [show (R.dart (R.darts G s)).fst=a from congrArg Prod.fst hs,
      show (R.dart (R.darts G s)).snd=b from congrArg Prod.snd hs] at h
  exact h

theorem Data.boundary_nonbacktracking (R : Data G (S:=S)) :
    ∀ s, vertex (R.boundaries G) ((step (R.boundaries G)).symm s) ≠
           vertex (R.boundaries G) (step (R.boundaries G) s) := by
  intro s h
  let p := R.next
  let z : S → V := (fun s => (R.dart s).fst)
  let t := (step (R.boundaries G)).symm s
  let g := R.darts G
  have h1 : p (g t)=g s := by
    calc
      p (g t) = g (step (R.boundaries G) t) :=
        (slot_successor p z R.fixedFree t).symm
      _ = g s := congrArg g ((step (R.boundaries G)).apply_symm_apply s)
  have h2 : p (g s)=g (step (R.boundaries G) s) :=
    (slot_successor p z R.fixedFree s).symm
  change vertex (rings p z) t = vertex (rings p z) (step (rings p z) s) at h
  rw [label_slot p z R.fixedFree,label_slot p z R.fixedFree] at h
  change (R.dart (g t)).fst=(R.dart (g (step (R.boundaries G) s))).fst at h
  apply R.turn (g t)
  change (R.dart (p (g t))).snd = (R.dart (g t)).fst
  rw [h1,← R.tail (g s),h2]
  exact h.symm

theorem Data.two_boundary_occurrences (R : Data G (S:=S)) (e : G.edgeSet) :
    Fintype.card {s : Slot (R.boundaries G) //
      slotEdge G (R.boundaries G) (R.boundary_adjacency G) s=e}=2 := by
  classical
  let g := R.darts G
  have same (s : Slot (R.boundaries G)) :
      slotEdge G (R.boundaries G) (R.boundary_adjacency G) s=e ↔ (R.dart (g s)).edge=e.val := by
    rw [Subtype.ext_iff]
    change Sym2.mk (slotPair (R.boundaries G) s)=_ ↔ _
    rw [R.ring_occurrence G]
    rfl
  let f : {s : Slot (R.boundaries G) //
      slotEdge G (R.boundaries G) (R.boundary_adjacency G) s=e} ≃
      {s : S // (R.dart s).edge=e.val} :=
    (Equiv.subtypeEquivRight same).trans (Equiv.subtypeEquiv g fun _ => Iff.rfl)
  rw [←Nat.card_eq_fintype_card]
  exact (Nat.card_congr f).trans (R.two e)

#print axioms Data.ring_occurrence
#print axioms Data.boundary_nonbacktracking
#print axioms Data.two_boundary_occurrences
end Labelled
end EGRotation
