namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

noncomputable def pentTag (r : I→List V) (mate : Slot r→Slot r) (i : I) : Fin 4 := by
  classical
  exact if (r i).length=6 then 0 else if (r i).length=5 then
    (if ∀ k : Fin (r i).length, (r (mate ⟨i,k⟩).1).length=6 then 1 else 2) else 3

theorem tag_hex (r : I→List V) (mate : Slot r→Slot r) (i : I) :
    pentTag r mate i=0 ↔ (r i).length=6 := by
  unfold pentTag
  split <;> rename_i h
  · simp [h]
  · split
    · split <;> simp [h]
    · simp [h]

theorem tag_clean (r : I→List V) (mate : Slot r→Slot r) (i : I) :
    pentTag r mate i=1 ↔ (r i).length=5 ∧
      (∀ k : Fin (r i).length, (r (mate ⟨i,k⟩).1).length=6) := by
  unfold pentTag
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i h'
    · split <;> rename_i p <;> simp [h',p]
    · simp [h']

theorem tag_dirty (r : I→List V) (mate : Slot r→Slot r) (i : I) :
    pentTag r mate i=2 ↔ (r i).length=5 ∧
      ¬(∀ k : Fin (r i).length, (r (mate ⟨i,k⟩).1).length=6) := by
  unfold pentTag
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i h'
    · split <;> rename_i p <;> simp [h',p]
    · simp [h']

theorem tag_long_of_length (r : I→List V) (mate : Slot r→Slot r) (i : I)
    (hl : 7≤(r i).length) : pentTag r mate i=3 := by
  have h₅ : (r i).length≠5 := by omega
  have h₆ : (r i).length≠6 := by omega
  simp [pentTag,h₅,h₆]

theorem card_face_side_fiber [Fintype I] [DecidableEq I] (r : I→List V) (i : I) :
    ((Finset.univ : Finset (Slot r)).filter fun s => s.1=i).card = (r i).length := by
  classical
  let e : {s : Slot r // s.1=i} ≃ Fin (r i).length := {
    toFun := fun s => Fin.cast (congrArg (fun j => (r j).length) s.property) s.val.2
    invFun := fun k => ⟨⟨i,k⟩,rfl⟩
    left_inv := by
      rintro ⟨⟨j,k⟩,he⟩
      change j=i at he
      subst j
      rfl
    right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  simpa only [Fintype.card_subtype,Fintype.card_fin] using h

theorem weighted_pentagon_actual_sides [Fintype I] [DecidableEq I] (G : SimpleGraph V)
    (r : I→List V) (mate : Slot r→Slot r)
    (hm : Function.Involutive mate) (distinct : ∀ s, mate s≠s)
    (sides : ∀ s, samePhysicalSide r s (mate s))
    (adj : ∀ i a b, (a,b)∈rawPairs (r i) → G.Adj a b)
    (lo : ∀ i, 5≤(r i).length)
    (simple : ∀ i, (r i).length=5 → (r i).Nodup)
    (proper : ∀ i j, i≠j → (r i).length=5 → (r j).length=5 →
      ProperFaces (r i) (r j))
    (no8 : ∀ u (w : G.Walk u u), w.IsCycle → w.length≠8)
    (hlocal : ∀ i, pentTag r mate i=0 →
      2 + ((Finset.univ : Finset (Slot r)).filter (fun s => s.1=i ∧ pentTag r mate (mate s).1=1)).card ≤
        ((Finset.univ : Finset (Slot r)).filter (fun s => s.1=i ∧ pentTag r mate (mate s).1≠0)).card) :
    2*(Finset.univ.filter (fun i => pentTag r mate i=0)).card +
      5*(Finset.univ.filter (fun i => pentTag r mate i=1)).card +
      2*(Finset.univ.filter (fun i => pentTag r mate i=2)).card ≤
        ((Finset.univ : Finset (Slot r)).filter (fun s => pentTag r mate s.1≠0)).card := by
  classical
  apply PentagonSideBudget.weighted Sigma.fst (pentTag r mate) mate hm _ _ _ hlocal
  · intro s h
    exact (tag_hex r mate _).mpr (((tag_clean r mate s.1).mp h).2 s.2)
  · intro i h
    exact (card_face_side_fiber r i).trans ((tag_clean r mate i).mp h).1
  · intro i h
    obtain ⟨len,dirty⟩ := (tag_dirty r mate i).mp h
    obtain ⟨s,hi,hl⟩ := dirty_pentagon_has_long_side G r adj lo simple proper no8
      mate distinct sides i len dirty
    exact ⟨s,hi,tag_long_of_length r mate _ hl⟩

#print axioms weighted_pentagon_actual_sides
end ChartGates
