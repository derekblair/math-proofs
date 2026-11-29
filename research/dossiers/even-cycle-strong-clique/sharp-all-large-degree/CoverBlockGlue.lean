import SplitFreshPools

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- A covered word has no repeated vertices when each of its three projected
words has no repetitions. The finsets need not be disjoint for this direction. -/
theorem nodup_of_three_finset_filters (A B C : Finset V) :
    ∀ p : List V, (∀ x ∈ p, x ∈ A ∨ x ∈ B ∨ x ∈ C) →
      (p.filter (fun x ↦ decide (x ∈ A))).Nodup →
      (p.filter (fun x ↦ decide (x ∈ B))).Nodup →
      (p.filter (fun x ↦ decide (x ∈ C))).Nodup → p.Nodup := by
  intro p
  induction p with
  | nil => simp
  | cons x t ih =>
    intro hs ha hb hc
    have ht : t.Nodup := ih (fun y hy ↦ hs y (List.mem_cons_of_mem _ hy))
      (by
        by_cases h : x ∈ A
        · exact (List.nodup_cons.mp (by simpa [h] using ha :
            (x::(t.filter (fun a ↦ decide (a ∈ A)))).Nodup)).2
        · simpa [h] using ha)
      (by
        by_cases h : x ∈ B
        · exact (List.nodup_cons.mp (by simpa [h] using hb :
            (x::(t.filter (fun a ↦ decide (a ∈ B)))).Nodup)).2
        · simpa [h] using hb)
      (by
        by_cases h : x ∈ C
        · exact (List.nodup_cons.mp (by simpa [h] using hc :
            (x::(t.filter (fun a ↦ decide (a ∈ C)))).Nodup)).2
        · simpa [h] using hc)
    refine List.nodup_cons.mpr ⟨?_,ht⟩
    intro hm
    rcases hs x (by simp) with hx | hx | hx
    · have h : x ∉ t.filter (fun a ↦ decide (a ∈ A)) := by
        exact (List.nodup_cons.mp (by simpa [hx] using ha)).1
      exact h (by simp [hm,hx])
    · have h : x ∉ t.filter (fun a ↦ decide (a ∈ B)) := by
        exact (List.nodup_cons.mp (by simpa [hx] using hb)).1
      exact h (by simp [hm,hx])
    · have h : x ∉ t.filter (fun a ↦ decide (a ∈ C)) := by
        exact (List.nodup_cons.mp (by simpa [hx] using hc)).1
      exact h (by simp [hm,hx])

/-- Complete disjoint anchored paths by choosing exactly the unused clique
vertices needed for a target length. Two of those vertices are reserved
as anchors; no slack in the earlier block allocation is required. -/
theorem cycle_with_unused_clique (G : SimpleGraph V) (L : Finset V)
    (cl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b)
    (P : List (List V)) (hP : ∀ p ∈ P, AnchoredBlock G.Adj L p)
    (hn : P.flatten.Nodup) (f : ℕ)
    (hs : f+2 ≤ (L \ P.flatten.toFinset).card)
    (hlen : 1 ≤ P.flatten.length+f) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = P.flatten.length+f+2 := by
  let L' := L \ P.flatten.toFinset
  obtain ⟨u,hu,v,hv,huv⟩ := finset_two_distinct_of_two_le L'
    (show 2 ≤ L'.card by change f+2 ≤ L'.card at hs; omega)
  have hv' : v ∈ L'.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv,hv⟩
  have hcard : ((L'.erase u).erase v).card = L'.card-2 := by
    rw [Finset.card_erase_of_mem hv',Finset.card_erase_of_mem hu]
    omega
  obtain ⟨S,hsub,hS⟩ := Finset.exists_subset_card_eq
    (show f ≤ ((L'.erase u).erase v).card by rw [hcard]; change f+2 ≤ L'.card at hs; omega)
  let t := S.toList
  have htG : ∀ a ∈ t, a ∈ (L'.erase u).erase v := fun a ha ↦ hsub (Finset.mem_toList.mp ha)
  have htL : ∀ a ∈ t, a ∈ L := by
    intro a ha
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (htG a ha)).2).2).1
  have htO : ∀ a ∈ t, a ∉ P.flatten := by
    intro a ha hp
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (htG a ha)).2).2).2
      (List.mem_toFinset.mpr hp)
  have htu : u ∉ t := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (htG u h)).2).1 rfl
  have htv : v ∉ t := fun h ↦ (Finset.mem_erase.mp (htG v h)).1 rfl
  have huP : u ∉ P.flatten := fun h ↦ (Finset.mem_sdiff.mp hu).2 (List.mem_toFinset.mpr h)
  have hvP : v ∉ P.flatten := fun h ↦ (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr h)
  have htN : t.Nodup := Finset.nodup_toList _
  have htlen : t.length = f := (Finset.length_toList _).trans hS
  let Q := P ++ t.map (fun a ↦ [a])
  have hflat1 (l : List V) : (l.map (fun a ↦ [a])).flatten = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  have hflat : Q.flatten = P.flatten++t := by simp [Q,hflat1]
  have hQ : ∀ p ∈ Q, AnchoredBlock G.Adj L p := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hP p hp
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact anchored_singleton G.Adj L (htL _ ha)
  have hN : (P.flatten++t).Nodup := by
    refine List.nodup_append.mpr ⟨hn,htN,?_⟩
    intro a ha b hb e
    exact htO b hb (e ▸ ha)
  have hfull : (u::(Q.flatten++[v])).Nodup := by
    rw [hflat]
    exact nodup_snoc (List.nodup_cons.mpr ⟨by simp [huP,htu],hN⟩)
      (by simp [Ne.symm huv,hvP,htv])
  obtain ⟨c,hc,hcL⟩ := actual_cycle_from_clique_blocks G L cl u v
    (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 huv Q hQ hfull
    (by rwa [hflat,List.length_append,htlen])
  exact ⟨u,c,hc,by rwa [hflat,List.length_append,htlen] at hcL⟩

#print axioms nodup_of_three_finset_filters
#print axioms cycle_with_unused_clique
end StrongCliqueWeighted
