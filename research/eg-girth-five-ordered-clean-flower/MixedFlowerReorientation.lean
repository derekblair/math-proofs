namespace ChartGates
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]
theorem MixedFlowerRules.prefix [BEq V] (R : V→V→Prop) (P Q : List (List V))
    (h : MixedFlowerRules R (P++Q)) : MixedFlowerRules R P := by
  constructor
  · intro p hp; exact h.rings p (List.mem_append.mpr (Or.inl hp))
  · exact (List.pairwise_append.mp h.proper).1
  · have hw := h.wedges
    rw [List.flatMap_append] at hw
    exact (List.pairwise_append.mp hw).1
  · intro a b
    have he := h.edges a b
    rw [List.flatMap_append,List.filter_append,List.length_append] at he
    omega
  · intro p hp a b he
    exact h.adjacency p (List.mem_append.mpr (Or.inl hp)) a b he

theorem mixed_rules_tail (R : V→V→Prop) (q : List V) (Q : List (List V))
    (h : MixedFlowerRules R (q::Q)) : MixedFlowerRules R Q := by
  constructor
  · intro p hp; exact h.rings p (List.mem_cons_of_mem _ hp)
  · exact (List.pairwise_cons.mp h.proper).2
  · have hw := h.wedges
    rw [List.flatMap_cons] at hw
    exact (List.pairwise_append.mp hw).2.1
  · intro a b
    have he := h.edges a b
    rw [List.flatMap_cons,List.filter_append,List.length_append] at he
    omega
  · intro p hp a b he
    exact h.adjacency p (List.mem_cons_of_mem _ hp) a b he

theorem rawFiveWedges_pairwise (p : List V) (hlen : p.length=5) (hn : p.Nodup) :
    (rawWedges p).Pairwise (fun a b => ¬ WedgeConflict a b) := by
  obtain ⟨a,b,c,d,e,rfl⟩ := length_five_form p hlen
  have hc : ((rawWedges [a,b,c,d,e ]).map (fun x => x.1.1)).Nodup := by
    change [b,c,d,e,a].Nodup
    exact (List.perm_append_singleton a [b,c,d,e ]).symm.nodup hn
  exact pairwise_map_transfer _ _ _ _ hc (fun _ _ hn h => hn h.1)

theorem OrientedList.mixed_rules {P Q : List (List V)} (h : OrientedList P Q)
    (R : V→V→Prop) (hs : ∀ a b, R a b→R b a)
    (short : ∀ q∈Q,q.length=5∨q.length=6)
    (hr : MixedFlowerRules R Q) : MixedFlowerRules R P := by
  induction h with
  | nil => exact hr
  | @cons p q P Q he ht ih =>
    have hh := mixed_rules_tail R q Q hr
    have htail := ih (fun q hq => short q (List.mem_cons_of_mem _ hq)) hh
    have hq := hr.rings q (by simp)
    have hpLen := short q (by simp)
    rw [← he.vertices.length_eq] at hpLen
    have hpNd := he.vertices.symm.nodup hq
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hpNd
      · exact htail.rings a ha
    · apply List.pairwise_cons.mpr
      refine ⟨?_,htail.proper⟩
      intro a ha
      obtain ⟨b,hb,hbEq⟩ := ht.face_original a ha
      exact proper_oriented he hbEq hq ((List.pairwise_cons.mp hr.proper).1 b hb)
    · rw [List.flatMap_cons]
      apply List.pairwise_append.mpr
      have localP := hpLen.elim (fun h => rawFiveWedges_pairwise p h hpNd)
        (fun h => rawWedges_pairwise p h hpNd)
      refine ⟨localP,htail.wedges,?_⟩
      intro a ha b hb hc
      obtain ⟨x,hx,haX⟩ := he.wedge_original a ha
      obtain ⟨y,hy,hbY⟩ := ht.wedge_original b hb
      have hv := hr.wedges
      rw [List.flatMap_cons] at hv
      exact (List.pairwise_append.mp hv).2.2 x hx y hy
        (haX.symm.trans (hc.trans hbY))
    · intro a b
      rw [(OrientedList.cons he ht).edge_count a b]
      exact hr.edges a b
    · intro a ha b c hc
      rcases List.mem_cons.mp ha with rfl | ha
      · have ht := (he.touch_iff b c).mp (Or.inl hc)
        rcases ht with h | h
        · exact hr.adjacency q (by simp) b c h
        · exact hs _ _ (hr.adjacency q (by simp) c b h)
      · exact htail.adjacency a ha b c hc


#print axioms OrientedList.mixed_rules
end ChartGates
