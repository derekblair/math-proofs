import RichPortFootprint

namespace StrongCliqueWeighted
variable {I V : Type*} [DecidableEq V]

/-- Reserve two representatives per request from two potentially different
pools. They are pairwise distinct over all requests and avoid the reserve.
This allocates both physical connectors for each doubled hub. -/
theorem fresh_split_pool_pairs (left right : I → Finset V) :
    ∀ (p : List I) (U : Finset V),
      (∀ i ∈ p, 2*p.length+U.card ≤ (left i).card ∧
        2*p.length+U.card ≤ (right i).card) →
      ∃ l : List (V × I × V), l.map (fun x ↦ x.2.1) = p ∧
        (∀ x ∈ l, x.1 ∈ left x.2.1 ∧ x.2.2 ∈ right x.2.1) ∧
        (blockEndWord l).Nodup ∧ (∀ v ∈ blockEndWord l, v ∉ U) := by
  intro p
  induction p with
  | nil =>
    intro U _
    exact ⟨[],rfl,by simp,by simp [blockEndWord],by simp [blockEndWord]⟩
  | cons i p ih =>
    intro U h
    obtain ⟨hL,hR⟩ := h i (by simp)
    rw [List.length_cons] at hL hR
    have hL' := finset_card_le_sdiff_add_card (left i) U
    obtain ⟨v,hv⟩ := Finset.card_pos.mp
      (show 0 < (left i \ U).card by omega)
    obtain ⟨hvP,hvU⟩ := Finset.mem_sdiff.mp hv
    have hU' := Finset.card_insert_le v U
    have hR' := finset_card_le_sdiff_add_card (right i) (insert v U)
    obtain ⟨w,hw⟩ := Finset.card_pos.mp
      (show 0 < (right i \ insert v U).card by omega)
    obtain ⟨hwP,hwU'⟩ := Finset.mem_sdiff.mp hw
    have hwU : w ∉ U := fun h ↦ hwU' (Finset.mem_insert_of_mem h)
    have hvw : v ≠ w := fun e ↦ hwU' (e ▸ Finset.mem_insert_self v U)
    have hU := Finset.card_insert_le w (insert v U)
    obtain ⟨l,hrel,hpool,hnd,hout⟩ := ih (insert w (insert v U)) (by
      intro j hj
      obtain ⟨hjl,hjr⟩ := h j (List.mem_cons_of_mem _ hj)
      rw [List.length_cons] at hjl hjr
      exact ⟨by omega,by omega⟩)
    have hv' : v ∉ blockEndWord l := fun hh ↦ hout v hh
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hw' : w ∉ blockEndWord l := fun hh ↦ hout w hh (Finset.mem_insert_self _ _)
    refine ⟨(v,i,w)::l,by simp [hrel],?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨hvP,hwP⟩
      · exact hpool _ ha
    · change (v::w::blockEndWord l).Nodup
      exact List.nodup_cons.mpr ⟨by simp [hvw,hv'],List.nodup_cons.mpr ⟨hw',hnd⟩⟩
    · intro a ha
      change a ∈ v::w::blockEndWord l at ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hvU
      · rcases List.mem_cons.mp ha with rfl|ha
        · exact hwU
        · exact fun hh ↦ hout a ha (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hh))

/-- A physical path from clique to clique passing through the hub, with
distinct exterior connectors supplied separately for its two transitions. -/
theorem forced_hub_anchored (G : SimpleGraph V) (L : Finset V)
    {a x h y b : V} (ha : a ∈ L) (hb : b ∈ L)
    (hax : G.Adj a x) (hxh : G.Adj x h) (hhy : G.Adj h y) (hyb : G.Adj y b) :
    AnchoredBlock G.Adj L [a,x,h,y,b] := by
  simp [AnchoredBlock,ha,hb,hax,hxh,hhy,hyb]

#print axioms fresh_split_pool_pairs
#print axioms forced_hub_anchored
end StrongCliqueWeighted
