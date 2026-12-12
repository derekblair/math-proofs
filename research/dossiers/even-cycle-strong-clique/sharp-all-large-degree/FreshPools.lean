import CoverTriplePaths

namespace StrongCliqueWeighted
variable {I V : Type*} [DecidableEq V]

theorem finset_card_le_sdiff_add_card (S U : Finset V) :
    S.card ≤ (S \ U).card+U.card := by
  have h : S ⊆ (S \ U) ∪ U := by
    intro x hx
    by_cases hu : x ∈ U
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hu⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

/-- Choose one representative per request, distinct and outside a fixed reserve. -/
theorem fresh_pool_word (pool : I → Finset V) :
    ∀ (p : List I) (U : Finset V),
      (∀ i ∈ p, p.length+U.card ≤ (pool i).card) →
      ∃ l : List V, List.Forall₂ (fun v i ↦ v ∈ pool i) l p ∧ l.Nodup ∧
        (∀ v ∈ l, v ∉ U) := by
  intro p
  induction p with
  | nil =>
    intro U _
    exact ⟨[],List.Forall₂.nil,by simp,by simp⟩
  | cons i p ih =>
    intro U h
    have hh := h i (by simp)
    have hh' := finset_card_le_sdiff_add_card (pool i) U
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (pool i \ U).card by
      simp only [List.length_cons] at hh
      omega)
    obtain ⟨hvP,hvU⟩ := Finset.mem_sdiff.mp hv
    have hU := Finset.card_insert_le v U
    obtain ⟨l,hrel,hnd,hout⟩ := ih (insert v U) (by
      intro j hj
      have hj' := h j (List.mem_cons_of_mem _ hj)
      simp only [List.length_cons] at hj'
      omega)
    refine ⟨v::l,List.Forall₂.cons hvP hrel,List.nodup_cons.mpr ⟨?_,hnd⟩,?_⟩
    · intro hh
      exact hout v hh (Finset.mem_insert_self _ _)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hvU
      · exact fun hU' ↦ hout a ha (Finset.mem_insert_of_mem hU')

def blockEndWord (p : List (V × I × V)) : List V :=
  p.flatMap (fun w ↦ [w.1,w.2.2])

/-- Disjoint endpoint pairs from possibly overlapping pools, with the request
order explicit for subsequent expansion into physical graph paths. -/
theorem fresh_pool_pairs (pool : I → Finset V) :
    ∀ (p : List I) (U : Finset V),
      (∀ i ∈ p, 2*p.length+U.card ≤ (pool i).card) →
      ∃ l : List (V × I × V), l.map (fun x ↦ x.2.1) = p ∧
        (∀ x ∈ l, x.1 ∈ pool x.2.1 ∧ x.2.2 ∈ pool x.2.1) ∧
        (blockEndWord l).Nodup ∧ (∀ v ∈ blockEndWord l, v ∉ U) := by
  intro p
  induction p with
  | nil =>
    intro U _
    exact ⟨[],rfl,by simp,by simp [blockEndWord],by simp [blockEndWord]⟩
  | cons i p ih =>
    intro U h
    have hh := h i (by simp)
    have hh' := finset_card_le_sdiff_add_card (pool i) U
    obtain ⟨v,hv,w,hw,hvw⟩ := finset_two_distinct_of_two_le (pool i \ U) (by
      simp only [List.length_cons] at hh
      omega)
    obtain ⟨hvP,hvU⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hwP,hwU⟩ := Finset.mem_sdiff.mp hw
    have hU := Finset.card_insert_le w (insert v U)
    have hU' := Finset.card_insert_le v U
    obtain ⟨l,hrel,hpool,hnd,hout⟩ := ih (insert w (insert v U)) (by
      intro j hj
      have hj' := h j (List.mem_cons_of_mem _ hj)
      simp only [List.length_cons] at hj'
      omega)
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

#print axioms fresh_pool_word
#print axioms fresh_pool_pairs
end StrongCliqueWeighted
