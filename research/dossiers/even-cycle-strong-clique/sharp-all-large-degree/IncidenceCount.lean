import MatchingAugment

namespace StrongCliqueWeighted

open scoped BigOperators
variable {W : Type*} [DecidableEq W]

noncomputable def incEdges (E : Finset (Sym2 W)) (a : W) : Finset (Sym2 W) := by
  classical
  exact E.filter (fun e ↦ a ∈ e)

noncomputable def hitEdges (E : Finset (Sym2 W)) (I : Finset W) : Finset (Sym2 W) := by
  classical
  exact E.filter (fun e ↦ ∃ a ∈ I, a ∈ e)

noncomputable def insideEdges (E : Finset (Sym2 W)) (I : Finset W) : Finset (Sym2 W) := by
  classical
  exact E.filter (fun e ↦ ∀ a ∈ e, a ∈ I)

@[simp] theorem mem_incEdges {E : Finset (Sym2 W)} {a : W} {e : Sym2 W} :
    e ∈ incEdges E a ↔ e ∈ E ∧ a ∈ e := by
  classical
  exact Finset.mem_filter

@[simp] theorem mem_hitEdges {E : Finset (Sym2 W)} {I : Finset W} {e : Sym2 W} :
    e ∈ hitEdges E I ↔ e ∈ E ∧ ∃ a ∈ I, a ∈ e := by
  classical
  exact Finset.mem_filter

@[simp] theorem mem_insideEdges {E : Finset (Sym2 W)} {I : Finset W} {e : Sym2 W} :
    e ∈ insideEdges E I ↔ e ∈ E ∧ ∀ a ∈ e, a ∈ I := by
  classical
  exact Finset.mem_filter

theorem hit_insert (E : Finset (Sym2 W)) (I : Finset W) (a : W) :
    hitEdges E (insert a I) = incEdges E a ∪ hitEdges E I := by
  ext e
  constructor
  · intro he
    obtain ⟨hE,b,hb,hbe⟩ := mem_hitEdges.mp he
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Finset.mem_union_left _ (mem_incEdges.mpr ⟨hE,hbe⟩)
    · exact Finset.mem_union_right _ (mem_hitEdges.mpr ⟨hE,b,hb,hbe⟩)
  · intro he
    rcases Finset.mem_union.mp he with ha | hi
    · obtain ⟨haE,ha⟩ := mem_incEdges.mp ha
      exact mem_hitEdges.mpr ⟨haE,a,Finset.mem_insert_self _ _,ha⟩
    · obtain ⟨hh,b,hb,he⟩ := mem_hitEdges.mp hi
      exact mem_hitEdges.mpr ⟨hh,b,Finset.mem_insert_of_mem hb,he⟩

/-- When one vertex is inserted, new internal edges are exactly the
incident edges that also hit the old set. -/
theorem inside_insert (E : Finset (Sym2 W)) (I : Finset W) (a : W)
    (ha : a ∉ I) (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    insideEdges E (insert a I) =
      insideEdges E I ∪ (incEdges E a ∩ hitEdges E I) := by
  classical
  ext e
  induction e using Sym2.ind with
  | h b c =>
    have forall_pair (P : W → Prop) :
        (∀ z ∈ s(b,c), P z) ↔ P b ∧ P c := by
      constructor
      · intro h
        exact ⟨h b (by simp), h c (by simp)⟩
      · rintro ⟨hb,hc⟩ z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hb
        · exact hc
    have hh := forall_pair (fun z ↦ z ∈ insert a I)
    have hi := forall_pair (fun z ↦ z ∈ I)
    have ht : (∃ z ∈ I, z ∈ s(b,c)) ↔ b ∈ I ∨ c ∈ I := by
      constructor
      · rintro ⟨z,hz,h⟩
        rcases Sym2.mem_iff.mp h with rfl | rfl
        · exact Or.inl hz
        · exact Or.inr hz
      · intro h
        rcases h with h | h
        · exact ⟨b,h,by simp⟩
        · exact ⟨c,h,by simp⟩
    simp only [mem_insideEdges,Finset.mem_union,Finset.mem_inter,mem_incEdges,mem_hitEdges]
    rw [hh,hi,ht]
    simp only [Finset.mem_insert,Sym2.mem_iff]
    constructor
    · rintro ⟨hE,hb,hc⟩
      have hbc : b ≠ c := by simpa using hnd _ hE
      rcases hb with hb | hb <;> rcases hc with hc | hc
      · exact (hbc (hb.trans hc.symm)).elim
      · exact Or.inr ⟨⟨hE,Or.inl hb.symm⟩,hE,Or.inr hc⟩
      · exact Or.inr ⟨⟨hE,Or.inr hc.symm⟩,hE,Or.inl hb⟩
      · exact Or.inl ⟨hE,hb,hc⟩
    · intro h
      rcases h with h | ⟨⟨hE,hab | hac⟩,_,hb | hc⟩
      · exact ⟨h.1, Or.inr h.2.1, Or.inr h.2.2⟩
      · exact (ha (hab ▸ hb)).elim
      · exact ⟨hE,Or.inl hab.symm,Or.inr hc⟩
      · exact ⟨hE,Or.inr hb,Or.inl hac.symm⟩
      · exact (ha (hac ▸ hc)).elim

/-- Exact local incidence identity: one count for each edge meeting I,
and a second count precisely when both endpoints lie in I. -/
theorem sum_incidence_cut (E : Finset (Sym2 W)) (I : Finset W)
    (hnd : ∀ e ∈ E, ¬e.IsDiag) :
    (∑ a ∈ I, (incEdges E a).card) =
      (hitEdges E I).card + (insideEdges E I).card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have ht : hitEdges E ∅ = ∅ := by ext e; simp
    have hi : insideEdges E ∅ = ∅ := by
      ext e
      induction e using Sym2.ind with
      | h a b =>
        constructor
        · intro h
          exact False.elim (Finset.notMem_empty a ((mem_insideEdges.mp h).2 a (by simp)))
        · simp
    simp [ht,hi]
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha,ih,hit_insert,inside_insert E I a ha hnd]
    have hDis : Disjoint (insideEdges E I) (incEdges E a ∩ hitEdges E I) := by
      rw [Finset.disjoint_left]
      intro e he hf
      exact ha ((mem_insideEdges.mp he).2 a (mem_incEdges.mp (Finset.mem_inter.mp hf).1).2)
    rw [Finset.card_union_of_disjoint hDis]
    have h := Finset.card_union_add_card_inter (incEdges E a) (hitEdges E I)
    omega

theorem ambient_degree_inc_count [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (a : W) : (incEdges G.edgeFinset a).card = G.degree a := by
  have h : incEdges G.edgeFinset a = G.incidenceFinset a := by
    ext e
    simp [SimpleGraph.incidenceSet]
  rw [h, G.card_incidenceFinset_eq_degree]

theorem ambient_no_diagonal [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    ∀ e ∈ G.edgeFinset, ¬ e.IsDiag := by
  intro e
  induction e using Sym2.ind with
  | h a b =>
    intro he
    have ha : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    simpa using ha.ne

/-- Any selected edges meeting I plus all ambient internal edges fit
under the sum of ambient degrees in I. -/
theorem selected_incidence_bound [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (E : Finset (Sym2 W)) (I : Finset W) (hsub : E ⊆ G.edgeFinset)
    (Δ : ℕ) (hd : ∀ a ∈ I, G.degree a ≤ Δ) :
    (hitEdges E I).card + (insideEdges G.edgeFinset I).card ≤ I.card * Δ := by
  have hHit : hitEdges E I ⊆ hitEdges G.edgeFinset I := by
    intro e he
    obtain ⟨he,h⟩ := mem_hitEdges.mp he
    exact mem_hitEdges.mpr ⟨hsub he,h⟩
  have hc := Finset.card_le_card hHit
  have hs := sum_incidence_cut G.edgeFinset I (ambient_no_diagonal G)
  simp only [ambient_degree_inc_count] at hs
  have hSum : (∑ a ∈ I, G.degree a) ≤ I.card * Δ := by
    simpa using (Finset.sum_le_sum (fun a ha ↦ hd a ha) :
      (∑ a ∈ I, G.degree a) ≤ ∑ _ ∈ I, Δ)
  omega

#print axioms sum_incidence_cut
#print axioms selected_incidence_bound

end StrongCliqueWeighted
