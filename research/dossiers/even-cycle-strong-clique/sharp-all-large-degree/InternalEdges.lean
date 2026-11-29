import IncidenceCount

namespace StrongCliqueWeighted

variable {W : Type*} [DecidableEq W]

def diagEmbedding : W ↪ Sym2 W := ⟨Sym2.diag, Sym2.diag_injective⟩

def internalPairs (I : Finset W) : Finset (Sym2 W) :=
  I.sym2 \ I.map diagEmbedding

theorem internalPairs_card (I : Finset W) :
    (internalPairs I).card = I.card.choose 2 := by
  have h : I.map diagEmbedding ⊆ I.sym2 := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
    apply Finset.mem_sym2_iff.mpr
    intro b hb
    have heq : b = a := by simpa [diagEmbedding,Sym2.diag,Sym2.mem_iff] using hb
    exact heq.symm ▸ ha
  unfold internalPairs
  rw [Finset.card_sdiff_of_subset h,Finset.card_sym2,Finset.card_map,
    Nat.choose_succ_succ, Nat.choose_one_right]
  change (I.card + I.card.choose 2) - I.card = I.card.choose 2
  omega

theorem mem_internalPairs {I : Finset W} {e : Sym2 W} :
    e ∈ internalPairs I ↔ (∀ a ∈ e, a ∈ I) ∧ ¬e.IsDiag := by
  induction e using Sym2.ind with
  | h a b =>
    rw [internalPairs,Finset.mem_sdiff,Finset.mem_sym2_iff]
    constructor
    · intro h
      refine ⟨h.1, ?_⟩
      intro hd
      have hab : a = b := by simpa using hd
      subst b
      apply h.2
      exact Finset.mem_map.mpr ⟨a,h.1 a (by simp),rfl⟩
    · intro h
      refine ⟨h.1, ?_⟩
      rintro hmem
      obtain ⟨c,hc,he⟩ := Finset.mem_map.mp hmem
      apply h.2
      rw [← he]
      simp [diagEmbedding,Sym2.diag]

theorem insideEdges_subset_internalPairs [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : Finset W) : insideEdges G.edgeFinset I ⊆ internalPairs I := by
  intro e he
  obtain ⟨hE,hI⟩ := mem_insideEdges.mp he
  exact mem_internalPairs.mpr ⟨hI,ambient_no_diagonal G _ hE⟩

theorem complete_insideEdges_card [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (I : Finset W) (hc : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → G.Adj a b) :
    (insideEdges G.edgeFinset I).card = I.card.choose 2 := by
  rw [← internalPairs_card I]
  congr 1
  apply Finset.Subset.antisymm (insideEdges_subset_internalPairs G I)
  intro e
  induction e using Sym2.ind with
  | h a b =>
    intro he
    obtain ⟨h,hnd⟩ := mem_internalPairs.mp he
    have hne : a ≠ b := by simpa using hnd
    exact mem_insideEdges.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr (hc a (h a (by simp)) b (h b (by simp)) hne),h⟩

/-- The complete-heavy-core branch, once every selected edge is covered
by the core. The edge number is in the ambient graph's selected subgraph. -/
theorem sharp_from_heavy_cover [Fintype W] (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H)
    (I Z : Finset W) (k Δ : ℕ) (hk : 3 ≤ k) (hI : I.card = 2*k-1)
    (hIZ : ∀ u ∈ I, u ∉ Z)
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a ∈ I, G.degree a ≤ Δ)
    (hcover : ∀ e ∈ H.edgeFinset, ∃ a ∈ I, a ∈ e) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  have hs : H.edgeFinset ⊆ G.edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      exact SimpleGraph.mem_edgeFinset.mpr (hHG (SimpleGraph.mem_edgeFinset.mp he))
  have hc := heavy_core_is_complete G H hHG hstrong I Z k hk hI hIZ hheavy hno
  have hr := selected_incidence_bound G H.edgeFinset I hs Δ hd
  have hh : hitEdges H.edgeFinset I = H.edgeFinset := by
    ext e
    rw [mem_hitEdges]
    exact ⟨And.left, fun he ↦ ⟨he,hcover _ he⟩⟩
  rw [hh,complete_insideEdges_card G I hc,hI] at hr
  exact hr

#print axioms internalPairs_card
#print axioms sharp_from_heavy_cover

end StrongCliqueWeighted
