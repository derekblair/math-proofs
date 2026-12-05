import InternalEdges

namespace StrongCliqueWeighted

variable {W : Type*} [DecidableEq W]

theorem partner_no_free_neighbor (H : SimpleGraph W) (M : Finset (Sym2 W))
    (hM : MaxEdgeMatching H M) {a b y : W} (hab : s(a,b) ∈ M)
    (hy : FreeOf M y) (X : Finset W) (hx : 2 ≤ X.card)
    (hX : ∀ x ∈ X, FreeOf M x ∧ H.Adj a x) :
    ¬H.Adj b y := by
  intro hby
  have he : ({y} : Finset W).card < X.card := by simp; omega
  obtain ⟨x, hxM, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  exact hne (by simp [no_three_augment H M hM hab (hX x hxM).1 hy (hX x hxM).2 hby])

theorem heavy_partners_not_selected (H : SimpleGraph W) (M : Finset (Sym2 W))
    (hM : MaxEdgeMatching H M) {a b c d : W} (hab : s(a,b) ∈ M) (hcd : s(c,d) ∈ M)
    (hneq : s(a,b) ≠ s(c,d)) (X Y : Finset W) (hx : 2 ≤ X.card) (hy : 1 ≤ Y.card)
    (hX : ∀ x ∈ X, FreeOf M x ∧ H.Adj a x)
    (hY : ∀ y ∈ Y, FreeOf M y ∧ H.Adj c y) :
    ¬H.Adj b d := by
  intro hbd
  obtain ⟨y, hyM⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
  have he : ({y} : Finset W).card < X.card := by simp; omega
  obtain ⟨x, hxM, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  exact hne (by simp [no_five_augment H M hM hab hcd hneq (hX x hxM).1 (hY y hyM).1
    (hX x hxM).2 hbd (hY y hyM).2])

/-- If every matched edge has a chosen heavy endpoint, those endpoints
cover all selected edges. The supply already starts at two free neighbors. -/
theorem cover_of_all_matched_pairs_heavy [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (I Z : Finset W)
    (hZ : ∀ z ∈ Z, FreeOf M z)
    (hroot : ∀ e ∈ M, ∃ a ∈ I, ∃ b, e = s(a,b))
    (hh : ∀ a ∈ I, 2 ≤ (Z.filter (H.Adj a)).card) :
    ∀ e ∈ H.edgeFinset, ∃ a ∈ I, a ∈ e := by
  classical
  intro e
  induction e using Sym2.ind with
  | h x y =>
    intro he
    have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    by_contra hc
    have hx : x ∉ I := fun h ↦ hc ⟨x,h,by simp⟩
    have hy : y ∉ I := fun h ↦ hc ⟨y,h,by simp⟩
    have hsplit : ∀ z ∉ I, FreeOf M z ∨ ∃ a ∈ I, s(a,z) ∈ M := by
      intro z hz
      by_cases hf : FreeOf M z
      · exact Or.inl hf
      · right
        unfold FreeOf at hf
        push Not at hf
        obtain ⟨f,hfM,hzF⟩ := hf
        obtain ⟨a,ha,b,rfl⟩ := hroot f hfM
        rcases Sym2.mem_iff.mp hzF with rfl | rfl
        · exact (hz ha).elim
        · exact ⟨a,ha,hfM⟩
    have avail : ∀ a : W, ∀ z ∈ Z.filter (H.Adj a), FreeOf M z ∧ H.Adj a z := by
      intro a z hz
      obtain ⟨hz,haz⟩ := Finset.mem_filter.mp hz
      exact ⟨hZ z hz,haz⟩
    rcases hsplit x hx with hxF | ⟨a,ha,haM⟩ <;> rcases hsplit y hy with hyF | ⟨b,hb,hbM⟩
    · exact free_not_selected H M hM hxF hyF hxy
    · exact partner_no_free_neighbor H M hM hbM hxF _ (hh b hb) (avail b) hxy.symm
    · exact partner_no_free_neighbor H M hM haM hyF _ (hh a ha) (avail a) hxy
    · have hne : s(a,x) ≠ s(b,y) := by
        intro h
        have hy' : y ∈ s(a,x) := h.symm ▸ (show y ∈ s(b,y) by simp)
        rcases Sym2.mem_iff.mp hy' with h | h
        · exact hy (h.symm ▸ ha)
        · exact hxy.ne h.symm
      exact heavy_partners_not_selected H M hM haM hbM hne _ _
          (hh a ha) (by have h := hh b hb; omega) (avail a) (avail b) hxy

#print axioms cover_of_all_matched_pairs_heavy

/-- The entire all-heavy matching branch of the sharp graph upper bound. -/
theorem sharp_from_all_matched_heavy [Fintype W] (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (hstrong : StrongSelection G H) (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (I Z : Finset W) (k Δ : ℕ) (hk : 3 ≤ k) (hI : I.card = 2*k-1)
    (hIZ : ∀ u ∈ I, u ∉ Z) (hZ : ∀ z ∈ Z, FreeOf M z)
    (hroot : ∀ e ∈ M, ∃ a ∈ I, ∃ b, e = s(a,b))
    (hheavy : ∀ u ∈ I, 2*k-2 ≤ (Z.filter (H.Adj u)).card)
    (hno : ¬ ∃ x : W, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a ∈ I, G.degree a ≤ Δ) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  apply sharp_from_heavy_cover G H hHG hstrong I Z k Δ hk hI hIZ hheavy hno hd
  apply cover_of_all_matched_pairs_heavy H M hM I Z hZ hroot
  intro a ha
  have h := hheavy a ha
  omega

#print axioms sharp_from_all_matched_heavy

end StrongCliqueWeighted
