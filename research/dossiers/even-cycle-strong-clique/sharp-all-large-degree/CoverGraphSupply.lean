import TriggerCoverCycle

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- Restricting a contact pool to the clique loses at most the size of
the discarded cover. -/
theorem contact_pool_restriction (I L H : Finset V) (hcover : I ⊆ L∪H)
    (p : V → Prop) [DecidablePred p] :
    (I.filter p).card ≤ (L.filter p).card+H.card := by
  have hsub : I.filter p ⊆ (L.filter p)∪H := by
    intro x hx
    obtain ⟨hxI,hxp⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp (hcover hxI) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hxp⟩)
    · exact Finset.mem_union_right _ h
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Both endpoints of a missing heavy edge have at least k physical
common free neighbors. This states the directly usable finite pool. -/
theorem common_free_pool_card (G J : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel J.Adj] (hJG : J ≤ G) (hs : StrongSelection G J)
    (Z : Finset V) (a b : V) (k : ℕ) (hk : 3 ≤ k)
    (hab : a ≠ b) (ha : a ∉ Z) (hb : b ∉ Z) (hn : ¬G.Adj a b)
    (ha' : 2*k-2 ≤ (Z.filter (J.Adj a)).card)
    (hb' : 2*k-2 ≤ (Z.filter (J.Adj b)).card)
    (hno : ¬∃ u : V, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = 2*k) :
    k ≤ (Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)).card := by
  let X := Z.filter (J.Adj a)
  let Y := Z.filter (J.Adj b)
  have hXZ : X ⊆ Z := Finset.filter_subset _ _
  have hYZ : Y ⊆ Z := Finset.filter_subset _ _
  obtain ⟨C,hCard,hC⟩ := common_neighbors_of_two_heavy
    G a b Z X Y k hk hab ha hb hn hXZ hYZ ha' hb'
    (fun x hx ↦ hJG (Finset.mem_filter.mp hx).2)
    (fun y hy ↦ hJG (Finset.mem_filter.mp hy).2) (by
      intro x hx y hy hxy
      apply hs (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hab
      · intro h
        exact ha (h.symm ▸ hYZ hy)
      · intro h
        exact hb (h ▸ hXZ hx)
      · exact hxy) hno
  apply hCard.trans
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr (hC x hx)

/-- Any rich-port set in the small-cover regime is too small to trigger
the forbidden cycle. This specializes the pool construction to the
ambient graph and uses heavy selected degrees for the connector supply. -/
theorem cover_forbids_many_rich_ports (G J : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel J.Adj]
    (hJG : J ≤ G) (hs : StrongSelection G J)
    (I L H Z M R : Finset V) (hLI : L ⊆ I) (hHI : H ⊆ I)
    (hcover : I ⊆ L∪H)
    (hLH : Disjoint L H) (hLZ : Disjoint L Z) (hHZ : Disjoint H Z)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R)
    (hOff : Disjoint (M∪R) (H∪Z))
    (cl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b)
    (k l : ℕ) (hk : 3 ≤ k) (hl : 2 ≤ l) (hlk : l ≤ k)
    (hv : L.card+H.card+l+1 = 2*k)
    (hb : 2*(2*H.card+2*(l/3+1))+l/2 ≤ L.card)
    (hFree : 2*H.card+2*(l/3+1)+4 ≤ L.card)
    (hRich : 2*(l/3+1)+H.card ≤ I.card/2+1)
    (hPath : ∀ t, PathDensity.InSetPath (Gᶜ).Adj I t → t.length ≤ l+1)
    (hIZ : ∀ a ∈ I, a ∉ Z)
    (hheavy : ∀ a ∈ I, 2*k-2 ≤ (Z.filter (J.Adj a)).card)
    (hno : ¬∃ u : V, ∃ c : G.Walk u u, c.IsCycle ∧ c.length = 2*k)
    (mate : V → V)
    (hm : ∀ a ∈ L, mate a ∈ M)
    (hi : ∀ a ∈ L, ∀ b ∈ L, mate a = mate b → a = b)
    (he : ∀ a ∈ L, G.Adj a (mate a))
    (ports : Finset V) (hpR : ports ⊆ R)
    (hpRich : ∀ p ∈ ports, I.card/2 < (I.filter (fun a ↦ G.Adj (mate a) p)).card) :
    ports.card ≤ l/3 := by
  classical
  by_contra hn
  let rp := fun p ↦ L.filter (fun a ↦ G.Adj (mate a) p)
  let conn := fun a b ↦ Z.filter (fun z ↦ G.Adj a z ∧ G.Adj z b)
  obtain ⟨u,c,hc,hcL⟩ := trigger_cover_cycle G Gᶜ I L H Z M R
    cl hLI hHI hLH hLZ hHZ hLM hLR hMR hOff
    (by
      intro h hh a ha
      have hne : h ≠ a := by
        intro he
        exact Finset.disjoint_left.mp hLH ha (he ▸ hh)
      change (h ≠ a ∧ ¬G.Adj h a) ↔ ¬G.Adj a h
      exact ⟨fun h1 h2 ↦ h1.2 h2.symm,fun h2 ↦ ⟨hne,fun h1 ↦ h2 h1.symm⟩⟩)
    l hl hb hFree hPath mate hm hi he ports hpR (by omega) rp
    (fun _ _ _ ha ↦ Finset.mem_filter.mp ha)
    (by
      intro p hp
      have hp' := hpRich p hp
      have hd := contact_pool_restriction I L H hcover (fun a ↦ G.Adj (mate a) p)
      change 2*(l/3+1) ≤ (L.filter (fun a ↦ G.Adj (mate a) p)).card
      omega)
    conn
    (fun _ _ _ hz ↦ Finset.mem_filter.mp hz)
    (by
      intro h hh a ha hB
      have hB' : h ≠ a ∧ ¬G.Adj h a := hB
      apply hlk.trans
      exact common_free_pool_card G J hJG hs Z a h k hk hB'.1.symm
        (hIZ _ (hLI ha)) (hIZ _ (hHI hh)) (fun he ↦ hB'.2 he.symm)
        (hheavy _ (hLI ha)) (hheavy _ (hHI hh)) hno)
  exact hno ⟨u,c,hc,hcL.trans hv⟩

#print axioms cover_forbids_many_rich_ports
end StrongCliqueWeighted
