import CoverCycleAssembly

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- The full physical cover-cycle construction, starting from contact pool
sizes rather than any supplied choice of endpoints or paths. -/
theorem cover_cycle_from_pools (G : SimpleGraph V) (L H Z M R : Finset V)
    (cl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → G.Adj a b)
    (hLH : Disjoint L H) (hLZ : Disjoint L Z) (hHZ : Disjoint H Z)
    (hLM : Disjoint L M) (hLR : Disjoint L R) (hMR : Disjoint M R)
    (hOff : Disjoint (M∪R) (H∪Z))
    (mate : V → V)
    (hm : ∀ a ∈ L, mate a ∈ M)
    (hi : ∀ a ∈ L, ∀ b ∈ L, mate a = mate b → a = b)
    (he : ∀ a ∈ L, G.Adj a (mate a))
    (ports : List V) (hpn : ports.Nodup) (hpR : ∀ p ∈ ports, p ∈ R)
    (rp : V → Finset V)
    (hPr : ∀ p ∈ ports, ∀ a ∈ rp p, a ∈ L ∧ G.Adj (mate a) p)
    (hr : ∀ p ∈ ports, 2*ports.length ≤ (rp p).card)
    (hubs : List V) (hhn : hubs.Nodup) (hH : ∀ h ∈ hubs, h ∈ H)
    (forced : V → Bool) (pool : V → Finset V) (conn : V → V → Finset V)
    (hSize : ∀ h ∈ hubs, 2*hubs.length+2*ports.length ≤ (pool h).card)
    (hL : ∀ h ∈ hubs, ∀ a ∈ pool h, a ∈ L)
    (hE : ∀ h ∈ hubs, forced h = false → ∀ a ∈ pool h, G.Adj a h)
    (hC : ∀ h ∈ hubs, forced h = true → ∀ a ∈ pool h,
      2*(hubs.filter forced).length ≤ (conn a h).card)
    (hConn : ∀ h a z, z ∈ conn a h → z ∈ Z ∧ G.Adj a z ∧ G.Adj z h)
    (j : ℕ) (hfree : 2*ports.length+2*hubs.length+j+2 ≤ L.card)
    (hpos : 0 < ports.length ∨ 0 < hubs.length ∨ j+3 ≤ L.card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      c.length+j = L.card+hubs.length+2*(hubs.filter forced).length+3*ports.length := by
  obtain ⟨P,hP,hPN,hPL,hPC,hPS⟩ := allocate_rich_port_footprint
    G L M R mate hLM hLR hMR hm hi he ports hpn hpR rp hPr hr
  obtain ⟨Q,hQ,hQN,hQC,hQL,hQS,hQU⟩ := allocate_hub_blocks
    G L H Z (P.flatten.toFinset ∩ L) hLH hLZ hHZ Finset.inter_subset_right
    hubs hhn hH forced pool conn (by intro h hh; rw [hPC]; exact hSize h hh)
    hL hE hC hConn
  have support_union (U W : Finset V) (l : List V)
      (hs : ∀ a ∈ l, a ∈ L ∨ a ∈ U ∨ a ∈ W) :
      ∀ a ∈ l, a ∈ L ∨ a ∈ U∪W := by
    intro a ha
    rcases hs a ha with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_union_left _ hx)
    · exact Or.inr (Finset.mem_union_right _ hx)
  obtain ⟨u,c,hcy,hLen⟩ := mixed_cover_cycle G L (M∪R) (H∪Z) cl hOff P Q
    (2*ports.length) (2*hubs.length) j hP hQ hPN hQN
    (support_union _ _ _ hPS) (support_union _ _ _ hQS) hQU hPC hQC hfree
    (by rcases hpos with h | h | h <;> omega)
  exact ⟨u,c,hcy,by omega⟩

#print axioms cover_cycle_from_pools
end StrongCliqueWeighted
