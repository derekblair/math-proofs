import DenseWordCycle

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- Once each port uses two root vertices and inserts three others,
fill the residual root slots with singleton blocks, omitting exactly j. -/
theorem dense_cycle_after_port_padding (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (D m j : ℕ)
    (hcap : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (hR : 2*m+j ≤ I.card) (hC : 4*D+3+m+j ≤ I.card)
    (P : List (List V)) (hA : ∀ p ∈ P, AnchoredBlock G.Adj I p)
    (hN : P.flatten.Nodup) (hL : P.length=m) (hPL : P.flatten.length=5*m)
    (hF : (P.flatten.toFinset ∩ I).card=2*m) :
    ∃ a : V, ∃ c : G.Walk a a, c.IsCycle ∧ c.length=I.card-j+3*m := by
  classical
  let Q := I \ P.flatten.toFinset
  have hQ : Q.card+2*m = I.card := by
    have hh := Finset.card_sdiff_add_card_inter I P.flatten.toFinset
    rw [Finset.inter_comm,hF] at hh
    exact hh
  obtain ⟨U,hU,hUC⟩ := Finset.exists_subset_card_eq
    (show I.card-2*m-j ≤ Q.card by omega)
  let L := U.toList.map (fun a ↦ [a])
  have hLF : L.flatten = U.toList := by
    change (U.toList.map (fun a ↦ [a])).flatten = _
    induction U.toList with
    | nil => rfl
    | cons a t ih => simp [ih]
  have hLL : L.length = U.card := by simp [L]
  have hNZ : (P++L).flatten.Nodup := by
    rw [List.flatten_append,hLF]
    apply List.nodup_append.mpr
    refine ⟨hN,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp hb))).2 (List.mem_toFinset.mpr ha)
  have hAZ : ∀ p ∈ P++L, AnchoredBlock G.Adj I p := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hA p hp
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      exact anchored_singleton G.Adj I ((Finset.mem_sdiff.mp (hU (Finset.mem_toList.mp ha))).1)
  obtain ⟨a,c,hc,hCl⟩ := cycle_from_dense_word_pack G I D hcap (P++L) (by
    rw [List.length_append,hL,hLL,hUC]
    omega) hAZ hNZ
  rw [List.flatten_append,List.length_append,hPL,hLF,Finset.length_toList,hUC] at hCl
  exact ⟨a,c,hc,by omega⟩

/-- Dense roots plus m disjoint rich ports force a prescribed-length
cycle, without requiring the chosen pairs of roots to be adjacent. -/
theorem dense_cycle_from_rich_ports (G : SimpleGraph V) [DecidableRel G.Adj]
    (I M R : Finset V) (mate : V → V)
    (hIM : Disjoint I M) (hIR : Disjoint I R) (hMR : Disjoint M R)
    (hm : ∀ a ∈ I, mate a ∈ M)
    (hi : ∀ a ∈ I, ∀ b ∈ I, mate a = mate b → a = b)
    (he : ∀ a ∈ I, G.Adj a (mate a))
    (D j : ℕ)
    (hcap : ∀ a ∈ I, (I.filter (fun b ↦ b ≠ a ∧ ¬G.Adj a b)).card ≤ D)
    (ports : List V) (hpn : ports.Nodup) (hpR : ∀ p ∈ ports, p ∈ R)
    (pool : V → Finset V)
    (hpool : ∀ p ∈ ports, ∀ a ∈ pool p, a ∈ I ∧ G.Adj (mate a) p)
    (hs : ∀ p ∈ ports, 2*ports.length ≤ (pool p).card)
    (hR : 2*ports.length+j ≤ I.card) (hC : 4*D+3+ports.length+j ≤ I.card) :
    ∃ a : V, ∃ c : G.Walk a a, c.IsCycle ∧ c.length=I.card-j+3*ports.length := by
  obtain ⟨w,hw,hcontact,hn,_⟩ := fresh_pool_pairs pool ports ∅ (by intro p hp; simpa using hs p hp)
  have hh : ∀ x ∈ w, x.1 ∈ I ∧ x.2.2 ∈ I ∧ x.2.1 ∈ R ∧
      G.Adj (mate x.1) x.2.1 ∧ G.Adj (mate x.2.2) x.2.1 := by
    intro x hx
    have hp : x.2.1 ∈ ports := hw ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨ha,hb⟩ := hcontact x hx
    obtain ⟨haL,haG⟩ := hpool _ hp _ ha
    obtain ⟨hbL,hbG⟩ := hpool _ hp _ hb
    exact ⟨haL,hbL,hpR _ hp,haG,hbG⟩
  have hh' : ∀ x ∈ w, x.1 ∈ I ∧ x.2.2 ∈ I ∧ x.2.1 ∈ R := by
    intro x hx
    obtain ⟨ha,hb,hr,_,_⟩ := hh x hx
    exact ⟨ha,hb,hr⟩
  obtain ⟨hA,hN,hL⟩ := rich_port_block_pack G I M R mate hIM hIR hMR hm hi he w
    (hw.symm ▸ hpn) hn hh
  have hwL : w.length = ports.length := by simpa using congrArg List.length hw
  have hF := rich_port_root_card I M R mate hIM hIR hm w hh' hn
  rw [hwL] at hF hL
  exact dense_cycle_after_port_padding G I D ports.length j hcap hR hC
    (w.map (richPortWord mate)) hA hN (by simpa using hwL) hL hF

#print axioms dense_cycle_after_port_padding
#print axioms dense_cycle_from_rich_ports
end StrongCliqueWeighted
