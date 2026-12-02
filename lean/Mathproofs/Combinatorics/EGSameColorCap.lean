import Mathlib

namespace EGThreeDefects

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Adjoin one undirected edge, with no loop if a = b. -/
def sameColorCap (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (G.edgeSet ∪ ({s(a, b)} : Set (Sym2 V)))

private theorem cap_walk_parity [DecidableEq V] (c : V → Bool)
    (hc : ∀ ⦃x y : V⦄, G.Adj x y → c x ≠ c y)
    {a b : V} (hab : c a = c b) {x y : V}
    (p : (sameColorCap G a b).Walk x y) :
    p.length % 2 = (p.edges.count s(a, b) + if c x = c y then 0 else 1) % 2 := by
  induction p with
  | nil => simp
  | @cons x y z e q ih =>
    have he : c x = c y ↔ s(x, y) = s(a, b) := by
      constructor
      · intro h
        have hm := (SimpleGraph.fromEdgeSet_adj _).mp e
        have hu : s(x, y) ∈ G.edgeSet ∨ s(x, y) ∈ ({s(a, b)} : Set (Sym2 V)) := hm.1
        rcases hu with hG | hcap
        · exact (hc ((SimpleGraph.mem_edgeSet G).mp hG) h).elim
        · exact Set.mem_singleton_iff.mp hcap
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
        · simpa only [hxa, hyb] using hab
        · simpa only [hxb, hya] using hab.symm
    have hbeq : (s(x, y) == s(a, b)) = (c x == c y) := by
      by_cases h : c x = c y
      · simp [h, he.mp h]
      · have hs : s(x, y) ≠ s(a, b) := fun hs => h (he.mpr hs)
        simp [h, hs]
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.edges_cons, List.count_cons, hbeq]
    cases hx : c x <;> cases hy : c y <;> cases hz : c z <;>
      simp [hx, hy, hz] at ih ⊢ <;> omega

/-- Any even simple cycle in the augmented graph is already a cycle of the old graph. -/
theorem even_cycle_of_sameColorCap [DecidableEq V] (c : V → Bool)
    (hc : ∀ ⦃x y : V⦄, G.Adj x y → c x ≠ c y)
    {a b : V} (hab : c a = c b) {v : V}
    (p : (sameColorCap G a b).Walk v v) (hp : p.IsCycle)
    (heven : p.length % 2 = 0) :
    ∃ q : G.Walk v v, q.IsCycle ∧ q.length = p.length := by
  have hn : s(a, b) ∉ p.edges := by
    intro hm
    have ht : p.IsTrail := hp.isCircuit.isTrail
    have hcount := ht.count_edges_eq_one hm
    have hpar := cap_walk_parity c hc hab p
    simp [hcount, heven] at hpar
  have htransfer : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    have hmem := p.edges_subset_edgeSet he
    rw [sameColorCap, SimpleGraph.edgeSet_fromEdgeSet] at hmem
    have hu : e ∈ G.edgeSet ∨ e ∈ ({s(a, b)} : Set (Sym2 V)) := hmem.1
    rcases hu with hG | hs
    · exact hG
    · exact (hn ((Set.mem_singleton_iff.mp hs) ▸ he)).elim
  refine ⟨p.transfer G htransfer, ?_, ?_⟩
  · exact (SimpleGraph.Walk.isCycle_transfer htransfer).mpr hp
  · exact p.length_transfer htransfer

/-- Same-color cap cannot introduce a simple cycle of a positive power-of-two length. -/
theorem sameColorCap_no_dyadic [DecidableEq V] (c : V → Bool)
    (hc : ∀ ⦃x y : V⦄, G.Adj x y → c x ≠ c y)
    {a b : V} (hab : c a = c b)
    (hG : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      ∀ k : ℕ, 0 < k → p.length ≠ 2 ^ k)
    (v : V) (p : (sameColorCap G a b).Walk v v) (hp : p.IsCycle)
    (k : ℕ) (hk : 0 < k) : p.length ≠ 2 ^ k := by
  intro heq
  have heven : p.length % 2 = 0 := by
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ] at heq
      omega
  obtain ⟨q, hq, hlen⟩ := even_cycle_of_sameColorCap c hc hab p hp heven
  exact hG v q hq k hk (hlen.trans heq)

#print axioms EGThreeDefects.even_cycle_of_sameColorCap
#print axioms EGThreeDefects.sameColorCap_no_dyadic

/-- If an augmented walk does not use the new edge, its old-graph transfer is valid. -/
private theorem cap_edges_from_old {a b v w : V}
    (p : (sameColorCap G a b).Walk v w) (hn : s(a, b) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := by
  intro e he
  have hmem := p.edges_subset_edgeSet he
  rw [sameColorCap, SimpleGraph.edgeSet_fromEdgeSet] at hmem
  rcases hmem.1 with hG | hcap
  · exact hG
  · exact (hn ((Set.mem_singleton_iff.mp hcap) ▸ he)).elim

private theorem path_of_cap_first {a b : V}
    (p : (sameColorCap G a b).Walk a a) (hp : p.IsCycle) (hs : p.snd = b) :
    ∃ q : G.Walk b a, q.IsPath ∧ q.length + 1 = p.length := by
  have hc : (SimpleGraph.Walk.cons (p.adj_snd hp.not_nil) p.tail).IsCycle := by
    rw [p.cons_tail_eq hp.not_nil]
    exact hp
  obtain ⟨hpath, hn⟩ := (SimpleGraph.Walk.cons_isCycle_iff p.tail _).mp hc
  have heq : s(a, p.snd) = s(a, b) := congrArg (fun x => s(a, x)) hs
  rw [heq] at hn
  have htransfer := cap_edges_from_old p.tail hn
  let q := p.tail.transfer G htransfer
  have hq : q.IsPath := (SimpleGraph.Walk.isPath_transfer htransfer).mpr hpath
  have hlen : q.length = p.tail.length := p.tail.length_transfer htransfer
  refine ⟨q.copy hs rfl, (SimpleGraph.Walk.isPath_copy q hs rfl).mpr hq, ?_⟩
  rw [SimpleGraph.Walk.length_copy, hlen]
  exact SimpleGraph.Walk.length_tail_add_one hp.not_nil

/-- An actual simple cycle after adding one edge either transfers unchanged to the old graph
or consists of an old simple terminal path plus the new edge, in one of its orientations. -/
theorem cycle_or_old_path_of_cap [DecidableEq V] {a b v : V}
    (p : (sameColorCap G a b).Walk v v) (hp : p.IsCycle) :
    (∃ q : G.Walk v v, q.IsCycle ∧ q.length = p.length) ∨
      (∃ q : G.Walk b a, q.IsPath ∧ q.length + 1 = p.length) := by
  by_cases hm : s(a, b) ∈ p.edges
  · right
    have ha := p.fst_mem_support_of_mem_edges hm
    let c := p.rotate a ha
    have hc : c.IsCycle := hp.rotate ha
    have hmem : s(a, b) ∈ c.edges := (p.rotate_edges a ha).perm.mem_iff.mpr hm
    have hba : b ∈ c.toSubgraph.neighborSet a :=
      SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr hmem
    rw [hc.neighborSet_toSubgraph_endpoint] at hba
    push _ ∈ _ at hba
    rcases hba with h | h
    · obtain ⟨q, hq, hl⟩ := path_of_cap_first c hc h.symm
      exact ⟨q, hq, hl.trans (p.length_rotate a ha)⟩
    · have hs : c.reverse.snd = b := (c.snd_reverse).trans h.symm
      obtain ⟨q, hq, hl⟩ := path_of_cap_first c.reverse hc.reverse hs
      exact ⟨q, hq, hl.trans (c.length_reverse.trans (p.length_rotate a ha))⟩
  · left
    have ht := cap_edges_from_old p hm
    exact ⟨p.transfer G ht, (SimpleGraph.Walk.isCycle_transfer ht).mpr hp,
      p.length_transfer ht⟩

#print axioms EGThreeDefects.cycle_or_old_path_of_cap

end EGThreeDefects
