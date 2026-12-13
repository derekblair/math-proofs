import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.State
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Orders17.Helpers

/-!
# From one bounded search to all smaller orders

A vertex of maximum degree D in a minimal counterexample has cubic neighbours.
The matching in its neighbourhood determines a canonical radius-two prefix.
Embed that labelling into a larger vertex set, adding isolated vertices only.
A cycle cannot visit an added vertex.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric

open SimpleGraph Completion Royle15

universe u

/-- Padding a graph by isolated vertices cannot introduce a dyadic cycle. -/
theorem avoids_map {V W : Type*} {G : SimpleGraph V} (f : V ↪ W)
    (h : ¬HasDyadicCycle G) : ¬HasDyadicCycle (G.map f) := by
  rintro ⟨k, u, c, hc, hl⟩
  let e := SimpleGraph.Embedding.map f G
  have hr : ∀ x ∈ c.support, x ∈ Set.range e := by
    intro x hx
    have hs : x ∈ (G.map f).support := by
      rw [mem_support_iff_not_isIsolated]
      exact fun hi => hc.not_nil (Walk.nil_of_isIsolated_of_mem_support hi hx)
    rw [support_map] at hs
    obtain ⟨a, _, ha⟩ := hs
    exact ⟨a, ha⟩
  let p := c.induce (Set.range e) hr
  have he : p.map (SimpleGraph.Embedding.induce _).toHom = c := Walk.map_induce c hr
  have hp : p.IsCycle := Walk.IsCycle.of_map (by rw [he]; exact hc :
      (p.map (SimpleGraph.Embedding.induce _).toHom).IsCycle)
  have hlen : p.length = 2 ^ k := by
    have hl' := congrArg (fun q : (G.map f).Walk u u => q.length) he
    exact (Walk.length_map _ _).symm.trans (hl'.trans hl)
  exact h ((hasDyadicCycle_iff_of_iso e.isoInduceRange).mpr ⟨k, _, p, hp, hlen⟩)

/-- A fixed-order search must exclude every feasible pair of maximum degree
and number of edges between neighbours of the root. -/
def Covered (n : ℕ) : Prop :=
  ∀ D t : ℕ, 3 ≤ D → 2 * t ≤ D → 1 + 3 * D - 2 * t ≤ n →
    Refuted n D (ddInit n (ddEdgesH1 D t) [])

private theorem padded {m n D : ℕ} {H : SimpleGraph (Fin m)} [DecidableRel H.Adj]
    (h : Candidate D H) (hle : m ≤ n) [DecidableRel (H.map (Fin.castLEEmb hle)).Adj] :
    Candidate D (H.map (Fin.castLEEmb hle)) := by
  let f := Fin.castLEEmb hle
  refine ⟨?_, ?_, avoids_map f h.avoids⟩
  · intro a b hab
    obtain ⟨u,v,huv,rfl,rfl⟩ := (map_adj f H a b).mp hab
    rw [degree_map_apply]
    exact h.lower _ _ huv
  · intro a
    by_cases ha : 0 < (H.map f).degree a
    · obtain ⟨b, hab⟩ := ((H.map f).degree_pos_iff_exists_adj a).mp ha
      obtain ⟨u,_,_,rfl,_⟩ := (map_adj f H a b).mp hab
      rw [degree_map_apply]
      exact h.upper u
    · exact (Nat.eq_zero_of_not_pos ha).le.trans (Nat.zero_le _)

/-- The same refutation works at every smaller order. -/
theorem exclude_minimal {n : ℕ} (proofs : Covered n) {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (hle : Fintype.card V ≤ n) : False := by
  classical
  let _ := hG.nonempty
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  have hmax (v : V) : G.degree v ≤ G.degree r := (G.degree_le_maxDegree v).trans_eq hr
  have hnear (v : V) (hv : v ∈ G.neighborFinset r) : G.degree v = 3 := by
    by_cases h : 4 ≤ G.degree r
    · exact mem_lowVerts.mp (hG.adj_high_mem_low (mem_highVerts.mpr h)
        ((G.mem_neighborFinset _ _).mp hv))
    have := hmax v
    have := hG.min_deg v
    omega
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  obtain ⟨t, e, ht, hb, _, he, hEr, hE⟩ :=
    Orders17.m17_exists_star_outside_equiv hG.min_deg no4 r hnear
  let H := G.comap e
  let iso : H ≃g G := comapIso G e
  have hH : Candidate (G.degree r) H := by
    refine ⟨fun u _ _ => ?_, fun u => ?_, fun h => hG.no_dyadic
      ((hasDyadicCycle_iff_of_iso iso).mp h)⟩
    · rw [← iso.degree_eq]
      exact hG.min_deg _
    rw [← iso.degree_eq]
    change G.degree (e u) ≤ cap (G.degree r) u
    unfold cap
    split
    · rename_i h
      have hm : (0, u.val) ∈ ddEdgesH1 (G.degree r) t := by
        simp only [ddEdgesH1, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl (Or.inl ⟨u.val - 1, by omega, by ext <;> omega⟩))
      apply le_of_eq
      apply hnear
      rw [mem_neighborFinset, ← he]
      exact hE _ hm _ u.isLt
    · exact hmax _
  let f := Fin.castLEEmb hle
  let K := H.map f
  have hK : Candidate (G.degree r) K := padded hH hle
  apply proofs _ _ (hG.min_deg r) ht (hb.trans hle) K hK
  · refine ddInit_inv (fun p hp => ⟨(hEr p hp).1.trans_le hle, (hEr p hp).2.trans_le hle⟩)
      (fun _ h => nomatch h) ?_ (fun _ h => nomatch h)
    intro p hp _ _
    have ha : H.Adj ⟨p.1, (hEr p hp).1⟩ ⟨p.2, (hEr p hp).2⟩ :=
      hE p hp _ _
    exact (map_adj_apply (f := f)).mpr ha
  · intro i j h
    change pb n 0 i j = true at h
    rw [pb_zero] at h
    contradiction

/-- No connectedness, diameter or degree-profile restriction on the original graph. -/
theorem hasDyadicCycle_of_covered {n : ℕ} (proofs : Covered n) {V : Type u}
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hle : Fintype.card V ≤ n) : HasDyadicCycle G := by
  by_contra hno
  obtain ⟨k, H, _, hk, hH⟩ := exists_min_counterexample ⟨‹Nonempty V›, hmin, hno⟩
  exact exclude_minimal proofs hH (by rw [Fintype.card_fin]; exact hk.trans hle)

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric
