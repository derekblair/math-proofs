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
def CoveredFrom (n lo : ℕ) : Prop :=
  ∀ D t : ℕ, lo ≤ D → 2 * t ≤ D → 1 + 3 * D - 2 * t ≤ n →
    Refuted n D (ddInit n (ddEdgesH1 D t) [])

/-- The full set of rooted cases at order `n`. -/
abbrev Covered (n : ℕ) : Prop := CoveredFrom n 3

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

/-- The star and its exterior neighbours fit in the prescribed initial labels. -/
theorem star_bounds {m D t : ℕ} (ht : 2 * t ≤ D) (hb : 1 + 3 * D - 2 * t ≤ m) :
    ∀ p ∈ ddEdgesH1 D t, p.1 < m ∧ p.2 < m := by
  intro p hp
  simp only [ddEdgesH1, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl | rfl⟩) <;>
    dsimp only <;> omega

/-- Refuting a rooted prefix at a larger order suffices at every smaller
order where its labels fit. All additional vertices remain isolated. -/
theorem CoveredFrom.mono {m n lo : ℕ} (proofs : CoveredFrom n lo) (hle : m ≤ n) :
    CoveredFrom m lo := by
  classical
  intro D t hd ht hb G _ hG hI _
  have hr := star_bounds ht hb
  let f := Fin.castLEEmb hle
  apply proofs D t hd ht (hb.trans hle) (G.map f) (padded hG hle)
  · refine ddInit_inv (fun p hp => ⟨(hr p hp).1.trans_le hle, (hr p hp).2.trans_le hle⟩)
      (fun _ h => nomatch h) ?_ (fun _ h => nomatch h)
    intro p hp _ _
    have ha : G.Adj ⟨p.1,(hr p hp).1⟩ ⟨p.2,(hr p hp).2⟩ :=
      hI.pos _ _ ((pb_pairListMask _ hr (hr p hp).1 (hr p hp).2).mpr (Or.inl hp))
    exact (map_adj_apply (f := f)).mpr ha
  · intro i j h
    change pb n 0 i j = true at h
    rw [pb_zero] at h
    contradiction

/-- Attach a further interval of degrees to a proof for all higher degrees. -/
theorem CoveredFrom.extend {m n lo hi : ℕ} (proofs : CoveredFrom n hi) (hle : m ≤ n)
    (extra : ∀ D t : ℕ, lo ≤ D → D < hi → 2 * t ≤ D → 1 + 3 * D - 2 * t ≤ m →
      Refuted m D (ddInit m (ddEdgesH1 D t) [])) : CoveredFrom m lo := by
  intro D t hd ht hb
  by_cases h : D < hi
  · exact extra D t hd h ht hb
  · exact proofs.mono hle D t (by omega) ht hb

/-- A labelled star of the full degree records every edge incident with its centre. -/
theorem seal_root {n d : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {t : ℕ}
    (h0 : 0 < n) (hd : H.degree ⟨0,h0⟩ = d)
    (hr : ∀ p ∈ ddEdgesH1 d t, p.1 < n ∧ p.2 < n)
    (he : ∀ p ∈ ddEdgesH1 d t, ∀ (a : p.1 < n) (b : p.2 < n), H.Adj ⟨p.1,a⟩ ⟨p.2,b⟩) :
    Inv H (pairListMask n (ddEdgesH1 d t)) 0 1 := by
  have hI : Inv H (pairListMask n (ddEdgesH1 d t)) 0 0 :=
    ddInit_inv (NonE := []) hr (fun _ h => nomatch h) he (fun _ h => nomatch h)
  refine ⟨hI.pos, hI.neg, hI.symm, ?_⟩
  intro a b ha hab
  have hh : a = ⟨0,h0⟩ := by
    change tb (Nat.shiftLeft 1 0) a = true at ha
    rw [tb_one_shiftLeft, decide_eq_true_iff] at ha
    exact Fin.ext ha.symm
  subst a
  let L := (List.range d).map Nat.succ
  have hr' : ∀ i ∈ L, i < n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have hm : (0,j+1) ∈ ddEdgesH1 d t := by
      simp only [ddEdgesH1, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨j,hj,rfl⟩))
    exact (hr _ hm).2
  have hp (i : Fin n) (hi : i ∈ finsetOf n L) :
      pb n (pairListMask n (ddEdgesH1 d t)) 0 i = true := by
    simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp hi
    refine (pb_pairListMask _ hr h0 i.isLt).mpr (Or.inl ?_)
    simp only [ddEdgesH1, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨j,hj,Prod.ext rfl hji⟩))
  have hs : finsetOf n L ⊆ H.neighborFinset ⟨0,h0⟩ := by
    intro i hi
    exact (H.mem_neighborFinset _ _).mpr (hI.pos _ _ (hp i hi))
  have hc : (H.neighborFinset ⟨0,h0⟩).card ≤ (finsetOf n L).card := by
    rw [card_neighborFinset_eq_degree, hd, card_finsetOf_eq n hr'
      (List.nodup_range.map Nat.succ_injective)]
    simp [L]
  apply hp b
  rw [Finset.eq_of_subset_of_card_le hs hc, mem_neighborFinset]
  exact hab

/-- Only the root and its neighbourhood need the degree hypotheses used by the labelling.
In particular, a single hub can be treated directly without passing to a minimal graph. -/
theorem CoveredFrom.cycle {n lo : ℕ} (proofs : CoveredFrom n lo) {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : ∀ v, 3 ≤ G.degree v)
    (r : V) (hd : lo ≤ G.degree r) (hmax : ∀ v, G.degree v ≤ G.degree r)
    (hnear : ∀ v ∈ G.neighborFinset r, G.degree v = 3)
    (hle : Fintype.card V ≤ n) : HasDyadicCycle G := by
  classical
  by_contra hno
  have no4 : ¬HasCycleOfLength G 4 := fun h => hno h.hasDyadicCycle_of_four
  obtain ⟨t, e, ht, hb, _, he, hEr, hE⟩ :=
    Orders17.m17_exists_star_outside_equiv hmin no4 r hnear
  let H := G.comap e
  let iso : H ≃g G := comapIso G e
  have hH : Candidate (G.degree r) H := by
    refine ⟨fun u _ _ => ?_, fun u => ?_, fun h => hno
      ((hasDyadicCycle_iff_of_iso iso).mp h)⟩
    · rw [← iso.degree_eq]
      exact hmin _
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
  apply proofs _ _ hd ht (hb.trans hle) K hK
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

/-- A surviving minimal counterexample has maximum degree below the checked range. -/
theorem CoveredFrom.maxDegree_lt {n lo : ℕ} (proofs : CoveredFrom n lo)
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) (hle : Fintype.card V ≤ n) : G.maxDegree < lo := by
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
  by_contra! hd
  exact hG.no_dyadic (proofs.cycle hG.min_deg r (hd.trans_eq hr) hmax hnear hle)

/-- The same refutation works at every smaller order. -/
theorem exclude_minimal {n : ℕ} (proofs : Covered n) {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (hle : Fintype.card V ≤ n) : False := by
  let _ := hG.nonempty
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  exact Nat.not_lt_of_le ((hG.min_deg r).trans_eq hr.symm) (proofs.maxDegree_lt hG hle)

/-- No connectedness, diameter or degree-profile restriction on the original graph. -/
theorem hasDyadicCycle_of_covered {n : ℕ} (proofs : Covered n) {V : Type u}
    [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v) (hle : Fintype.card V ≤ n) : HasDyadicCycle G := by
  by_contra hno
  obtain ⟨k, H, _, hk, hH⟩ := exists_min_counterexample ⟨‹Nonempty V›, hmin, hno⟩
  exact exclude_minimal proofs hH (by rw [Fintype.card_fin]; exact hk.trans hle)

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric
