import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15.All
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.SmallOrders
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Doubling

/-!
# Royle's theorem (`n ≤ 15`) for general Erdős–Gyárfás counterexamples (PR #140)

Proves unconditionally (with no diameter assumption) that every nonempty finite simple graph of
order `n ≤ 15` and minimum degree at least three contains a dyadic cycle (`hasDyadicCycle_of_le_15`,
equivalently `IsMinCounterexample.sixteen_le_card`):

* Orders `n ≤ 9` are handled purely analytically (`SmallOrders.lean`);
* Orders `10 ≤ n ≤ 15` reduce by Theorem 3.7 (`3h + 3 ≤ n`) and the `h = 4` sharpening
  (`card_lowVertsOf_two_le_four_of_high_eq_four`) to `h = |highVerts G| ∈ {0, 1, 2, 3}`
  (`IsMinCounterexample.high_le_three_of_le_15`);
* Each of the four regimes `h = 0, 1, 2, 3` is normalized to a canonical bijection `Fin n ≃ V`
  matching the diameter-free, kernel-checked certificates in `Royle15/All.lean`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph Finset Completion Royle15

universe u

section Helpers

variable {V : Type u}

/-- Any finite subset `S` whose induced subgraph has maximum degree `≤ 1` can be ordered as `t`
disjoint adjacent pairs followed by `#S - 2t` isolated vertices. -/
private theorem exists_matching_enum [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset V)
    (hdeg1 : ∀ u ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj u a → G.Adj u b → a = b) :
    ∃ (t : ℕ) (L : List V),
      2 * t ≤ #S ∧ L.Nodup ∧ L.length = #S ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        (G.Adj L[i] L[j] ↔ ∃ k < t, i = 2 * k ∧ j = 2 * k + 1)) := by
  suffices ∀ (n : ℕ) (S : Finset V), #S = n →
      (∀ u ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj u a → G.Adj u b → a = b) →
      ∃ (t : ℕ) (L : List V),
        2 * t ≤ #S ∧ L.Nodup ∧ L.length = #S ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧
        (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
          (G.Adj L[i] L[j] ↔ ∃ k < t, i = 2 * k ∧ j = 2 * k + 1)) from
    this #S S rfl hdeg1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hdeg1
    by_cases hex : ∃ u ∈ S, ∃ w ∈ S, G.Adj u w
    · obtain ⟨u, huS, w, hwS, huw⟩ := hex
      have huw_ne : u ≠ w := huw.ne
      let S' : Finset V := (S.erase u).erase w
      have hw_er : w ∈ S.erase u := Finset.mem_erase.mpr ⟨huw_ne.symm, hwS⟩
      have hcardS' : #S' = n - 2 := by
        dsimp only [S']
        rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem huS, hcard]
        omega
      have hn2 : 2 ≤ n := by
        have hsub : ({u, w} : Finset V) ⊆ S := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_pair huw_ne, hcard] at this
        exact this
      have hsubS' : S' ⊆ S := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      obtain ⟨t', L', ht', hnd', hlen', hmem', hadj'⟩ :=
        ih (n - 2) (by omega) S' hcardS' fun x hx a ha b hb =>
          hdeg1 x (hsubS' hx) a (hsubS' ha) b (hsubS' hb)
      refine ⟨t' + 1, u :: w :: L', by omega, ?_, by simp [hlen', hcardS', hcard]; omega, ?_, ?_⟩
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, hnd'⟩
        · simp only [List.mem_cons, not_or]
          exact ⟨huw_ne, fun h => (Finset.notMem_erase u S)
            (Finset.mem_of_mem_erase ((hmem' u).mp h))⟩
        · exact fun h => (Finset.notMem_erase w (S.erase u)) ((hmem' w).mp h)
      · intro v
        simp only [List.mem_cons, hmem']
        constructor
        · rintro (rfl | rfl | hv)
          · exact huS
          · exact hwS
          · exact hsubS' hv
        · intro hvS
          by_cases hvu : v = u
          · exact Or.inl hvu
          · by_cases hvw : v = w
            · exact Or.inr (Or.inl hvw)
            · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hvw, Finset.mem_erase.mpr ⟨hvu, hvS⟩⟩))
      · intro i j hi hj hij
        match i, j with
        | 0, 0 => omega
        | 0, 1 =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact ⟨fun _ => ⟨0, by omega, rfl, rfl⟩, fun _ => huw⟩
        | 0, j' + 2 =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hj' : j' < L'.length := by simp at hj; omega
          have hmemj : L'[j'] ∈ S' := (hmem' _).mp (List.getElem_mem hj')
          have hne_w : L'[j'] ≠ w := Finset.ne_of_mem_erase hmemj
          constructor
          · intro h
            exact (hne_w (hdeg1 u huS L'[j'] (hsubS' hmemj) w hwS h huw)).elim
          · rintro ⟨k, -, h1, h2⟩; omega
        | 1, 0 => omega
        | 1, 1 => omega
        | 1, j' + 2 =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hj' : j' < L'.length := by simp at hj; omega
          have hmemj : L'[j'] ∈ S' := (hmem' _).mp (List.getElem_mem hj')
          have hne_u : L'[j'] ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmemj)
          constructor
          · intro h
            exact (hne_u (hdeg1 w hwS L'[j'] (hsubS' hmemj) u huS h huw.symm)).elim
          · rintro ⟨k, -, h1, _⟩; omega
        | i' + 2, 0 => omega
        | i' + 2, 1 => omega
        | i' + 2, j' + 2 =>
          simp only [List.getElem_cons_succ]
          have hi' : i' < L'.length := by simp at hi; omega
          have hj' : j' < L'.length := by simp at hj; omega
          rw [hadj' i' j' hi' hj' (by omega)]
          constructor
          · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨k + 1, by omega, by omega, by omega⟩
          · rintro ⟨k, hk, h1, h2⟩; exact ⟨k - 1, by omega, by omega, by omega⟩
    · push Not at hex
      refine ⟨0, S.toList, by omega, S.nodup_toList, S.length_toList,
        fun v => Finset.mem_toList, fun i j hi hj _ => ?_⟩
      constructor
      · intro h
        exact (hex S.toList[i] (Finset.mem_toList.mp (List.getElem_mem hi))
          S.toList[j] (Finset.mem_toList.mp (List.getElem_mem hj)) h).elim
      · rintro ⟨k, hk, _⟩; omega

/-- Extend a duplicate-free prefix `L` to a bijection `Fin (Fintype.card V) ≃ V` agreeing with `L`
on indices `< L.length`. -/
private noncomputable def equivOfNodupPrefix [Fintype V] [DecidableEq V]
    (L : List V) (hnd : L.Nodup) : Fin (Fintype.card V) ≃ V := by
  let rest : List V := (Finset.univ \ L.toFinset).toList
  let full : List V := L ++ rest
  have hfull_nd : full.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, Finset.nodup_toList _, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hy' := Finset.mem_toList.mp hy
    rw [Finset.mem_sdiff, List.mem_toFinset] at hy'
    exact hy'.2 hx
  have hlen_le : L.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    exact Finset.card_le_univ _
  have hfull_len : full.length = Fintype.card V := by
    dsimp only [full, rest]
    rw [List.length_append, Finset.length_toList,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup hnd]
    omega
  refine Equiv.ofBijective (fun i : Fin (Fintype.card V) => full[i.1]'(by omega)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => ?_, by simp⟩
  exact Fin.ext ((List.Nodup.getElem_inj_iff hfull_nd).mp hab)

private theorem equivOfNodupPrefix_lt [Fintype V] [DecidableEq V]
    (L : List V) (hnd : L.Nodup) {i : ℕ} (hi : i < L.length) (hi' : i < Fintype.card V) :
    equivOfNodupPrefix L hnd ⟨i, hi'⟩ = L[i] := by
  dsimp only [equivOfNodupPrefix, Equiv.ofBijective_apply]
  exact List.getElem_append_left hi

private theorem equivOfNodupPrefix_mem_iff [Fintype V] [DecidableEq V]
    (L : List V) (hnd : L.Nodup) {i : ℕ} (hi' : i < Fintype.card V) :
    equivOfNodupPrefix L hnd ⟨i, hi'⟩ ∈ L ↔ i < L.length := by
  constructor
  · intro hmem
    obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hmem
    have hj' : j < Fintype.card V := by
      have hlen_le : L.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
        exact Finset.card_le_univ _
      omega
    have hEq' : equivOfNodupPrefix L hnd ⟨i, hi'⟩ = equivOfNodupPrefix L hnd ⟨j, hj'⟩ := by
      rw [equivOfNodupPrefix_lt L hnd hj hj', hEq]
    have hij : i = j := congrArg Fin.val ((equivOfNodupPrefix L hnd).injective hEq')
    omega
  · intro hi
    rw [equivOfNodupPrefix_lt L hnd hi hi']
    exact List.getElem_mem hi

/-- Matching count from `exists_matching_enum` on `N(v)` equals `2 * t`. -/
private theorem card_matchedNbrs_eq_two_mul [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {t : ℕ} {L : List V}
    (ht : 2 * t ≤ L.length) (hnd : L.Nodup)
    (hmem : ∀ x, x ∈ L ↔ x ∈ G.neighborFinset v)
    (hadj : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      (G.Adj L[i] L[j] ↔ ∃ k < t, i = 2 * k ∧ j = 2 * k + 1)) :
    #(matchedNbrs G v) = 2 * t := by
  have heq : matchedNbrs G v = (L.take (2 * t)).toFinset := by
    ext x
    simp only [matchedNbrs, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hxN, w, hwN, hxw⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hmem x).mpr hxN)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem w).mpr hwN)
      have hij : i ≠ j := fun h => hxw.ne (by subst h; rfl)
      have hi2t : i < 2 * t := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · obtain ⟨k, hk, rfl, _⟩ := (hadj i j hi hj hlt).mp hxw; omega
        · obtain ⟨k, hk, _, rfl⟩ := (hadj j i hj hi hgt).mp hxw.symm; omega
      have hlen_take : (L.take (2 * t)).length = 2 * t := List.length_take_of_le ht
      have hget : (L.take (2 * t))[i]'(by omega) = L[i] := List.getElem_take
      rw [← hget]
      exact List.getElem_mem (by omega)
    · intro hxt
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxt
      have hlen_take : (L.take (2 * t)).length = 2 * t := List.length_take_of_le ht
      have hi2t : i < 2 * t := by omega
      have hiL : i < L.length := by omega
      rw [List.getElem_take]
      refine ⟨(hmem _).mp (List.getElem_mem hiL), ?_⟩
      by_cases hev : i % 2 = 0
      · refine ⟨L[i + 1]'(by omega), (hmem _).mp (List.getElem_mem (by omega)), ?_⟩
        exact (hadj i (i + 1) hiL (by omega) (by omega)).mpr ⟨i / 2, by omega, by omega, by omega⟩
      · refine ⟨L[i - 1]'(by omega), (hmem _).mp (List.getElem_mem (by omega)), ?_⟩
        exact ((hadj (i - 1) i (by omega) hiL (by omega)).mpr
          ⟨i / 2, by omega, by omega, by omega⟩).symm
  rw [heq, List.toFinset_card_of_nodup (hnd.take), List.length_take_of_le ht]

/-- Double-counting `E(H, L)`: `∑_{u ∈ H} d(u) ≤ |L| + |L₂|`. -/
private theorem IsMinCounterexample.sum_degrees_high_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G) :
    ∑ u ∈ highVerts G, G.degree u ≤ (Fintype.card V - #(highVerts G)) + #(lowVertsOf G 2) := by
  have hHL : #(lowVerts G) + #(highVerts G) = Fintype.card V :=
    card_lowVerts_add_highVerts hG.min_deg
  -- Rewrite LHS as sum over H of #(N(u) ∩ L), then swap sums
  have hlhs : ∑ u ∈ highVerts G, G.degree u =
      ∑ u ∈ highVerts G, ∑ w ∈ lowVerts G, if G.Adj u w then 1 else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset u ⊆ lowVerts G := fun w hw =>
      hG.adj_high_mem_low hu ((G.mem_neighborFinset _ _).mp hw)
    have heq : (lowVerts G).filter (G.Adj u) = G.neighborFinset u := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hG.adj_high_mem_low hu h, h⟩⟩
    rw [← heq, Finset.card_filter]
  rw [hlhs, Finset.sum_comm]
  -- For each w ∈ L, ∑_{u ∈ H} [G.Adj u w] ≤ 1 + [w ∈ L₂]
  have hper : ∀ w ∈ lowVerts G,
      (∑ u ∈ highVerts G, if G.Adj u w then 1 else 0) ≤
        1 + if w ∈ lowVertsOf G 2 then 1 else 0 := by
    intro w hw
    have hcnt : (∑ u ∈ highVerts G, if G.Adj u w then 1 else 0) =
        #(Finset.univ.filter fun u => G.Adj w u ∧ 4 ≤ G.degree u) := by
      rw [← Finset.card_filter]
      congr 1; ext u
      simp [mem_highVerts, G.adj_comm, and_comm]
    rw [hcnt]
    -- w has degree 3 and at least 1 low neighbour (R₂), so at most 2 high neighbours!
    obtain ⟨z, hzL, hwz⟩ := hG.exists_low_adj_of_low hw
    have hsub : (Finset.univ.filter fun u => G.Adj w u ∧ 4 ≤ G.degree u) ⊆
        (G.neighborFinset w).erase z := by
      intro u hu
      rw [Finset.mem_filter] at hu
      refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset _ _).mpr hu.2.1⟩
      rintro rfl
      have h1 := mem_lowVerts.mp hzL
      have h2 := hu.2.2
      omega
    have hle2 : #(Finset.univ.filter fun u => G.Adj w u ∧ 4 ≤ G.degree u) ≤ 2 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hwz),
        G.card_neighborFinset_eq_degree, mem_lowVerts.mp hw] at this
      exact this
    by_cases hw2 : w ∈ lowVertsOf G 2
    · simp only [hw2, ↓reduceIte]; omega
    · simp only [hw2, ↓reduceIte, add_zero]
      have hne2 : #(Finset.univ.filter fun u => G.Adj w u ∧ 4 ≤ G.degree u) ≠ 2 := fun h =>
        hw2 (mem_lowVertsOf.mpr ⟨mem_lowVerts.mp hw, h⟩)
      omega
  have hsum_le := Finset.sum_le_sum hper
  have hl2_sub : lowVertsOf G 2 ⊆ lowVerts G := Finset.filter_subset _ _
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hl2_sub, Nat.cast_id] at hsum_le
  omega

/-- Handshaking parity for high/low degree partition:
`∑_{u ∈ H} d(u) + 3 * (|V| - |H|)` is even. -/
private theorem handshaking_high_low [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : ∀ v : V, 3 ≤ G.degree v) :
    Even (∑ u ∈ highVerts G, G.degree u + 3 * (Fintype.card V - #(highVerts G))) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hunion : lowVerts G ∪ highVerts G = Finset.univ := by
    ext v; simp only [Finset.mem_union, mem_lowVerts, mem_highVerts, Finset.mem_univ, iff_true]
    have := hmin v; omega
  have hsplit : ∑ v : V, G.degree v =
      ∑ v ∈ lowVerts G, G.degree v + ∑ u ∈ highVerts G, G.degree u := by
    rw [← Finset.sum_union disjoint_lowVerts_highVerts, hunion]
  have hlow : ∑ v ∈ lowVerts G, G.degree v = 3 * #(lowVerts G) := by
    rw [Finset.sum_congr rfl fun v hv => mem_lowVerts.mp hv, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hHL := card_lowVerts_add_highVerts hmin
  rw [hsplit, hlow] at hsum
  exact ⟨#G.edgeFinset, by omega⟩

/-- **High-vertex count bound for `n ≤ 15`.** Every minimal counterexample of order `≤ 15` has at
most three vertices of degree `≥ 4`. -/
theorem IsMinCounterexample.high_le_three_of_le_15 [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G) (hle15 : Fintype.card V ≤ 15) :
    #(highVerts G) ≤ 3 := by
  classical
  have h3h := hG.three_mul_high_add_three_le
  by_contra hgt
  have hh4 : #(highVerts G) = 4 := by omega
  have hsum_lo : 4 * #(highVerts G) ≤ ∑ u ∈ highVerts G, G.degree u := by
    calc 4 * #(highVerts G) = ∑ _u ∈ highVerts G, 4 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ highVerts G, G.degree u :=
          Finset.sum_le_sum fun u hu => mem_highVerts.mp hu
  have hsum_hi := hG.sum_degrees_high_le
  have hl2 := hG.card_lowVertsOf_two_le_four_of_high_eq_four hh4
  omega

/-- Unified canonical star + matching + outside-neighbours embedding for `h = 0` (`D = 3`) and
`h = 1` (`4 ≤ D`). Given a vertex `v` whose neighbours all have degree `3`, produces `t`
(`2t ≤ d(v)`, `1 + 3d(v) - 2t ≤ |V|`) and a bijection `e : Fin n ≃ V` sending `0 ↦ v` and
witnessing every edge of `ddEdgesH1 (G.degree v) t`. -/
private theorem exists_star_outside_equiv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : ∀ u : V, 3 ≤ G.degree u) (no4 : ¬HasCycleOfLength G 4)
    (v : V) (hN3 : ∀ u ∈ G.neighborFinset v, G.degree u = 3) :
    ∃ (t : ℕ) (e : Fin (Fintype.card V) ≃ V),
      2 * t ≤ G.degree v ∧ 1 + 3 * G.degree v - 2 * t ≤ Fintype.card V ∧
      e ⟨0, by have := hmin v; have := G.degree_lt_card_verts v; omega⟩ = v ∧
      (∀ p ∈ ddEdgesH1 (G.degree v) t, p.1 < Fintype.card V ∧ p.2 < Fintype.card V) ∧
      (∀ p ∈ ddEdgesH1 (G.degree v) t, ∀ (h1 : p.1 < Fintype.card V) (h2 : p.2 < Fintype.card V),
        G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩)) := by
  let D := G.degree v
  have hNcard : #(G.neighborFinset v) = D := G.card_neighborFinset_eq_degree v
  have hdeg1 : ∀ u ∈ G.neighborFinset v, ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v,
      G.Adj u a → G.Adj u b → a = b := fun u hu a ha b hb =>
    neighbor_adj_unique_of_no_c4 no4 ((G.mem_neighborFinset _ _).mp hu)
      ((G.mem_neighborFinset _ _).mp ha) ((G.mem_neighborFinset _ _).mp hb)
  obtain ⟨t, N, htD, hNnd, hNlen, hNmem, hNadj⟩ := exists_matching_enum (G.neighborFinset v) hdeg1
  rw [hNcard] at htD hNlen
  have hmatched : #(matchedNbrs G v) = 2 * t :=
    card_matchedNbrs_eq_two_mul (by omega) hNnd hNmem hNadj
  have hbound : 1 + 3 * D - 2 * t ≤ Fintype.card V := by
    have := one_add_three_mul_sub_matched_le hmin no4 v
    rw [hmatched] at this; exact this
  let B1 : Finset V := insert v (G.neighborFinset v)
  -- For each i < 2t, N[i] has an outside neighbour not in B1
  have hex1 : ∀ i : Fin (2 * t), ∃ x : V, x ∉ B1 ∧ G.Adj (N[i.1]'(by omega)) x := by
    intro ⟨i, hi⟩
    have hiL : i < N.length := by omega
    have huN : N[i] ∈ G.neighborFinset v := (hNmem _).mp (List.getElem_mem hiL)
    have hvu : G.Adj v N[i] := (G.mem_neighborFinset _ _).mp huN
    -- N[i] has its partner w inside N(v)
    have hpart : ∃ w ∈ G.neighborFinset v, G.Adj N[i] w := by
      by_cases hev : i % 2 = 0
      · refine ⟨N[i + 1]'(by omega), (hNmem _).mp (List.getElem_mem (by omega)), ?_⟩
        exact (hNadj i (i + 1) hiL (by omega) (by omega)).mpr ⟨i / 2, by omega, by omega, by omega⟩
      · refine ⟨N[i - 1]'(by omega), (hNmem _).mp (List.getElem_mem (by omega)), ?_⟩
        exact ((hNadj (i - 1) i (by omega) hiL (by omega)).mpr
          ⟨i / 2, by omega, by omega, by omega⟩).symm
    obtain ⟨w, hwN, huw⟩ := hpart
    have hsub : G.neighborFinset N[i] ∩ B1 ⊆ {v, w} := by
      intro z hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_insert.mp hz.2 with rfl | hzN
      · exact Or.inl rfl
      · exact Or.inr (neighbor_adj_unique_of_no_c4 no4 hvu ((G.mem_neighborFinset _ _).mp hzN)
          ((G.mem_neighborFinset _ _).mp hwN) hz.1 huw)
    have hle2 : #(G.neighborFinset N[i] ∩ B1) ≤ 2 :=
      le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset N[i]) B1
    rw [G.card_neighborFinset_eq_degree, hN3 _ huN] at hsplit
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset N[i] \ B1))
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx
    exact ⟨x, hx.2, hx.1⟩
  choose out1 hout1B hout1Adj using hex1
  -- For each j < D - 2t, N[2t + j] has two distinct outside neighbours not in B1
  have hex2 : ∀ j : Fin (D - 2 * t),
      ∃ x y : V, x ≠ y ∧ x ∉ B1 ∧ y ∉ B1 ∧
        G.Adj (N[2 * t + j.1]'(by omega)) x ∧ G.Adj (N[2 * t + j.1]'(by omega)) y := by
    intro ⟨j, hj⟩
    have hiL : 2 * t + j < N.length := by omega
    have huN : N[2 * t + j] ∈ G.neighborFinset v := (hNmem _).mp (List.getElem_mem hiL)
    have hsub : G.neighborFinset N[2 * t + j] ∩ B1 ⊆ {v} := by
      intro z hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
      rw [Finset.mem_singleton]
      rcases Finset.mem_insert.mp hz.2 with rfl | hzN
      · rfl
      · exfalso
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hNmem z).mpr hzN)
        have hne : 2 * t + j ≠ k := fun h => hz.1.ne (by subst h; rfl)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨m, hm, h1, _⟩ := (hNadj (2 * t + j) k hiL hk hlt).mp hz.1; omega
        · obtain ⟨m, hm, _, h2⟩ := (hNadj k (2 * t + j) hk hiL hgt).mp hz.1.symm; omega
    have hle1 : #(G.neighborFinset N[2 * t + j] ∩ B1) ≤ 1 :=
      le_trans (Finset.card_le_card hsub) (by simp)
    have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset N[2 * t + j]) B1
    rw [G.card_neighborFinset_eq_degree, hN3 _ huN] at hsplit
    have hge2 : 1 < #(G.neighborFinset N[2 * t + j] \ B1) := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hge2
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx hy
    exact ⟨x, y, hxy, hx.2, hy.2, hx.1, hy.1⟩
  choose out2a out2b hout2ne hout2aB hout2bB hout2aAdj hout2bAdj using hex2
  -- Assemble the full prefix L of length 1 + 3D - 2t
  let L1 : List V := (List.finRange (2 * t)).map out1
  let L2 : List V := (List.finRange (D - 2 * t)).flatMap fun j => [out2a j, out2b j]
  let L : List V := [v] ++ N ++ L1 ++ L2
  have hL1_len : L1.length = 2 * t := by simp [L1]
  have hL2_len : L2.length = 2 * (D - 2 * t) := by
    dsimp only [L2]
    rw [List.length_flatMap]
    simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  have hL_len : L.length = 1 + 3 * D - 2 * t := by
    simp only [L, List.length_append, List.length_singleton, hNlen, hL1_len, hL2_len]
    omega
  -- Helper: two outside neighbours of distinct N[i₁], N[i₂] are distinct
  have hout_inj : ∀ {i₁ i₂ : ℕ} (h1 : i₁ < N.length) (h2 : i₂ < N.length) {z : V},
      z ∉ B1 → G.Adj N[i₁] z → G.Adj N[i₂] z → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 z hzB ha1 ha2
    have hv1 : G.Adj v N[i₁] := (G.mem_neighborFinset _ _).mp ((hNmem _).mp (List.getElem_mem h1))
    have hv2 : G.Adj v N[i₂] := (G.mem_neighborFinset _ _).mp ((hNmem _).mp (List.getElem_mem h2))
    have hzv : z ≠ v := fun h => hzB (h ▸ Finset.mem_insert_self _ _)
    have heq := common_outside_nbr_eq_of_no_c4 no4 hv1 hv2 hzv ha1 ha2
    exact (List.Nodup.getElem_inj_iff hNnd).mp heq
  -- Prove L.Nodup
  have hL1_nd : L1.Nodup := by
    refine List.Nodup.map (fun a b hab => ?_) (List.nodup_finRange _)
    exact Fin.ext (hout_inj (by omega) (by omega) (hout1B a) (hout1Adj a) (hab ▸ hout1Adj b))
  have hL2_nd : L2.Nodup := by
    dsimp only [L2]
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp [hout2ne j], ?_⟩
    refine (List.nodup_finRange (D - 2 * t)).pairwise_of_forall_ne fun a _ b _ hab => ?_
    intro z hza hzb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hza hzb
    have hEq : 2 * t + a.1 = 2 * t + b.1 := by
      rcases hza with rfl | rfl <;> rcases hzb with h | h
      · exact hout_inj (by omega) (by omega) (hout2aB a) (hout2aAdj a) (h ▸ hout2aAdj b)
      · exact hout_inj (by omega) (by omega) (hout2aB a) (hout2aAdj a) (h ▸ hout2bAdj b)
      · exact hout_inj (by omega) (by omega) (hout2bB a) (hout2bAdj a) (h ▸ hout2aAdj b)
      · exact hout_inj (by omega) (by omega) (hout2bB a) (hout2bAdj a) (h ▸ hout2bAdj b)
    exact hab (Fin.ext (by omega))
  have hL1L2_disj : ∀ z ∈ L1, z ∉ L2 := by
    intro z hz1 hz2
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hz1
    obtain ⟨b, -, hzb⟩ := List.mem_flatMap.mp hz2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzb
    have hEq : a.1 = 2 * t + b.1 := by
      rcases hzb with h | h
      · exact hout_inj (by omega) (by omega) (hout1B a) (hout1Adj a) (h ▸ hout2aAdj b)
      · exact hout_inj (by omega) (by omega) (hout1B a) (hout1Adj a) (h ▸ hout2bAdj b)
    omega
  have hvN_nd : ([v] ++ N).Nodup := by
    rw [List.singleton_append, List.nodup_cons]
    exact ⟨fun hv => G.irrefl ((G.mem_neighborFinset _ _).mp ((hNmem v).mp hv)), hNnd⟩
  have hL_nd : L.Nodup := by
    have h12_nd : (L1 ++ L2).Nodup := List.nodup_append.mpr
      ⟨hL1_nd, hL2_nd, fun x hx y hy hxy => hL1L2_disj x hx (hxy ▸ hy)⟩
    have hL_eq : L = ([v] ++ N) ++ (L1 ++ L2) := by simp [L, List.append_assoc]
    rw [hL_eq, List.nodup_append]
    refine ⟨hvN_nd, h12_nd, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hxB : x ∈ B1 := by
      simp only [List.singleton_append, List.mem_cons] at hx
      rcases hx with rfl | hxN
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((hNmem x).mp hxN)
    rcases List.mem_append.mp hy with hy1 | hy2
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy1
      exact hout1B a hxB
    · obtain ⟨b, -, hxb⟩ := List.mem_flatMap.mp hy2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
      rcases hxb with rfl | rfl
      · exact hout2aB b hxB
      · exact hout2bB b hxB
  -- Define e := equivOfNodupPrefix L hL_nd
  let e := equivOfNodupPrefix L hL_nd
  -- Index lookup lemmas for L
  have hL_0 : L[0]'(by omega) = v := rfl
  have hL_N : ∀ (i : ℕ) (hi : i < D), L[i + 1]'(by omega) = N[i]'(by omega) := by
    intro i hi
    have hL_eq : L = v :: (N ++ (L1 ++ L2)) := by simp [L, List.append_assoc]
    simp only [hL_eq, List.getElem_cons_succ]
    exact List.getElem_append_left (by omega)
  have hL_L1 : ∀ (i : ℕ) (hi : i < 2 * t),
      L[D + 1 + i]'(by omega) = out1 ⟨i, hi⟩ := by
    intro i hi
    have hL_eq : L = ([v] ++ N) ++ (L1 ++ L2) := by simp [L, List.append_assoc]
    have hpre : ([v] ++ N).length = D + 1 := by simp [hNlen]
    simp only [hL_eq]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp only [L1, List.getElem_map, List.getElem_finRange]
    congr 1; apply Fin.ext; simp [hNlen]
  have hL2_get : ∀ (j : ℕ) (hj : j < D - 2 * t),
      L2[2 * j]'(by omega) = out2a ⟨j, hj⟩ ∧ L2[2 * j + 1]'(by omega) = out2b ⟨j, hj⟩ := by
    intro j hj
    -- Prove by direct index calculation on flatMap of 2-element lists
    have hgen : ∀ (xs : List (Fin (D - 2 * t))) (k : ℕ) (hk : k < xs.length),
        (xs.flatMap fun a => [out2a a, out2b a])[2 * k]'(by
          rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, smul_eq_mul]; omega) =
          out2a xs[k] ∧
        (xs.flatMap fun a => [out2a a, out2b a])[2 * k + 1]'(by
          rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, smul_eq_mul]; omega) =
          out2b xs[k] := by
      intro xs
      induction xs with
      | nil => intro k hk; simp at hk
      | cons hd tl ih =>
        intro k hk
        cases k with
        | zero => simp
        | succ k' =>
          have hk' : k' < tl.length := by simpa using hk
          have hstep := ih k' hk'
          simpa [List.flatMap_cons, Nat.mul_succ, Nat.add_assoc] using hstep
    have hfin := hgen (List.finRange (D - 2 * t)) j (by simp [hj])
    simpa [L2] using hfin
  have hL_L2a : ∀ (j : ℕ) (hj : j < D - 2 * t),
      L[D + 1 + 2 * t + 2 * j]'(by omega) = out2a ⟨j, hj⟩ := by
    intro j hj
    have hpre : ([v] ++ N ++ L1).length = D + 1 + 2 * t := by
      simp [hNlen, hL1_len]; omega
    dsimp only [L]
    rw [List.getElem_append_right (by omega)]
    convert (hL2_get j hj).1 using 2; omega
  have hL_L2b : ∀ (j : ℕ) (hj : j < D - 2 * t),
      L[D + 1 + 2 * t + 2 * j + 1]'(by omega) = out2b ⟨j, hj⟩ := by
    intro j hj
    have hpre : ([v] ++ N ++ L1).length = D + 1 + 2 * t := by
      simp [hNlen, hL1_len]; omega
    dsimp only [L]
    rw [List.getElem_append_right (by omega)]
    convert (hL2_get j hj).2 using 2; omega
  -- Return witness (t, e)
  refine ⟨t, e, htD, hbound, ?_, ?_, ?_⟩
  · rw [equivOfNodupPrefix_lt L hL_nd (by omega)]; exact hL_0
  · intro p hp
    simp only [ddEdgesH1, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl | rfl⟩) <;>
      dsimp only <;> omega
  · intro p hp h1 h2
    simp only [ddEdgesH1, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl | rfl⟩)
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_0, hL_N i hi]
      exact (G.mem_neighborFinset _ _).mp ((hNmem _).mp (List.getElem_mem (by omega)))
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_N (2 * i) (by omega),
        hL_N (2 * i + 1) (by omega)]
      exact (hNadj (2 * i) (2 * i + 1) (by omega) (by omega) (by omega)).mpr ⟨i, hi, rfl, rfl⟩
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_N i (by omega), hL_L1 i hi]
      exact hout1Adj ⟨i, hi⟩
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2]
      dsimp only
      have hidx : L[2 * t + 1 + j]'(by omega) = N[2 * t + j]'(by omega) := by
        convert hL_N (2 * t + j) (by omega) using 2; omega
      rw [hidx, hL_L2a j hj]
      exact hout2aAdj ⟨j, hj⟩
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2]
      dsimp only
      have hidx : L[2 * t + 1 + j]'(by omega) = N[2 * t + j]'(by omega) := by
        convert hL_N (2 * t + j) (by omega) using 2; omega
      rw [hidx, hL_L2b j hj]
      exact hout2bAdj ⟨j, hj⟩

/-- Membership lemma for `orderedPairs`. -/
private theorem mem_orderedPairs {xs : List ℕ} {a b : ℕ} :
    (a, b) ∈ orderedPairs xs ↔
      ∃ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length), i < j ∧ xs[i] = a ∧ xs[j] = b := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons hd tl ih =>
    simp only [orderedPairs, List.mem_append, List.mem_map, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨y, hy, rfl, rfl⟩ | ⟨i, j, hi, hj, hij, rfl, rfl⟩)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        exact ⟨0, j + 1, by simp, by simp [hj], by omega, rfl, rfl⟩
      · exact ⟨i + 1, j + 1, by simp [hi], by simp [hj], by omega, rfl, rfl⟩
    · rintro ⟨i, j, hi, hj, hij, ha, hb⟩
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_zero] at ha
          simp only [List.getElem_cons_succ] at hb
          exact Or.inl ⟨tl[j']'(by simpa using hj), List.getElem_mem _, ha, hb⟩
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact Or.inr ⟨i', j', by simpa using hi, by simpa using hj, by omega,
            by simpa using ha, by simpa using hb⟩

/-- Pure membership-to-`contains` helper avoiding version-specific lemma names. -/
private theorem not_mem_of_not_contains {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {x : α}
    (h : (!l.contains x) = true) : x ∉ l := fun hx => by
  rw [List.contains_iff_mem.mpr hx] at h
  cases h

/-- Pure `getElem` congruence on equal indices without unfolding `l`. -/
private theorem list_getElem_eq {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

private theorem degOf_two_0 (D0 D1 : ℕ) : degOf [(0, D0), (1, D1)] 0 = D0 := rfl
private theorem degOf_two_1 (D0 D1 : ℕ) : degOf [(0, D0), (1, D1)] 1 = D1 := rfl
private theorem degOf_two_other (D0 D1 i : ℕ) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    degOf [(0, D0), (1, D1)] i = 3 := by
  cases i with
  | zero => exact (h0 rfl).elim
  | succ i' =>
    cases i' with
    | zero => exact (h1 rfl).elim
    | succ _ => rfl

private theorem degOf_three_0 (D0 D1 D2 : ℕ) : degOf [(0, D0), (1, D1), (2, D2)] 0 = D0 := rfl
private theorem degOf_three_1 (D0 D1 D2 : ℕ) : degOf [(0, D0), (1, D1), (2, D2)] 1 = D1 := rfl
private theorem degOf_three_2 (D0 D1 D2 : ℕ) : degOf [(0, D0), (1, D1), (2, D2)] 2 = D2 := rfl
private theorem degOf_three_other (D0 D1 D2 i : ℕ) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    degOf [(0, D0), (1, D1), (2, D2)] i = 3 := by
  cases i with
  | zero => exact (h0 rfl).elim
  | succ i' =>
    cases i' with
    | zero => exact (h1 rfl).elim
    | succ i'' =>
      cases i'' with
      | zero => exact (h2 rfl).elim
      | succ _ => rfl

/-- Pivot-ordered matching enumeration of `N(u) \ {w}` for `w ∈ N(u)` in a `C₄`-free graph.
Reused for both high vertices in the `h = 2, c = 1` case. -/
private theorem exists_nbr_enum_with_pivot {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (no4 : ¬HasCycleOfLength G 4)
    {u w : V} (hwN : w ∈ G.neighborFinset u) :
    let m : ℕ := if ∃ z ∈ G.neighborFinset u, G.Adj w z then 1 else 0
    ∃ (t : ℕ) (R : List V) (_hRlen : R.length = G.degree u - 1),
      2 * t ≤ G.degree u - 1 - m ∧ R.Nodup ∧
      (∀ v, v ∈ R ↔ v ∈ (G.neighborFinset u).erase w) ∧
      #(matchedNbrs G u) = 2 * (t + m) ∧
      (∀ (j : ℕ) (hj : j < R.length), G.Adj w R[j] ↔ m = 1 ∧ j = 0) ∧
      (∀ (i j : ℕ) (hi : i < R.length) (hj : j < R.length), i < j →
        (G.Adj R[i] R[j] ↔ ∃ k < t, i = m + 2 * k ∧ j = m + 2 * k + 1)) := by
  intro m
  have huw : G.Adj u w := (G.mem_neighborFinset _ _).mp hwN
  have hDpos : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, hwN⟩
  by_cases h0 : ∃ z ∈ G.neighborFinset u, G.Adj w z
  · have hm1 : m = 1 := by dsimp only [m]; simp only [h0, ↓reduceIte]
    obtain ⟨w', hw'N, hww'⟩ := h0
    have hw'_ne_w : w' ≠ w := hww'.ne.symm
    have hD2 : 2 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : ({w, w'} : Finset V) ⊆ G.neighborFinset u := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub; rwa [Finset.card_pair hw'_ne_w.symm] at this
    let S := ((G.neighborFinset u).erase w).erase w'
    have hScard : #S = G.degree u - 2 := by
      dsimp only [S]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw'_ne_w, hw'N⟩),
        Finset.card_erase_of_mem hwN, G.card_neighborFinset_eq_degree]
      omega
    have hsub : S ⊆ G.neighborFinset u := fun z hz =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    obtain ⟨t, R0, ht, hR0nd, hR0len, hR0mem, hR0adj⟩ :=
      exists_matching_enum S fun x hx a ha b hb =>
        neighbor_adj_unique_of_no_c4 no4 ((G.mem_neighborFinset _ _).mp (hsub hx))
          ((G.mem_neighborFinset _ _).mp (hsub ha)) ((G.mem_neighborFinset _ _).mp (hsub hb))
    rw [hScard] at ht hR0len
    let R : List V := w' :: R0
    have hRlen : R.length = G.degree u - 1 := by simp [R, hR0len]; omega
    have hRnd : R.Nodup := List.nodup_cons.mpr
      ⟨fun h => Finset.notMem_erase w' _ ((hR0mem w').mp h), hR0nd⟩
    have hRmem : ∀ v, v ∈ R ↔ v ∈ (G.neighborFinset u).erase w := by
      intro v; simp only [R, List.mem_cons, hR0mem]
      constructor
      · rintro (rfl | hv)
        · exact Finset.mem_erase.mpr ⟨hw'_ne_w, hw'N⟩
        · exact Finset.mem_of_mem_erase hv
      · intro hv
        by_cases h : v = w'
        · exact Or.inl h
        · exact Or.inr (Finset.mem_erase.mpr ⟨h, hv⟩)
    let Nfull : List V := w :: R
    have hNf_nd : Nfull.Nodup := List.nodup_cons.mpr
      ⟨fun h => Finset.notMem_erase w _ ((hRmem w).mp h), hRnd⟩
    have hNf_mem : ∀ v, v ∈ Nfull ↔ v ∈ G.neighborFinset u := by
      intro v; simp only [Nfull, List.mem_cons, hRmem]
      constructor
      · rintro (rfl | hv); exacts [hwN, Finset.mem_of_mem_erase hv]
      · intro hv; by_cases h : v = w
        · exact Or.inl h
        · exact Or.inr (Finset.mem_erase.mpr ⟨h, hv⟩)
    have hNf_adj : ∀ (i j : ℕ) (hi : i < Nfull.length) (hj : j < Nfull.length), i < j →
        (G.Adj Nfull[i] Nfull[j] ↔ ∃ k < t + 1, i = 2 * k ∧ j = 2 * k + 1) := by
      intro i j hi hj hij
      match i, j with
      | 0, 0 => omega
      | 0, 1 =>
        simp only [Nfull, R, List.getElem_cons_zero, List.getElem_cons_succ]
        exact ⟨fun _ => ⟨0, by omega, rfl, rfl⟩, fun _ => hww'⟩
      | 0, j' + 2 =>
        simp only [Nfull, R, List.getElem_cons_zero, List.getElem_cons_succ]
        have hj' : j' < R0.length := by simp [Nfull, R] at hj; omega
        have hmj := (hR0mem _).mp (List.getElem_mem hj')
        constructor
        · intro h
          exact (Finset.ne_of_mem_erase hmj (neighbor_adj_unique_of_no_c4 no4 huw
            ((G.mem_neighborFinset _ _).mp (hsub hmj))
            ((G.mem_neighborFinset _ _).mp hw'N) h hww')).elim
        · rintro ⟨k, -, h1, h2⟩; omega
      | 1, 0 => omega
      | 1, 1 => omega
      | 1, j' + 2 =>
        simp only [Nfull, R, List.getElem_cons_zero, List.getElem_cons_succ]
        have hj' : j' < R0.length := by simp [Nfull, R] at hj; omega
        have hmj := (hR0mem _).mp (List.getElem_mem hj')
        constructor
        · intro h
          exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmj)
            (neighbor_adj_unique_of_no_c4 no4 ((G.mem_neighborFinset _ _).mp hw'N)
              ((G.mem_neighborFinset _ _).mp (hsub hmj)) huw h hww'.symm)).elim
        · rintro ⟨k, -, h1, _⟩; omega
      | i' + 2, 0 => omega
      | i' + 2, 1 => omega
      | i' + 2, j' + 2 =>
        simp only [Nfull, R, List.getElem_cons_succ]
        have hi' : i' < R0.length := by simp [Nfull, R] at hi; omega
        have hj' : j' < R0.length := by simp [Nfull, R] at hj; omega
        rw [hR0adj i' j' hi' hj' (by omega)]
        constructor
        · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨k + 1, by omega, by omega, by omega⟩
        · rintro ⟨k, hk, h1, h2⟩; exact ⟨k - 1, by omega, by omega, by omega⟩
    have hm_card := card_matchedNbrs_eq_two_mul (by simp [Nfull, hRlen]; omega) hNf_nd hNf_mem hNf_adj
    refine ⟨t, R, hRlen, by omega, hRnd, hRmem, by omega, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp [R, hm1, hww']
      | succ j' =>
        simp only [R, List.getElem_cons_succ, hm1, true_and, Nat.succ_ne_zero, iff_false]
        have hj' : j' < R0.length := by simp [R] at hj; omega
        have hmj := (hR0mem _).mp (List.getElem_mem hj')
        intro h
        exact Finset.ne_of_mem_erase hmj (neighbor_adj_unique_of_no_c4 no4 huw
          ((G.mem_neighborFinset _ _).mp (hsub hmj))
          ((G.mem_neighborFinset _ _).mp hw'N) h hww')
    · intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [R, List.getElem_cons_zero, List.getElem_cons_succ, hm1]
          have hj' : j' < R0.length := by simp [R] at hj; omega
          have hmj := (hR0mem _).mp (List.getElem_mem hj')
          constructor
          · intro h
            exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmj)
              (neighbor_adj_unique_of_no_c4 no4 ((G.mem_neighborFinset _ _).mp hw'N)
                ((G.mem_neighborFinset _ _).mp (hsub hmj)) huw h hww'.symm)).elim
          · rintro ⟨k, -, h1, _⟩; omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [R, List.getElem_cons_succ, hm1]
          have hi' : i' < R0.length := by simp [R] at hi; omega
          have hj' : j' < R0.length := by simp [R] at hj; omega
          rw [hR0adj i' j' hi' hj' (by omega)]
          constructor
          · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨k, hk, by omega, by omega⟩
          · rintro ⟨k, hk, h1, h2⟩; exact ⟨k, hk, by omega, by omega⟩
  · have hm0 : m = 0 := by dsimp only [m]; simp only [h0, ↓reduceIte]
    push Not at h0
    let S := (G.neighborFinset u).erase w
    have hScard : #S = G.degree u - 1 := by
      dsimp only [S]; rw [Finset.card_erase_of_mem hwN, G.card_neighborFinset_eq_degree]
    have hsub : S ⊆ G.neighborFinset u := Finset.erase_subset _ _
    obtain ⟨t, R, ht, hRnd, hRlen, hRmem, hRadj⟩ :=
      exists_matching_enum S fun x hx a ha b hb =>
        neighbor_adj_unique_of_no_c4 no4 ((G.mem_neighborFinset _ _).mp (hsub hx))
          ((G.mem_neighborFinset _ _).mp (hsub ha)) ((G.mem_neighborFinset _ _).mp (hsub hb))
    rw [hScard] at ht hRlen
    have hm_card : #(matchedNbrs G u) = 2 * t := by
      have heq : matchedNbrs G u = (R.take (2 * t)).toFinset := by
        ext x
        simp only [matchedNbrs, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨hxN, z, hzN, hxz⟩
          have hxw : x ≠ w := fun h => h0 z hzN (h ▸ hxz)
          have hzw : z ≠ w := fun h => h0 x hxN (h ▸ hxz.symm)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hRmem x).mpr (Finset.mem_erase.mpr ⟨hxw, hxN⟩))
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hRmem z).mpr (Finset.mem_erase.mpr ⟨hzw, hzN⟩))
          have hij : i ≠ j := fun h => hxz.ne (by subst h; rfl)
          have hi2t : i < 2 * t := by
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · obtain ⟨k, hk, rfl, _⟩ := (hRadj i j hi hj hlt).mp hxz; omega
            · obtain ⟨k, hk, _, rfl⟩ := (hRadj j i hj hi hgt).mp hxz.symm; omega
          have hlen_t : (R.take (2 * t)).length = 2 * t := List.length_take_of_le (by omega)
          have hget : (R.take (2 * t))[i]'(by omega) = R[i] := List.getElem_take
          rw [← hget]; exact List.getElem_mem (by omega)
        · intro hxt
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxt
          have hlen_t : (R.take (2 * t)).length = 2 * t := List.length_take_of_le (by omega)
          have hi2t : i < 2 * t := by omega
          rw [List.getElem_take]
          refine ⟨hsub ((hRmem _).mp (List.getElem_mem (by omega))), ?_⟩
          by_cases hev : i % 2 = 0
          · refine ⟨R[i + 1]'(by omega), hsub ((hRmem _).mp (List.getElem_mem (by omega))), ?_⟩
            exact (hRadj i (i + 1) (by omega) (by omega) (by omega)).mpr
              ⟨i / 2, by omega, by omega, by omega⟩
          · refine ⟨R[i - 1]'(by omega), hsub ((hRmem _).mp (List.getElem_mem (by omega))), ?_⟩
            exact ((hRadj (i - 1) i (by omega) (by omega) (by omega)).mpr
              ⟨i / 2, by omega, by omega, by omega⟩).symm
      rw [heq, List.toFinset_card_of_nodup hRnd.take, List.length_take_of_le (by omega)]
    refine ⟨t, R, hRlen, by omega, hRnd, hRmem, by omega, ?_, ?_⟩
    · intro j hj
      rw [hm0]
      simp only [Nat.zero_ne_one, false_and, iff_false]
      exact h0 _ (hsub ((hRmem _).mp (List.getElem_mem hj)))
    · intro i j hi hj hij
      rw [hm0]
      simp only [Nat.zero_add]
      exact hRadj i j hi hj hij

/-- Fast kernel-decided membership check for `specsH1`. -/
private def okH1 (n D t : ℕ) : Bool :=
  decide (10 ≤ n ∧ n ≤ 15 ∧ 4 ≤ D ∧ 1 + 2 * D ≤ n ∧ (D % 2 = 1 → 2 + 2 * D ≤ n) ∧
    (3 * (n - 1) + D) % 2 = 0 ∧ 2 * t ≤ D ∧ 1 + 3 * D - 2 * t ≤ n)

private theorem mem_specsH1_of_ok :
    ∀ n ∈ [10, 11, 12, 13, 14, 15], ∀ D ∈ [4, 5, 6, 7], ∀ t ∈ [0, 1, 2, 3],
      okH1 n D t = true → (n, D, t) ∈ specsH1 := by decide +kernel

/-- Fast kernel-decided membership check for `specsH2`. -/
private def okH2 (n D0 D1 c m2 t0 m21 t1 : ℕ) : Bool :=
  let rem0 := D0 - (if c == 1 then (if m2 == 1 then 2 else 1) else 0)
  decide (10 ≤ n ∧ n ≤ 15 ∧ 4 ≤ D0 ∧ 4 ≤ D1 ∧ D1 ≤ D0 ∧
    1 + 2 * D0 ≤ n ∧ 1 + 2 * D1 ≤ n ∧
    (D0 % 2 = 1 → 2 + 2 * D0 ≤ n) ∧ (D1 % 2 = 1 → 2 + 2 * D1 ≤ n) ∧
    (3 * (n - 2) + D0 + D1) % 2 = 0 ∧ c ≤ 1 ∧ 2 + D0 + D1 - c ≤ n ∧
    m2 ≤ c ∧ 2 * t0 ≤ rem0 ∧ 1 + 3 * D0 - 2 * (t0 + m2) ≤ n ∧
    m21 ≤ (if c = 1 ∧ m2 = 0 then 1 else 0) ∧ 2 * t1 ≤ (D1 - c) - m21 ∧
    1 + 3 * D1 - 2 * (t1 + m21) ≤ n ∧
    (D0 = D1 → (c = 0 → t1 ≤ t0) ∧ (c = 1 → m21 = 0 ∧ (m2 = 0 → t1 ≤ t0))))

private theorem mem_specsH2_of_ok :
    ∀ n ∈ [10, 11, 12, 13, 14, 15], ∀ D0 ∈ [4, 5, 6, 7], ∀ D1 ∈ [4, 5, 6, 7],
      ∀ c ∈ [0, 1], ∀ m2 ∈ [0, 1], ∀ t0 ∈ [0, 1, 2, 3],
      ∀ m21 ∈ [0, 1], ∀ t1 ∈ [0, 1, 2, 3],
      okH2 n D0 D1 c m2 t0 m21 t1 = true →
        (n, D0, D1, c, m2, t0, m21, t1) ∈ specsH2 := by decide +kernel

/-- Fast kernel-decided membership check for `specsH3`. -/
private def okH3 (n eM D0 D1 D2 : ℕ) : Bool :=
  decide (10 ≤ n ∧ n ≤ 15 ∧ eM ≤ 3 ∧ 4 ≤ D0 ∧ 4 ≤ D1 ∧ 4 ≤ D2 ∧
    1 + 2 * D0 ≤ n ∧ 1 + 2 * D1 ≤ n ∧ 1 + 2 * D2 ≤ n ∧
    (D0 % 2 = 1 → 2 + 2 * D0 ≤ n) ∧ (D1 % 2 = 1 → 2 + 2 * D1 ≤ n) ∧ (D2 % 2 = 1 → 2 + 2 * D2 ≤ n) ∧
    D0 + D1 + D2 ≤ n - 3 + eM ∧ (3 * (n - 3) + D0 + D1 + D2) % 2 = 0 ∧
    (eM = 0 → D1 ≤ D0 ∧ D2 ≤ D1) ∧ (eM = 1 → D1 ≤ D0) ∧
    (eM = 2 → D2 ≤ D1) ∧ (eM = 3 → D1 ≤ D0 ∧ D2 ≤ D1))

private theorem mem_specsH3_of_ok :
    ∀ n ∈ [10, 11, 12, 13, 14, 15], ∀ eM ∈ [0, 1, 2, 3], ∀ D0 ∈ [4, 5, 6, 7],
      ∀ D1 ∈ [4, 5, 6, 7], ∀ D2 ∈ [4, 5, 6, 7],
      okH3 n eM D0 D1 D2 = true → (n, eM, D0, D1, D2) ∈ specsH3 := by decide +kernel

/-- Pure `ℕ` facts about `ddMEdgesH3` proved in empty context. -/
private theorem ddMEdgesH3_len : ∀ eM ∈ [0, 1, 2, 3], (ddMEdgesH3 eM).length = eM := by decide
private theorem ddMEdgesH3_nodup : ∀ eM ∈ [0, 1, 2, 3], (ddMEdgesH3 eM).Nodup := by decide
private theorem ddMEdgesH3_bounds : ∀ eM ∈ [0, 1, 2, 3], ∀ p ∈ ddMEdgesH3 eM,
    p.1 < 3 ∧ p.2 < 3 ∧ p.1 < p.2 := by decide
private theorem ddMEdgesH3_deg_count : ∀ eM ∈ [0, 1, 2, 3], ∀ i ∈ [0, 1, 2],
    ((ddMEdgesH3 eM).filter fun p => p.1 = i ∨ p.2 = i).length =
      match i with
      | 0 => (if 1 ≤ eM then 1 else 0) + (if 2 ≤ eM then 1 else 0)
      | 1 => (if 1 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0)
      | _ => (if 2 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0) := by decide
private theorem ddMEdgesH3_mem_iff : ∀ eM ∈ [0, 1, 2, 3], ∀ p ∈ ddMEdgesH3 eM,
    (1 ≤ eM ∧ p = (0, 1)) ∨ (2 ≤ eM ∧ p = (0, 2)) ∨ (3 ≤ eM ∧ p = (1, 2)) := by decide

private theorem mem_list_10_15 {n : ℕ} (h1 : 10 ≤ n) (h2 : n ≤ 15) :
    n ∈ [10, 11, 12, 13, 14, 15] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_list_4_7 {d : ℕ} (h1 : 4 ≤ d) (h2 : d ≤ 7) :
    d ∈ [4, 5, 6, 7] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_list_0_3 {k : ℕ} (h : k ≤ 3) :
    k ∈ [0, 1, 2, 3] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_list_0_1 {k : ℕ} (h : k ≤ 1) :
    k ∈ [0, 1] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
private theorem mem_list_0_2 {k : ℕ} (h : k < 3) :
    k ∈ [0, 1, 2] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

end Helpers

/-! ### Case `h = 0` (`n ∈ {10, 12, 14}`) -/

private theorem false_of_h0 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (hge10 : 10 ≤ Fintype.card V) (hle15 : Fintype.card V ≤ 15)
    (hh : #(highVerts G) = 0) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  have hcub : ∀ u : V, G.degree u = 3 := fun u => by
    have hge := hG.min_deg u
    by_contra hne
    have huH : u ∈ highVerts G := mem_highVerts.mpr (by omega)
    have := Finset.card_pos.mpr ⟨u, huH⟩
    omega
  have hev := handshaking_high_low hG.min_deg
  rw [hh, Nat.sub_zero, Finset.card_eq_zero.mp hh, Finset.sum_empty, zero_add] at hev
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨t, e, ht, _, _, hEr, hE⟩ :=
    exists_star_outside_equiv hG.min_deg no4 v₀ (fun u _ => hcub u)
  rw [hcub v₀] at ht hEr hE
  have ht1 : t = 0 ∨ t = 1 := by omega
  have hddEq : ddEdgesH0 t = ddEdgesH1 3 t := by rcases ht1 with rfl | rfl <;> decide
  have hspec : (Fintype.card V, t) ∈ specsH0 := by
    obtain ⟨m, hm⟩ := hev
    have hn : Fintype.card V = 10 ∨ Fintype.card V = 12 ∨ Fintype.card V = 14 := by omega
    rcases hn with h | h | h <;> rcases ht1 with rfl | rfl <;> rw [h] <;> decide
  refine false_of_ddInit e (fun i => by simp [degOf, hcub]) no4 no8
    (by rw [hddEq]; exact hEr) (fun _ h => by simp at h)
    (by rw [hddEq]; exact hE) (fun _ h => by simp at h)
    (refuted_h0 (Fintype.card V) t hspec)

/-! ### Case `h = 1` (`10 ≤ n ≤ 15`) -/

private theorem false_of_h1 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (hge10 : 10 ≤ Fintype.card V) (hle15 : Fintype.card V ≤ 15)
    (hh : #(highVerts G) = 1) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hh
  have hv₀H : v₀ ∈ highVerts G := by rw [hv₀_eq]; simp
  have hD4 : 4 ≤ G.degree v₀ := mem_highVerts.mp hv₀H
  have hD_le : 1 + 2 * G.degree v₀ ≤ Fintype.card V :=
    one_add_two_mul_degree_le hG.min_deg no4 v₀
  have hD_odd : Odd (G.degree v₀) → 2 + 2 * G.degree v₀ ≤ Fintype.card V :=
    two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hlow_other : ∀ u : V, u ≠ v₀ → G.degree u = 3 := fun u hne => by
    have hge := hG.min_deg u
    by_contra h3
    have huH : u ∈ highVerts G := mem_highVerts.mpr (by omega)
    rw [hv₀_eq, Finset.mem_singleton] at huH
    exact hne huH
  have hN3 : ∀ u ∈ G.neighborFinset v₀, G.degree u = 3 := fun u hu =>
    mem_lowVerts.mp (hG.adj_high_mem_low hv₀H ((G.mem_neighborFinset _ _).mp hu))
  obtain ⟨t, e, htD, hbound, he0, hEr, hE⟩ :=
    exists_star_outside_equiv hG.min_deg no4 v₀ hN3
  have hev := handshaking_high_low hG.min_deg
  rw [hh, hv₀_eq, Finset.sum_singleton] at hev
  have hspec : (Fintype.card V, G.degree v₀, t) ∈ specsH1 := by
    obtain ⟨m, hm⟩ := hev
    refine mem_specsH1_of_ok _ (mem_list_10_15 hge10 hle15)
      _ (mem_list_4_7 hD4 (by omega)) _ (mem_list_0_3 (by omega)) ?_
    simp only [okH1, decide_eq_true_eq]
    exact ⟨hge10, hle15, hD4, hD_le, fun h => hD_odd ⟨G.degree v₀ / 2, by omega⟩,
      by omega, htD, hbound⟩
  have hdeg : ∀ i : Fin (Fintype.card V), G.degree (e i) = degOf [(0, G.degree v₀)] i := by
    intro i
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, he0]; simp [degOf]
    · have hne : e i ≠ v₀ := by
        rw [← he0]; exact fun h => hi0 (congrArg Fin.val (e.injective h))
      simp [degOf, hi0, hlow_other _ hne]
  exact false_of_ddInit e hdeg no4 no8 hEr (fun _ h => by simp at h) hE (fun _ h => by simp at h)
    (refuted_h1 (Fintype.card V) (G.degree v₀) t hspec)

/-! ### Case `h = 2` (`10 ≤ n ≤ 15`) -/

private theorem ddEdgesH2_c1_eq (D0 D1 m2 t0 m21 t1 : ℕ) (hm2 : m2 ≤ 1) (hm21 : m21 ≤ 1) :
    ddEdgesH2 D0 D1 1 m2 t0 m21 t1 =
      (List.range D0).map (fun i => (0, 2 + i)) ++
      [(1, 2)] ++
      (List.range (D1 - 1)).map (fun i => (1, 2 + D0 + i)) ++
      ((if m2 = 1 then [(2, 3)] else []) ++
        (List.range t0).map (fun k => (3 + m2 + 2 * k, 3 + m2 + 2 * k + 1))) ++
      ((if m21 = 1 then [(2, 2 + D0)] else []) ++
        (List.range t1).map (fun k => (2 + D0 + m21 + 2 * k, 2 + D0 + m21 + 2 * k + 1))) := by
  rcases (show m2 = 0 ∨ m2 = 1 by omega) with rfl | rfl <;>
    rcases (show m21 = 0 ∨ m21 = 1 by omega) with rfl | rfl <;>
    simp [ddEdgesH2, ddMatch0H2, ddMatch1H2]

private theorem ddNonEdgesH2_c1_eq (D0 D1 m2 t0 m21 t1 : ℕ) (hm2 : m2 ≤ 1) (hm21 : m21 ≤ 1) :
    ddNonEdgesH2 D0 D1 1 m2 t0 m21 t1 =
      (orderedPairs ((List.range D0).map (fun i => 2 + i))).filter
        (fun p => !((if m2 = 1 then [(2, 3)] else []) ++
          (List.range t0).map (fun k => (3 + m2 + 2 * k, 3 + m2 + 2 * k + 1))).contains p) ++
      (orderedPairs (2 :: (List.range (D1 - 1)).map (fun i => 2 + D0 + i))).filter
        (fun p => !((if m21 = 1 then [(2, 2 + D0)] else []) ++
          (List.range t1).map (fun k => (2 + D0 + m21 + 2 * k, 2 + D0 + m21 + 2 * k + 1))).contains p) := by
  rcases (show m2 = 0 ∨ m2 = 1 by omega) with rfl | rfl <;>
    rcases (show m21 = 0 ∨ m21 = 1 by omega) with rfl | rfl <;>
    simp [ddNonEdgesH2, ddMatch0H2, ddMatch1H2]

/-- Subcase `h = 2, c = 1`: two high vertices sharing a unique common neighbour `w`. -/
private theorem false_of_h2_c1 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (hge10 : 10 ≤ Fintype.card V) (hle15 : Fintype.card V ≤ 15)
    {u₀ u₁ w : V} (hu01 : u₀ ≠ u₁) (hu₀H : u₀ ∈ highVerts G)
    (hlow_other : ∀ v : V, v ≠ u₀ → v ≠ u₁ → G.degree v = 3)
    (hdisj_H_N : Disjoint ({u₀, u₁} : Finset V) (G.neighborFinset u₀ ∪ G.neighborFinset u₁))
    (hinter_w : G.neighborFinset u₀ ∩ G.neighborFinset u₁ = {w})
    (hD0_ge : 4 ≤ G.degree u₀) (hD1_ge : 4 ≤ G.degree u₁) (hD1_le_D0 : G.degree u₁ ≤ G.degree u₀)
    (hcard_union : 2 + G.degree u₀ + G.degree u₁ - 1 ≤ Fintype.card V)
    (hev : Even (G.degree u₀ + G.degree u₁ + 3 * (Fintype.card V - 2)))
    (hsym_raw : G.degree u₀ = G.degree u₁ →
      let w0 := if ∃ z ∈ G.neighborFinset u₀, G.Adj w z then 1 else 0
      let w1 := if ∃ z ∈ G.neighborFinset u₁, G.Adj w z then 1 else 0
      w1 < w0 ∨ (w0 = w1 ∧ #(matchedNbrs G u₁) ≤ #(matchedNbrs G u₀))) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  set D0 := G.degree u₀ with hD0_def
  set D1 := G.degree u₁ with hD1_def
  have hD0_bd : 1 + 2 * D0 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₀
  have hD1_bd : 1 + 2 * D1 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₁
  have hD0_odd : Odd D0 → 2 + 2 * D0 ≤ Fintype.card V :=
    two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hD1_odd : Odd D1 → 2 + 2 * D1 ≤ Fintype.card V :=
    two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hw_inter : w ∈ G.neighborFinset u₀ ∩ G.neighborFinset u₁ := by rw [hinter_w]; simp
  have hwN0 : w ∈ G.neighborFinset u₀ := (Finset.mem_inter.mp hw_inter).1
  have hwN1 : w ∈ G.neighborFinset u₁ := (Finset.mem_inter.mp hw_inter).2
  have hu0w : G.Adj u₀ w := (G.mem_neighborFinset _ _).mp hwN0
  have hu1w : G.Adj u₁ w := (G.mem_neighborFinset _ _).mp hwN1
  have hw_deg : G.degree w = 3 := mem_lowVerts.mp (hG.adj_high_mem_low hu₀H hu0w)
  have hw_uniq_L : ∀ x y : V, x ∉ ({u₀, u₁} : Finset V) → y ∉ ({u₀, u₁} : Finset V) →
      G.Adj w x → G.Adj w y → x = y := by
    intro x y hx hy hwx hwy
    by_contra hxy
    have hsub : ({u₀, u₁, x, y} : Finset V) ⊆ G.neighborFinset w := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hu0w.symm
      · exact (G.mem_neighborFinset _ _).mpr hu1w.symm
      · exact (G.mem_neighborFinset _ _).mpr hwx
      · exact (G.mem_neighborFinset _ _).mpr hwy
    have hcard4 : #({u₀, u₁, x, y} : Finset V) = 4 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
      simp [hu01, Ne.symm hx.1, Ne.symm hx.2, Ne.symm hy.1, Ne.symm hy.2, hxy]
    have := Finset.card_le_card hsub
    rw [hcard4, G.card_neighborFinset_eq_degree, hw_deg] at this
    omega
  have hnot_both : ¬((∃ z ∈ G.neighborFinset u₀, G.Adj w z) ∧
      (∃ z ∈ G.neighborFinset u₁, G.Adj w z)) := by
    rintro ⟨⟨z0, hz0, hwz0⟩, ⟨z1, hz1, hwz1⟩⟩
    have hz0_ne : z0 ∉ ({u₀, u₁} : Finset V) := fun h =>
      Finset.disjoint_left.mp hdisj_H_N h (Finset.mem_union_left _ hz0)
    have hz1_ne : z1 ∉ ({u₀, u₁} : Finset V) := fun h =>
      Finset.disjoint_left.mp hdisj_H_N h (Finset.mem_union_right _ hz1)
    have heq := hw_uniq_L z0 z1 hz0_ne hz1_ne hwz0 hwz1
    subst heq
    have hzI : z0 ∈ ({w} : Finset V) := hinter_w ▸ Finset.mem_inter.mpr ⟨hz0, hz1⟩
    rw [Finset.mem_singleton] at hzI
    exact hwz0.ne hzI.symm
  obtain ⟨m2, hm2_def⟩ : ∃ x : ℕ, x = (if ∃ z ∈ G.neighborFinset u₀, G.Adj w z then 1 else 0) :=
    ⟨_, rfl⟩
  obtain ⟨m21, hm21_def⟩ : ∃ x : ℕ, x = (if ∃ z ∈ G.neighborFinset u₁, G.Adj w z then 1 else 0) :=
    ⟨_, rfl⟩
  have hm2_le : m2 ≤ 1 := by rw [hm2_def]; split_ifs <;> omega
  have hm21_le : m21 ≤ 1 := by rw [hm21_def]; split_ifs <;> omega
  have hm2_21 : m2 = 0 ∨ m21 = 0 := by
    rw [hm2_def, hm21_def]; split_ifs with h0 h1
    · exact (hnot_both ⟨h0, h1⟩).elim
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  obtain ⟨t0, R0, hR0len, ht0, hR0nd, hR0mem, hm0, hR0w, hR0adj⟩ :=
    exists_nbr_enum_with_pivot no4 hwN0
  obtain ⟨t1, R1, hR1len, ht1, hR1nd, hR1mem, hm1, hR1w, hR1adj⟩ :=
    exists_nbr_enum_with_pivot no4 hwN1
  rw [← hm2_def] at ht0 hm0 hR0w hR0adj
  rw [← hm21_def] at ht1 hm1 hR1w hR1adj
  rw [← hD0_def] at ht0 hR0len
  rw [← hD1_def] at ht1 hR1len
  have hbd0 : 1 + 3 * D0 - 2 * (t0 + m2) ≤ Fintype.card V := by
    have := one_add_three_mul_sub_matched_le hG.min_deg no4 u₀; rw [hm0] at this; exact this
  have hbd1 : 1 + 3 * D1 - 2 * (t1 + m21) ≤ Fintype.card V := by
    have := one_add_three_mul_sub_matched_le hG.min_deg no4 u₁; rw [hm1] at this; exact this
  have hsym1 : D0 = D1 → m21 = 0 ∧ (m2 = 0 → t1 ≤ t0) := fun heq => by
    have hr := hsym_raw heq
    dsimp only at hr
    rw [← hm2_def, ← hm21_def, hm0, hm1] at hr
    omega
  have hspec : (Fintype.card V, D0, D1, 1, m2, t0, m21, t1) ∈ specsH2 := by
    obtain ⟨m, hm⟩ := hev
    refine mem_specsH2_of_ok _ (mem_list_10_15 hge10 hle15)
      _ (mem_list_4_7 hD0_ge (by omega)) _ (mem_list_4_7 hD1_ge (by omega))
      1 (mem_list_0_1 (by omega)) _ (mem_list_0_1 hm2_le)
      _ (mem_list_0_3 (by omega)) _ (mem_list_0_1 hm21_le)
      _ (mem_list_0_3 (by omega)) ?_
    simp only [okH2, decide_eq_true_eq]
    exact ⟨hge10, hle15, hD0_ge, hD1_ge, hD1_le_D0, hD0_bd, hD1_bd,
      fun h => hD0_odd ⟨D0 / 2, by omega⟩, fun h => hD1_odd ⟨D1 / 2, by omega⟩,
      by omega, by omega, by omega, by omega,
      by rcases (show m2 = 0 ∨ m2 = 1 by omega) with hm | hm <;> simp only [hm] at ht0 ⊢ <;>
        (try change 2 * t0 ≤ D0 - 1) <;> (try change 2 * t0 ≤ D0 - 2) <;> omega,
      hbd0, by split_ifs with hcond <;> simp only [true_and] at hcond <;> omega, ht1, hbd1,
      fun heq => ⟨by omega, fun _ => hsym1 heq⟩⟩
  have href := refuted_h2 (Fintype.card V) D0 D1 1 m2 t0 m21 t1 hspec
  clear hspec hsym1 hsym_raw hbd0 hbd1 hD0_odd hD1_odd hD0_bd hD1_bd hev
    hw_uniq_L hnot_both hw_deg hu₀H hm2_def hm21_def hm2_21 hD1_le_D0
    hge10 hle15 hm0 hm1 hw_inter hwN0 hwN1
  let L : List V := [u₀, u₁, w] ++ R0 ++ R1
  have hL_len : L.length = 2 + D0 + (D1 - 1) := by simp [L, hR0len, hR1len]; omega
  have hL_le : L.length ≤ Fintype.card V := by omega
  have hR01_disj : ∀ x ∈ R0, x ∉ R1 := by
    intro x hx0 hx1
    have h0 := Finset.mem_erase.mp ((hR0mem x).mp hx0)
    have h1 := Finset.mem_erase.mp ((hR1mem x).mp hx1)
    have hxI : x ∈ ({w} : Finset V) := hinter_w ▸ Finset.mem_inter.mpr ⟨h0.2, h1.2⟩
    rw [Finset.mem_singleton] at hxI
    exact h0.1 hxI
  have hR01_nd : (R0 ++ R1).Nodup := List.nodup_append.mpr
    ⟨hR0nd, hR1nd, fun x hx y hy hxy => hR01_disj x hx (hxy ▸ hy)⟩
  have hw_ne_u0 : w ≠ u₀ := hu0w.ne.symm
  have hw_ne_u1 : w ≠ u₁ := hu1w.ne.symm
  have hL_nd : L.Nodup := by
    have hL_eq : L = [u₀, u₁, w] ++ (R0 ++ R1) := by simp [L, List.append_assoc]
    rw [hL_eq, List.nodup_append]
    refine ⟨by simp [hu01, hw_ne_u0.symm, hw_ne_u1.symm], hR01_nd, fun x hx y hy hxy => ?_⟩
    subst hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases List.mem_append.mp hy with h | h
    · have h0 := Finset.mem_erase.mp ((hR0mem x).mp h)
      rcases hx with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisj_H_N (by simp) (Finset.mem_union_left _ h0.2)
      · exact Finset.disjoint_left.mp hdisj_H_N (by simp) (Finset.mem_union_left _ h0.2)
      · exact h0.1 rfl
    · have h1 := Finset.mem_erase.mp ((hR1mem x).mp h)
      rcases hx with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisj_H_N (by simp) (Finset.mem_union_right _ h1.2)
      · exact Finset.disjoint_left.mp hdisj_H_N (by simp) (Finset.mem_union_right _ h1.2)
      · exact h1.1 rfl
  clear hR01_nd hR01_disj hdisj_H_N hinter_w hw_ne_u0 hw_ne_u1 hcard_union
  let e := equivOfNodupPrefix L hL_nd
  have hL_0 : L[0]'(by omega) = u₀ := rfl
  have hL_1 : L[1]'(by omega) = u₁ := rfl
  have hL_2 : L[2]'(by omega) = w := rfl
  have hL_R0 : ∀ (i : ℕ) (hi : i < D0 - 1), L[3 + i]'(by omega) = R0[i]'(by omega) := by
    intro i hi
    have hL_eq : L = u₀ :: u₁ :: w :: (R0 ++ R1) := by simp [L, List.append_assoc]
    have h3 : 3 + i = i + 3 := by omega
    simp only [hL_eq, h3, List.getElem_cons_succ]
    exact List.getElem_append_left (by omega)
  have hL_R1 : ∀ (i : ℕ) (hi : i < D1 - 1), L[2 + D0 + i]'(by omega) = R1[i]'(by omega) := by
    intro i hi
    have hpre : ([u₀, u₁, w] ++ R0).length = 2 + D0 := by simp [hR0len]; omega
    dsimp only [L]
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have he0 : e ⟨0, by omega⟩ = u₀ := (equivOfNodupPrefix_lt L hL_nd (by omega) (by omega)).trans hL_0
  have he1 : e ⟨1, by omega⟩ = u₁ := (equivOfNodupPrefix_lt L hL_nd (by omega) (by omega)).trans hL_1
  have hdeg : ∀ i : Fin (Fintype.card V), G.degree (e i) = degOf [(0, D0), (1, D1)] i := by
    intro i
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, he0]; exact hD0_def.symm.trans (degOf_two_0 D0 D1).symm
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, he1]; exact hD1_def.symm.trans (degOf_two_1 D0 D1).symm
      · have hne0 : e i ≠ u₀ := by rw [← he0]; exact fun h => hi0 (congrArg Fin.val (e.injective h))
        have hne1 : e i ≠ u₁ := by rw [← he1]; exact fun h => hi1 (congrArg Fin.val (e.injective h))
        exact (hlow_other _ hne0 hne1).trans (degOf_two_other D0 D1 i.1 hi0 hi1).symm
  clear he0 he1 hlow_other hD0_def hD1_def
  have hE1_eq := ddEdgesH2_c1_eq D0 D1 m2 t0 m21 t1 hm2_le hm21_le
  have hN1_eq := ddNonEdgesH2_c1_eq D0 D1 m2 t0 m21 t1 hm2_le hm21_le
  refine false_of_ddInit e hdeg no4 no8 ?_ ?_ ?_ ?_ href
  · intro p hp
    rw [hE1_eq] at hp
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
    rcases hp with ((((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩) | (hm2p | ⟨k, hk, rfl⟩)) |
      (hm21p | ⟨k, hk, rfl⟩))
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · split_ifs at hm2p with hm2e
      · simp only [List.mem_singleton] at hm2p; subst hm2p; exact ⟨by omega, by omega⟩
      · simp at hm2p
    · exact ⟨by omega, by omega⟩
    · split_ifs at hm21p with hm21e
      · simp only [List.mem_singleton] at hm21p; subst hm21p; exact ⟨by omega, by omega⟩
      · simp at hm21p
    · exact ⟨by omega, by omega⟩
  · intro p hp
    rw [hN1_eq] at hp
    rcases p with ⟨pa, pb⟩
    simp only [List.mem_append, List.mem_filter, mem_orderedPairs] at hp
    rcases hp with ⟨⟨i, j, hi, hj, _, hpa, hpb⟩, _⟩ | ⟨⟨i, j, hi, hj, _, hpa, hpb⟩, _⟩
    · simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi hj hpa hpb
      exact ⟨by omega, by omega⟩
    · have hmem : ∀ z ∈ (2 :: (List.range (D1 - 1)).map (fun i => 2 + D0 + i)), z < Fintype.card V := by
        intro z hz; simp only [List.mem_cons, List.mem_map, List.mem_range] at hz
        rcases hz with rfl | ⟨k, hk, rfl⟩ <;> omega
      exact ⟨hpa ▸ hmem _ (List.getElem_mem hi), hpb ▸ hmem _ (List.getElem_mem hj)⟩
  · intro p hp h1 h2
    rw [hE1_eq] at hp
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
    rcases hp with ((((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩) | (hm2p | ⟨k, hk, rfl⟩)) |
      (hm21p | ⟨k, hk, rfl⟩))
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_0]
      cases i with
      | zero => exact hu0w
      | succ i' =>
        have hidx : L[2 + (i' + 1)]'(by omega) = R0[i']'(by omega) :=
          (list_getElem_eq L (by omega) (by omega) (by omega)).trans (hL_R0 i' (by omega))
        rw [hidx]
        exact (G.mem_neighborFinset _ _).mp
          (Finset.mem_of_mem_erase ((hR0mem _).mp (List.getElem_mem (by omega))))
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_1, hL_2]
      exact hu1w
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_1, hL_R1 i hi]
      exact (G.mem_neighborFinset _ _).mp
        (Finset.mem_of_mem_erase ((hR1mem _).mp (List.getElem_mem (by omega))))
    · split_ifs at hm2p with hm2e
      · simp only [List.mem_singleton] at hm2p; subst hm2p
        rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
          equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_2]
        have h3 : L[3]'(by omega) = R0[0]'(by omega) := hL_R0 0 (by omega)
        rw [h3]
        exact (hR0w 0 (by omega)).mpr ⟨hm2e, rfl⟩
      · simp at hm2p
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2]
      have ha1 : L[3 + m2 + 2 * k]'(by omega) = R0[m2 + 2 * k]'(by omega) :=
        (list_getElem_eq L (by omega) (by omega) (by omega)).trans
          (hL_R0 (m2 + 2 * k) (by omega))
      have ha2 : L[3 + m2 + 2 * k + 1]'(by omega) = R0[m2 + 2 * k + 1]'(by omega) :=
        (list_getElem_eq L (by omega) (by omega) (by omega)).trans
          (hL_R0 (m2 + 2 * k + 1) (by omega))
      rw [ha1, ha2]
      exact (hR0adj (m2 + 2 * k) (m2 + 2 * k + 1) (by omega) (by omega) (by omega)).mpr
        ⟨k, hk, rfl, rfl⟩
    · split_ifs at hm21p with hm21e
      · simp only [List.mem_singleton] at hm21p; subst hm21p
        rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
          equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_2]
        have h0 : L[2 + D0]'(by omega) = R1[0]'(by omega) := hL_R1 0 (by omega)
        rw [h0]
        exact (hR1w 0 (by omega)).mpr ⟨hm21e, rfl⟩
      · simp at hm21p
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2]
      have ha1 : L[2 + D0 + m21 + 2 * k]'(by omega) = R1[m21 + 2 * k]'(by omega) :=
        (list_getElem_eq L (by omega) (by omega) (by omega)).trans
          (hL_R1 (m21 + 2 * k) (by omega))
      have ha2 : L[2 + D0 + m21 + 2 * k + 1]'(by omega) = R1[m21 + 2 * k + 1]'(by omega) :=
        (list_getElem_eq L (by omega) (by omega) (by omega)).trans
          (hL_R1 (m21 + 2 * k + 1) (by omega))
      rw [ha1, ha2]
      exact (hR1adj (m21 + 2 * k) (m21 + 2 * k + 1) (by omega) (by omega) (by omega)).mpr
        ⟨k, hk, rfl, rfl⟩
  · intro p hp h1 h2
    rw [hN1_eq] at hp
    rcases p with ⟨pa, pb⟩
    simp only [List.mem_append, List.mem_filter, mem_orderedPairs] at hp
    rcases hp with ⟨⟨i, j, hi, hj, hij, hpa, hpb⟩, hnotc⟩ | ⟨⟨i, j, hi, hj, hij, hpa, hpb⟩, hnotc⟩
    · have hnotm := not_mem_of_not_contains hnotc
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi hj hpa hpb
      subst hpa hpb
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
            equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_2]
          have hb : L[2 + (j' + 1)]'(by omega) = R0[j']'(by omega) :=
            (list_getElem_eq L (by omega) (by omega) (by omega)).trans (hL_R0 j' (by omega))
          rw [hb]
          intro hadj
          obtain ⟨hm2e, rfl⟩ := (hR0w j' (by omega)).mp hadj
          exact hnotm (List.mem_append_left _ (by simp [hm2e]))
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
            equivOfNodupPrefix_lt L hL_nd (by omega) h2]
          have ha : L[2 + (i' + 1)]'(by omega) = R0[i']'(by omega) :=
            (list_getElem_eq L (by omega) (by omega) (by omega)).trans (hL_R0 i' (by omega))
          have hb : L[2 + (j' + 1)]'(by omega) = R0[j']'(by omega) :=
            (list_getElem_eq L (by omega) (by omega) (by omega)).trans (hL_R0 j' (by omega))
          rw [ha, hb]
          intro hadj
          obtain ⟨k, hk, rfl, rfl⟩ := (hR0adj i' j' (by omega) (by omega) (by omega)).mp hadj
          exact hnotm (List.mem_append_right _ (List.mem_map.mpr
            ⟨k, List.mem_range.mpr hk, Prod.ext (by omega) (by omega)⟩))
    · have hnotm := not_mem_of_not_contains hnotc
      simp only [List.length_cons, List.length_map, List.length_range] at hi hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_zero] at hpa
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range] at hpb
          subst hpa hpb
          rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
            equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_2, hL_R1 j' (by omega)]
          intro hadj
          obtain ⟨hm21e, rfl⟩ := (hR1w j' (by omega)).mp hadj
          exact hnotm (List.mem_append_left _ (by simp [hm21e]))
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range] at hpa hpb
          subst hpa hpb
          rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
            equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_R1 i' (by omega), hL_R1 j' (by omega)]
          intro hadj
          obtain ⟨k, hk, rfl, rfl⟩ := (hR1adj i' j' (by omega) (by omega) (by omega)).mp hadj
          exact hnotm (List.mem_append_right _ (List.mem_map.mpr
            ⟨k, List.mem_range.mpr hk, Prod.ext (by omega) (by omega)⟩))

private theorem false_of_h2 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (hge10 : 10 ≤ Fintype.card V) (hle15 : Fintype.card V ≤ 15)
    (hh : #(highVerts G) = 2) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  obtain ⟨a, b, hab, hHeq⟩ := Finset.card_eq_two.mp hh
  let inter : Finset V := G.neighborFinset a ∩ G.neighborFinset b
  have hinter_le : #inter ≤ 1 := by
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #inter)
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hx hy
    exact hxy (hG.lowVertsOf_two_unique hab hx.1.symm hx.2.symm hy.1.symm hy.2.symm)
  let wIn (u : V) : ℕ :=
    if ∃ w ∈ inter, ∃ z ∈ G.neighborFinset u, G.Adj w z then 1 else 0
  let better (x y : V) : Prop :=
    G.degree y < G.degree x ∨
    (G.degree x = G.degree y ∧
      (wIn y < wIn x ∨ (wIn x = wIn y ∧ #(matchedNbrs G y) ≤ #(matchedNbrs G x))))
  have hord : ∃ u₀ u₁ : V, u₀ ≠ u₁ ∧ highVerts G = {u₀, u₁} ∧ better u₀ u₁ := by
    by_cases h : better a b
    · exact ⟨a, b, hab, hHeq, h⟩
    · refine ⟨b, a, hab.symm, by rw [hHeq, Finset.pair_comm], ?_⟩
      dsimp only [better] at h ⊢; omega
  obtain ⟨u₀, u₁, hu01, hH01, hbet⟩ := hord
  have hu₀H : u₀ ∈ highVerts G := by rw [hH01]; simp
  have hu₁H : u₁ ∈ highVerts G := by rw [hH01]; simp
  have hno_u01 : ¬G.Adj u₀ u₁ := hG.no_high_high_adj hu₀H hu₁H
  have hlow_other : ∀ v : V, v ≠ u₀ → v ≠ u₁ → G.degree v = 3 := fun v h0 h1 => by
    have hge := hG.min_deg v
    by_contra h3
    have hvH : v ∈ highVerts G := mem_highVerts.mpr (by omega)
    rw [hH01, Finset.mem_insert, Finset.mem_singleton] at hvH
    rcases hvH with rfl | rfl <;> contradiction
  have hinter_eq : inter = G.neighborFinset u₀ ∩ G.neighborFinset u₁ := by
    have hEqSet : ({a, b} : Finset V) = {u₀, u₁} := hHeq.symm.trans hH01
    have hu₀m : u₀ ∈ ({a, b} : Finset V) := by rw [hEqSet]; simp
    have hu₁m : u₁ ∈ ({a, b} : Finset V) := by rw [hEqSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀m hu₁m
    rcases hu₀m with rfl | rfl <;> rcases hu₁m with rfl | rfl
    · exact (hu01 rfl).elim
    · rfl
    · exact Finset.inter_comm _ _
    · exact (hu01 rfl).elim
  set D0 := G.degree u₀ with hD0_def
  set D1 := G.degree u₁ with hD1_def
  have hD0_ge : 4 ≤ D0 := mem_highVerts.mp hu₀H
  have hD1_ge : 4 ≤ D1 := mem_highVerts.mp hu₁H
  have hD1_le_D0 : D1 ≤ D0 := by dsimp only [better] at hbet; omega
  have hD0_bd : 1 + 2 * D0 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₀
  have hD1_bd : 1 + 2 * D1 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₁
  have hD0_odd : Odd D0 → 2 + 2 * D0 ≤ Fintype.card V :=
    two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hD1_odd : Odd D1 → 2 + 2 * D1 ≤ Fintype.card V :=
    two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hev := handshaking_high_low hG.min_deg
  rw [hh, hH01, Finset.sum_pair hu01] at hev
  have hdisj_H_N : Disjoint ({u₀, u₁} : Finset V) (G.neighborFinset u₀ ∪ G.neighborFinset u₁) := by
    rw [Finset.disjoint_left]
    intro x hx hxN
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hxN
    rcases hx with rfl | rfl <;> rcases hxN with h | h
    · exact G.irrefl h
    · exact hno_u01 h.symm
    · exact hno_u01 h
    · exact G.irrefl h
  have hcard_union : 2 + D0 + D1 - #inter ≤ Fintype.card V := by
    have hle := Finset.card_le_univ ({u₀, u₁} ∪ (G.neighborFinset u₀ ∪ G.neighborFinset u₁))
    rw [Finset.card_union_of_disjoint hdisj_H_N, Finset.card_pair hu01] at hle
    have hinc := Finset.card_union_add_card_inter (G.neighborFinset u₀) (G.neighborFinset u₁)
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, ← hinter_eq] at hinc
    omega
  have hc01 : #inter = 0 ∨ #inter = 1 := by omega
  rcases hc01 with hc0 | hc1
  · -- Subcase c = 0: N(u₀) and N(u₁) are disjoint
    have hdisjN : Disjoint (G.neighborFinset u₀) (G.neighborFinset u₁) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← hinter_eq, Finset.card_eq_zero.mp hc0]
    obtain ⟨t0, N0, ht0, hN0nd, hN0len, hN0mem, hN0adj⟩ :=
      exists_matching_enum (G.neighborFinset u₀) fun u hu x hx y hy =>
        neighbor_adj_unique_of_no_c4 no4 ((G.mem_neighborFinset _ _).mp hu)
          ((G.mem_neighborFinset _ _).mp hx) ((G.mem_neighborFinset _ _).mp hy)
    obtain ⟨t1, N1, ht1, hN1nd, hN1len, hN1mem, hN1adj⟩ :=
      exists_matching_enum (G.neighborFinset u₁) fun u hu x hx y hy =>
        neighbor_adj_unique_of_no_c4 no4 ((G.mem_neighborFinset _ _).mp hu)
          ((G.mem_neighborFinset _ _).mp hx) ((G.mem_neighborFinset _ _).mp hy)
    rw [G.card_neighborFinset_eq_degree] at ht0 hN0len ht1 hN1len
    have hm0 := card_matchedNbrs_eq_two_mul (by omega) hN0nd hN0mem hN0adj
    have hm1 := card_matchedNbrs_eq_two_mul (by omega) hN1nd hN1mem hN1adj
    have hbd0 : 1 + 3 * D0 - 2 * t0 ≤ Fintype.card V := by
      have := one_add_three_mul_sub_matched_le hG.min_deg no4 u₀; rw [hm0] at this; exact this
    have hbd1 : 1 + 3 * D1 - 2 * t1 ≤ Fintype.card V := by
      have := one_add_three_mul_sub_matched_le hG.min_deg no4 u₁; rw [hm1] at this; exact this
    have hsym0 : D0 = D1 → t1 ≤ t0 := fun heq => by
      have hw0 : wIn u₀ = 0 := by simp [wIn, Finset.card_eq_zero.mp hc0]
      have hw1 : wIn u₁ = 0 := by simp [wIn, Finset.card_eq_zero.mp hc0]
      dsimp only [better] at hbet
      rw [← hD0_def, ← hD1_def, heq, hw0, hw1, hm0, hm1] at hbet
      omega
    let L : List V := [u₀, u₁] ++ N0 ++ N1
    have hL_len : L.length = 2 + D0 + D1 := by simp [L, hN0len, hN1len]; omega
    have hN01_nd : (N0 ++ N1).Nodup := List.nodup_append.mpr
      ⟨hN0nd, hN1nd, fun x hx y hy hxy => Finset.disjoint_left.mp hdisjN
        ((hN0mem x).mp hx) ((hN1mem x).mp (hxy ▸ hy))⟩
    have hL_nd : L.Nodup := by
      have hL_eq : L = [u₀, u₁] ++ (N0 ++ N1) := by simp [L, List.append_assoc]
      rw [hL_eq, List.nodup_append]
      refine ⟨by simp [hu01], hN01_nd, fun x hx y hy hxy => ?_⟩
      subst hxy
      refine Finset.disjoint_left.mp hdisj_H_N (by simpa using hx) ?_
      rcases List.mem_append.mp hy with h | h
      · exact Finset.mem_union_left _ ((hN0mem x).mp h)
      · exact Finset.mem_union_right _ ((hN1mem x).mp h)
    let e := equivOfNodupPrefix L hL_nd
    have hL_0 : L[0]'(by omega) = u₀ := rfl
    have hL_1 : L[1]'(by omega) = u₁ := rfl
    have hL_N0 : ∀ (i : ℕ) (hi : i < D0), L[2 + i]'(by omega) = N0[i]'(by omega) := by
      intro i hi
      have hL_eq : L = u₀ :: u₁ :: (N0 ++ N1) := by simp [L, List.append_assoc]
      have h2 : 2 + i = i + 2 := by omega
      simp only [hL_eq, h2, List.getElem_cons_succ]
      exact List.getElem_append_left (by omega)
    have hL_N1 : ∀ (i : ℕ) (hi : i < D1), L[2 + D0 + i]'(by omega) = N1[i]'(by omega) := by
      intro i hi
      have hpre : ([u₀, u₁] ++ N0).length = 2 + D0 := by simp [hN0len]; omega
      dsimp only [L]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    have hspec : (Fintype.card V, D0, D1, 0, 0, t0, 0, t1) ∈ specsH2 := by
      obtain ⟨m, hm⟩ := hev
      refine mem_specsH2_of_ok _ (mem_list_10_15 hge10 hle15)
        _ (mem_list_4_7 hD0_ge (by omega)) _ (mem_list_4_7 hD1_ge (by omega))
        0 (mem_list_0_1 (by omega)) 0 (mem_list_0_1 (by omega))
        _ (mem_list_0_3 (by omega)) 0 (mem_list_0_1 (by omega))
        _ (mem_list_0_3 (by omega)) ?_
      simp only [okH2, decide_eq_true_eq]
      exact ⟨hge10, hle15, hD0_ge, hD1_ge, hD1_le_D0, hD0_bd, hD1_bd,
        fun h => hD0_odd ⟨D0 / 2, by omega⟩, fun h => hD1_odd ⟨D1 / 2, by omega⟩,
        by omega, by omega, by omega, by omega, by simpa using ht0, by omega, by simp,
        by omega, by omega, fun heq => ⟨fun _ => hsym0 heq, by omega⟩⟩
    have hdeg : ∀ i : Fin (Fintype.card V), G.degree (e i) = degOf [(0, D0), (1, D1)] i := by
      intro i
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, equivOfNodupPrefix_lt L hL_nd (by omega), hL_0]
        simp [degOf, hD0_def]
      · by_cases hi1 : i.1 = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, equivOfNodupPrefix_lt L hL_nd (by omega), hL_1]
          simp [degOf, hD1_def]
        · have hne0 : e i ≠ u₀ := by
            rw [← hL_0, ← equivOfNodupPrefix_lt L hL_nd (by omega) (by omega)]
            exact fun h => hi0 (congrArg Fin.val (e.injective h))
          have hne1 : e i ≠ u₁ := by
            rw [← hL_1, ← equivOfNodupPrefix_lt L hL_nd (by omega) (by omega)]
            exact fun h => hi1 (congrArg Fin.val (e.injective h))
          simp [degOf, hi0, hi1, hlow_other _ hne0 hne1]
    have hE0_eq : ddEdgesH2 D0 D1 0 0 t0 0 t1 =
        (List.range D0).map (fun i => (0, 2 + i)) ++
        (List.range D1).map (fun i => (1, 2 + D0 + i)) ++
        (List.range t0).map (fun k => (2 + 2 * k, 2 + 2 * k + 1)) ++
        (List.range t1).map (fun k => (2 + D0 + 2 * k, 2 + D0 + 2 * k + 1)) := by
      simp [ddEdgesH2, ddMatch0H2, ddMatch1H2]
    have hN0_eq : ddNonEdgesH2 D0 D1 0 0 t0 0 t1 =
        (orderedPairs ((List.range D0).map (fun i => 2 + i))).filter
          (fun p => !((List.range t0).map (fun k => (2 + 2 * k, 2 + 2 * k + 1))).contains p) ++
        (orderedPairs ((List.range D1).map (fun i => 2 + D0 + i))).filter
          (fun p => !((List.range t1).map (fun k => (2 + D0 + 2 * k, 2 + D0 + 2 * k + 1))).contains p) := by
      simp [ddNonEdgesH2, ddMatch0H2, ddMatch1H2]
    refine false_of_ddInit e hdeg no4 no8 ?_ ?_ ?_ ?_
      (refuted_h2 (Fintype.card V) D0 D1 0 0 t0 0 t1 hspec)
    · intro p hp
      rw [hE0_eq] at hp
      simp only [List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;>
        exact ⟨by omega, by omega⟩
    · intro p hp
      rw [hN0_eq] at hp
      rcases p with ⟨pa, pb⟩
      simp only [List.mem_append, List.mem_filter, mem_orderedPairs, List.length_map,
        List.length_range, List.getElem_map, List.getElem_range] at hp
      rcases hp with ⟨⟨i, j, hi, hj, _, rfl, rfl⟩, _⟩ | ⟨⟨i, j, hi, hj, _, rfl, rfl⟩, _⟩ <;>
        exact ⟨by omega, by omega⟩
    · intro p hp h1 h2
      rw [hE0_eq] at hp
      simp only [List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
      · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
          equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_0, hL_N0 i hi]
        exact (G.mem_neighborFinset _ _).mp ((hN0mem _).mp (List.getElem_mem (by omega)))
      · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
          equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_1, hL_N1 i hi]
        exact (G.mem_neighborFinset _ _).mp ((hN1mem _).mp (List.getElem_mem (by omega)))
      · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
          equivOfNodupPrefix_lt L hL_nd (by omega) h2]
        have ha1 : L[2 + 2 * k]'(by omega) = N0[2 * k]'(by omega) := hL_N0 (2 * k) (by omega)
        have ha2 : L[2 + 2 * k + 1]'(by omega) = N0[2 * k + 1]'(by omega) := by
          convert hL_N0 (2 * k + 1) (by omega) using 2
        rw [ha1, ha2]
        exact (hN0adj (2 * k) (2 * k + 1) (by omega) (by omega) (by omega)).mpr ⟨k, hk, rfl, rfl⟩
      · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
          equivOfNodupPrefix_lt L hL_nd (by omega) h2]
        have ha1 : L[2 + D0 + 2 * k]'(by omega) = N1[2 * k]'(by omega) := hL_N1 (2 * k) (by omega)
        have ha2 : L[2 + D0 + 2 * k + 1]'(by omega) = N1[2 * k + 1]'(by omega) := by
          convert hL_N1 (2 * k + 1) (by omega) using 2
        rw [ha1, ha2]
        exact (hN1adj (2 * k) (2 * k + 1) (by omega) (by omega) (by omega)).mpr ⟨k, hk, rfl, rfl⟩
    · intro p hp h1 h2
      rw [hN0_eq] at hp
      rcases p with ⟨pa, pb⟩
      simp only [List.mem_append, List.mem_filter, mem_orderedPairs, List.length_map,
        List.length_range, List.getElem_map, List.getElem_range] at hp
      rcases hp with ⟨⟨i, j, hi, hj, hij, rfl, rfl⟩, hnotc⟩ | ⟨⟨i, j, hi, hj, hij, rfl, rfl⟩, hnotc⟩
      · have hnotm := not_mem_of_not_contains hnotc
        rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
          equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_N0 i hi, hL_N0 j hj]
        intro hadj
        obtain ⟨k, hk, rfl, rfl⟩ := (hN0adj i j (by omega) (by omega) hij).mp hadj
        exact hnotm (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, Prod.ext (by omega) (by omega)⟩)
      · have hnotm := not_mem_of_not_contains hnotc
        rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
          equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_N1 i hi, hL_N1 j hj]
        intro hadj
        obtain ⟨k, hk, rfl, rfl⟩ := (hN1adj i j (by omega) (by omega) hij).mp hadj
        exact hnotm (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, Prod.ext (by omega) (by omega)⟩)
  · -- Subcase c = 1: unique common neighbour w ∈ N(u₀) ∩ N(u₁)
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc1
    have hinter_w : G.neighborFinset u₀ ∩ G.neighborFinset u₁ = {w} := hinter_eq.symm.trans hw_eq
    have hcard1 : 2 + G.degree u₀ + G.degree u₁ - 1 ≤ Fintype.card V := by
      rw [hc1] at hcard_union; exact hcard_union
    exact false_of_h2_c1 hG hge10 hle15 hu01 hu₀H hlow_other hdisj_H_N hinter_w
      hD0_ge hD1_ge hD1_le_D0 hcard1 hev fun heq => by
        dsimp only [better, wIn] at hbet
        rw [hw_eq] at hbet
        simp only [Finset.mem_singleton, exists_eq_left] at hbet
        omega

/-! ### Case `h = 3` (`10 ≤ n ≤ 15`) -/

/-- Canonical ordering of the three high vertices by the doubling graph `doublingGraph G`. -/
private theorem exists_h3_canon {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G) (hh : #(highVerts G) = 3) :
    ∃ (eM : ℕ) (u₀ u₁ u₂ : V),
      eM ≤ 3 ∧ u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧ highVerts G = {u₀, u₁, u₂} ∧
      #(lowVertsOf G 2) = eM ∧
      (eM = 0 → G.degree u₁ ≤ G.degree u₀ ∧ G.degree u₂ ≤ G.degree u₁) ∧
      (eM = 1 → G.degree u₁ ≤ G.degree u₀) ∧
      (eM = 2 → G.degree u₂ ≤ G.degree u₁) ∧
      (eM = 3 → G.degree u₁ ≤ G.degree u₀ ∧ G.degree u₂ ≤ G.degree u₁) ∧
      (∀ (hu₀ : u₀ ∈ highVerts G) (hu₁ : u₁ ∈ highVerts G) (hu₂ : u₂ ∈ highVerts G),
        ((doublingGraph G).Adj ⟨u₀, hu₀⟩ ⟨u₁, hu₁⟩ ↔ 1 ≤ eM) ∧
        ((doublingGraph G).Adj ⟨u₀, hu₀⟩ ⟨u₂, hu₂⟩ ↔ 2 ≤ eM) ∧
        ((doublingGraph G).Adj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↔ 3 ≤ eM)) := by
  obtain ⟨a, b, c, hab, hac, hbc, hH_abc⟩ := Finset.card_eq_three.mp hh
  set M := doublingGraph G
  have sort3 : ∀ (x y z : V), x ≠ y → x ≠ z → y ≠ z →
      ∃ p q r : V, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
        ({p, q, r} : Finset V) = {x, y, z} ∧ G.degree q ≤ G.degree p ∧ G.degree r ≤ G.degree q := by
    intro x y z hxy hxz hyz
    by_cases h1 : G.degree y ≤ G.degree x
    · by_cases h2 : G.degree z ≤ G.degree y
      · exact ⟨x, y, z, hxy, hxz, hyz, rfl, h1, h2⟩
      · by_cases h3 : G.degree z ≤ G.degree x
        · exact ⟨x, z, y, hxz, hxy, hyz.symm, by ext w; simp; tauto, h3, by omega⟩
        · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, by ext w; simp; tauto, by omega, h1⟩
    · by_cases h2 : G.degree z ≤ G.degree x
      · exact ⟨y, x, z, hxy.symm, hyz, hxz, by ext w; simp; tauto, by omega, h2⟩
      · by_cases h3 : G.degree z ≤ G.degree y
        · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, by ext w; simp; tauto, h3, by omega⟩
        · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, by ext w; simp; tauto, by omega, by omega⟩
  have haH : a ∈ highVerts G := by rw [hH_abc]; simp
  have hbH : b ∈ highVerts G := by rw [hH_abc]; simp
  have hcH : c ∈ highVerts G := by rw [hH_abc]; simp
  have hcardM : ∀ (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hH : highVerts G = {x, y, z})
      (hx : x ∈ highVerts G) (hy : y ∈ highVerts G) (hz : z ∈ highVerts G),
      #(lowVertsOf G 2) =
        (if M.Adj ⟨x, hx⟩ ⟨y, hy⟩ then 1 else 0) +
        (if M.Adj ⟨x, hx⟩ ⟨z, hz⟩ then 1 else 0) +
        (if M.Adj ⟨y, hy⟩ ⟨z, hz⟩ then 1 else 0) := by
    intro x y z hxy hxz hyz hH hx hy hz
    rw [hG.card_lowVertsOf_two_eq_card_edges]
    let e01 : Sym2 (highVerts G) := s(⟨x, hx⟩, ⟨y, hy⟩)
    let e02 : Sym2 (highVerts G) := s(⟨x, hx⟩, ⟨z, hz⟩)
    let e12 : Sym2 (highVerts G) := s(⟨y, hy⟩, ⟨z, hz⟩)
    have hne01 : e01 ≠ e02 := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hyz (congrArg Subtype.val h2)
      · exact hxz (congrArg Subtype.val h1)
    have hne02 : e01 ≠ e12 := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy (congrArg Subtype.val h1)
      · exact hxz (congrArg Subtype.val h1)
    have hne12 : e02 ≠ e12 := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy (congrArg Subtype.val h1)
      · exact hxz (congrArg Subtype.val h1)
    have hsub : M.edgeFinset = ({e01, e02, e12} : Finset _).filter (fun e => e ∈ M.edgeFinset) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro he
        refine ⟨?_, he⟩
        induction e using Sym2.ind with
        | _ p q =>
          have hpq : p ≠ q := M.ne_of_adj (M.mem_edgeFinset.mp he)
          have hp : p.1 ∈ ({x, y, z} : Finset V) := hH ▸ p.2
          have hq : q.1 ∈ ({x, y, z} : Finset V) := hH ▸ q.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq
          · exact (hpq (Subtype.ext (hp.trans hq.symm))).elim
          · rw [show p = ⟨x, hx⟩ from Subtype.ext hp, show q = ⟨y, hy⟩ from Subtype.ext hq]
            exact Or.inl rfl
          · rw [show p = ⟨x, hx⟩ from Subtype.ext hp, show q = ⟨z, hz⟩ from Subtype.ext hq]
            exact Or.inr (Or.inl rfl)
          · rw [show p = ⟨y, hy⟩ from Subtype.ext hp, show q = ⟨x, hx⟩ from Subtype.ext hq, Sym2.eq_swap]
            exact Or.inl rfl
          · exact (hpq (Subtype.ext (hp.trans hq.symm))).elim
          · rw [show p = ⟨y, hy⟩ from Subtype.ext hp, show q = ⟨z, hz⟩ from Subtype.ext hq]
            exact Or.inr (Or.inr rfl)
          · rw [show p = ⟨z, hz⟩ from Subtype.ext hp, show q = ⟨x, hx⟩ from Subtype.ext hq, Sym2.eq_swap]
            exact Or.inr (Or.inl rfl)
          · rw [show p = ⟨z, hz⟩ from Subtype.ext hp, show q = ⟨y, hy⟩ from Subtype.ext hq, Sym2.eq_swap]
            exact Or.inr (Or.inr rfl)
          · exact (hpq (Subtype.ext (hp.trans hq.symm))).elim
      · exact fun h => h.2
    rw [hsub, Finset.card_filter, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, e01, e02, e12]
    omega
  by_cases h1 : M.Adj ⟨a, haH⟩ ⟨b, hbH⟩ <;>
  by_cases h2 : M.Adj ⟨a, haH⟩ ⟨c, hcH⟩ <;>
  by_cases h3 : M.Adj ⟨b, hbH⟩ ⟨c, hcH⟩
  · obtain ⟨p, q, r, hpq, hpr, hqr, hset, hd1, hd2⟩ := sort3 a b c hab hac hbc
    have hHp : highVerts G = {p, q, r} := hH_abc.trans hset.symm
    have hall : ∀ (x y : highVerts G), x ≠ y → M.Adj x y := fun x y hxy => by
      have hx : x.1 ∈ ({a, b, c} : Finset V) := hH_abc ▸ x.2
      have hy : y.1 ∈ ({a, b, c} : Finset V) := hH_abc ▸ y.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
      · rw [show x = ⟨a, haH⟩ from Subtype.ext hx, show y = ⟨b, hbH⟩ from Subtype.ext hy]; exact h1
      · rw [show x = ⟨a, haH⟩ from Subtype.ext hx, show y = ⟨c, hcH⟩ from Subtype.ext hy]; exact h2
      · rw [show x = ⟨b, hbH⟩ from Subtype.ext hx, show y = ⟨a, haH⟩ from Subtype.ext hy]; exact h1.symm
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
      · rw [show x = ⟨b, hbH⟩ from Subtype.ext hx, show y = ⟨c, hcH⟩ from Subtype.ext hy]; exact h3
      · rw [show x = ⟨c, hcH⟩ from Subtype.ext hx, show y = ⟨a, haH⟩ from Subtype.ext hy]; exact h2.symm
      · rw [show x = ⟨c, hcH⟩ from Subtype.ext hx, show y = ⟨b, hbH⟩ from Subtype.ext hy]; exact h3.symm
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
    have hpH : p ∈ highVerts G := by rw [hHp]; simp
    have hqH : q ∈ highVerts G := by rw [hHp]; simp
    have hrH : r ∈ highVerts G := by rw [hHp]; simp
    refine ⟨3, p, q, r, by omega, hpq, hpr, hqr, hHp, ?_,
      by omega, by omega, by omega, fun _ => ⟨hd1, hd2⟩, fun hp' hq' hr' =>
      ⟨by simp [hall ⟨p, hp'⟩ ⟨q, hq'⟩ (fun h => hpq (congrArg Subtype.val h))],
       by simp [hall ⟨p, hp'⟩ ⟨r, hr'⟩ (fun h => hpr (congrArg Subtype.val h))],
       by simp [hall ⟨q, hq'⟩ ⟨r, hr'⟩ (fun h => hqr (congrArg Subtype.val h))]⟩⟩
    rw [hcardM p q r hpq hpr hqr hHp hpH hqH hrH]
    have h1' := hall ⟨p, hpH⟩ ⟨q, hqH⟩ (fun h => hpq (congrArg Subtype.val h))
    have h2' := hall ⟨p, hpH⟩ ⟨r, hrH⟩ (fun h => hpr (congrArg Subtype.val h))
    have h3' := hall ⟨q, hqH⟩ ⟨r, hrH⟩ (fun h => hqr (congrArg Subtype.val h))
    simp [h1', h2', h3']
  · by_cases hdeg : G.degree c ≤ G.degree b
    · refine ⟨2, a, b, c, by omega, hab, hac, hbc, hH_abc, ?_,
        by omega, by omega, fun _ => hdeg, by omega, fun _ _ _ => by simp [h1, h2, h3]⟩
      rw [hcardM a b c hab hac hbc hH_abc haH hbH hcH]; simp [h1, h2, h3]
    · have hH' : highVerts G = {a, c, b} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, a, c, b, by omega, hac, hab, hbc.symm, hH', ?_,
        by omega, by omega, fun _ => by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM a c b hac hab hbc.symm hH' haH hcH hbH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree c ≤ G.degree a
    · have hH' : highVerts G = {b, a, c} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, b, a, c, by omega, hab.symm, hbc, hac, hH', ?_,
        by omega, by omega, fun _ => hdeg, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM b a c hab.symm hbc hac hH' hbH haH hcH]; simp [h1, h2, h3, M.adj_comm]
    · have hH' : highVerts G = {b, c, a} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, b, c, a, by omega, hbc, hab.symm, hac.symm, hH', ?_,
        by omega, by omega, fun _ => by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM b c a hbc hab.symm hac.symm hH' hbH hcH haH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree b ≤ G.degree a
    · refine ⟨1, a, b, c, by omega, hab, hac, hbc, hH_abc, ?_,
        by omega, fun _ => hdeg, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3]⟩
      rw [hcardM a b c hab hac hbc hH_abc haH hbH hcH]; simp [h1, h2, h3]
    · have hH' : highVerts G = {b, a, c} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, b, a, c, by omega, hab.symm, hbc, hac, hH', ?_,
        by omega, fun _ => by omega, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM b a c hab.symm hbc hac hH' hbH haH hcH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree b ≤ G.degree a
    · have hH' : highVerts G = {c, a, b} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, c, a, b, by omega, hac.symm, hbc.symm, hab, hH', ?_,
        by omega, by omega, fun _ => hdeg, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM c a b hac.symm hbc.symm hab hH' hcH haH hbH]; simp [h1, h2, h3, M.adj_comm]
    · have hH' : highVerts G = {c, b, a} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨2, c, b, a, by omega, hbc.symm, hac.symm, hab.symm, hH', ?_,
        by omega, by omega, fun _ => by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM c b a hbc.symm hac.symm hab.symm hH' hcH hbH haH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree c ≤ G.degree a
    · have hH' : highVerts G = {a, c, b} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, a, c, b, by omega, hac, hab, hbc.symm, hH', ?_,
        by omega, fun _ => hdeg, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM a c b hac hab hbc.symm hH' haH hcH hbH]; simp [h1, h2, h3, M.adj_comm]
    · have hH' : highVerts G = {c, a, b} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, c, a, b, by omega, hac.symm, hbc.symm, hab, hH', ?_,
        by omega, fun _ => by omega, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM c a b hac.symm hbc.symm hab hH' hcH haH hbH]; simp [h1, h2, h3, M.adj_comm]
  · by_cases hdeg : G.degree c ≤ G.degree b
    · have hH' : highVerts G = {b, c, a} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, b, c, a, by omega, hbc, hab.symm, hac.symm, hH', ?_,
        by omega, fun _ => hdeg, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM b c a hbc hab.symm hac.symm hH' hbH hcH haH]; simp [h1, h2, h3, M.adj_comm]
    · have hH' : highVerts G = {c, b, a} := by rw [hH_abc]; ext w; simp; tauto
      refine ⟨1, c, b, a, by omega, hbc.symm, hac.symm, hab.symm, hH', ?_,
        by omega, fun _ => by omega, by omega, by omega, fun _ _ _ => by simp [h1, h2, h3, M.adj_comm]⟩
      rw [hcardM c b a hbc.symm hac.symm hab.symm hH' hcH hbH haH]; simp [h1, h2, h3, M.adj_comm]
  · obtain ⟨p, q, r, hpq, hpr, hqr, hset, hd1, hd2⟩ := sort3 a b c hab hac hbc
    have hHp : highVerts G = {p, q, r} := hH_abc.trans hset.symm
    have hnone : ∀ (x y : highVerts G), ¬M.Adj x y := fun x y hadj => by
      have hx : x.1 ∈ ({a, b, c} : Finset V) := hH_abc ▸ x.2
      have hy : y.1 ∈ ({a, b, c} : Finset V) := hH_abc ▸ y.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
      · exact hadj.ne (Subtype.ext (hx.trans hy.symm))
      · exact h1 (by rwa [show x = ⟨a, haH⟩ from Subtype.ext hx, show y = ⟨b, hbH⟩ from Subtype.ext hy] at hadj)
      · exact h2 (by rwa [show x = ⟨a, haH⟩ from Subtype.ext hx, show y = ⟨c, hcH⟩ from Subtype.ext hy] at hadj)
      · exact h1 (by rw [show x = ⟨b, hbH⟩ from Subtype.ext hx, show y = ⟨a, haH⟩ from Subtype.ext hy] at hadj; exact hadj.symm)
      · exact hadj.ne (Subtype.ext (hx.trans hy.symm))
      · exact h3 (by rwa [show x = ⟨b, hbH⟩ from Subtype.ext hx, show y = ⟨c, hcH⟩ from Subtype.ext hy] at hadj)
      · exact h2 (by rw [show x = ⟨c, hcH⟩ from Subtype.ext hx, show y = ⟨a, haH⟩ from Subtype.ext hy] at hadj; exact hadj.symm)
      · exact h3 (by rw [show x = ⟨c, hcH⟩ from Subtype.ext hx, show y = ⟨b, hbH⟩ from Subtype.ext hy] at hadj; exact hadj.symm)
      · exact hadj.ne (Subtype.ext (hx.trans hy.symm))
    have hpH : p ∈ highVerts G := by rw [hHp]; simp
    have hqH : q ∈ highVerts G := by rw [hHp]; simp
    have hrH : r ∈ highVerts G := by rw [hHp]; simp
    refine ⟨0, p, q, r, by omega, hpq, hpr, hqr, hHp, ?_,
      fun _ => ⟨hd1, hd2⟩, by omega, by omega, by omega, fun _ _ _ => by simp [hnone]⟩
    rw [hcardM p q r hpq hpr hqr hHp hpH hqH hrH]; simp [hnone]

private theorem false_of_h3 {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (hge10 : 10 ≤ Fintype.card V) (hle15 : Fintype.card V ≤ 15)
    (hh : #(highVerts G) = 3) : False := by
  have no4 : ¬HasCycleOfLength G 4 := fun h => hG.no_dyadic h.hasDyadicCycle_of_four
  have no8 : ¬HasCycleOfLength G 8 := fun h => hG.no_dyadic h.hasDyadicCycle_of_eight
  obtain ⟨eM, u₀, u₁, u₂, heM3, hu01, hu02, hu12, hH012, hcardL2, hs0, hs1, hs2, hs3, hMadj⟩ :=
    exists_h3_canon hG hh
  have hu₀H : u₀ ∈ highVerts G := by rw [hH012]; simp
  have hu₁H : u₁ ∈ highVerts G := by rw [hH012]; simp
  have hu₂H : u₂ ∈ highVerts G := by rw [hH012]; simp
  obtain ⟨hM01, hM02, hM12⟩ := hMadj hu₀H hu₁H hu₂H
  set D0 := G.degree u₀ with hD0_def
  set D1 := G.degree u₁ with hD1_def
  set D2 := G.degree u₂ with hD2_def
  have hD0_ge : 4 ≤ D0 := mem_highVerts.mp hu₀H
  have hD1_ge : 4 ≤ D1 := mem_highVerts.mp hu₁H
  have hD2_ge : 4 ≤ D2 := mem_highVerts.mp hu₂H
  have hD0_bd : 1 + 2 * D0 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₀
  have hD1_bd : 1 + 2 * D1 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₁
  have hD2_bd : 1 + 2 * D2 ≤ Fintype.card V := one_add_two_mul_degree_le hG.min_deg no4 u₂
  have hD0_odd : Odd D0 → 2 + 2 * D0 ≤ Fintype.card V :=
    two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hD1_odd : Odd D1 → 2 + 2 * D1 ≤ Fintype.card V :=
    two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hD2_odd : Odd D2 → 2 + 2 * D2 ≤ Fintype.card V :=
    two_add_two_mul_degree_le_of_odd hG.min_deg no4
  have hsumH : ∑ u ∈ highVerts G, G.degree u = D0 + D1 + D2 := by
    rw [hH012, Finset.sum_insert (by simp [hu01, hu02]), Finset.sum_pair hu12]; omega
  have hsum_le := hG.sum_degrees_high_le
  rw [hsumH, hh, hcardL2] at hsum_le
  have hev := handshaking_high_low hG.min_deg
  rw [hsumH, hh] at hev
  have hlow_other : ∀ v : V, v ≠ u₀ → v ≠ u₁ → v ≠ u₂ → G.degree v = 3 := fun v h0 h1 h2 => by
    have hge := hG.min_deg v
    by_contra h3
    have hvH : v ∈ highVerts G := mem_highVerts.mpr (by omega)
    rw [hH012, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvH
    rcases hvH with rfl | rfl | rfl <;> contradiction
  let uAt (i : ℕ) : V := match i with | 0 => u₀ | 1 => u₁ | _ => u₂
  let dM0 := (if 1 ≤ eM then 1 else 0) + (if 2 ≤ eM then 1 else 0)
  let dM1 := (if 1 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0)
  let dM2 := (if 2 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0)
  have heM_mem : eM ∈ [0, 1, 2, 3] := mem_list_0_3 heM3
  have hexL2 : ∀ (p : ℕ × ℕ), p ∈ ddMEdgesH3 eM →
      ∃ v ∈ lowVertsOf G 2, G.Adj v (uAt p.1) ∧ G.Adj v (uAt p.2) := by
    intro p hp
    rcases ddMEdgesH3_mem_iff eM heM_mem p hp with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact (hM01.mpr h).2
    · exact (hM02.mpr h).2
    · exact (hM12.mpr h).2
  choose l2of hl2mem hl2a hl2b using hexL2
  let L2 : List V := (ddMEdgesH3 eM).attach.map fun ⟨p, hp⟩ => l2of p hp
  have hL2_len : L2.length = eM := by
    dsimp only [L2]; rw [List.length_map, List.length_attach, ddMEdgesH3_len eM heM_mem]
  have huAt_inj : ∀ {i j : ℕ}, i < 3 → j < 3 → uAt i = uAt j → i = j := by
    intro i j hi hj h
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      dsimp only [uAt] at h
    · rfl
    · exact (hu01 h).elim
    · exact (hu02 h).elim
    · exact (hu01 h.symm).elim
    · rfl
    · exact (hu12 h).elim
    · exact (hu02 h.symm).elim
    · exact (hu12 h.symm).elim
    · rfl
  have huAtH : ∀ i < 3, uAt i ∈ highVerts G := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> assumption
  have hl2_inj : ∀ {p q : ℕ × ℕ} (hp : p ∈ ddMEdgesH3 eM) (hq : q ∈ ddMEdgesH3 eM),
      l2of p hp = l2of q hq → p = q := by
    intro p q hp hq heq
    have hpe := ddMEdgesH3_bounds eM heM_mem p hp
    have hqe := ddMEdgesH3_bounds eM heM_mem q hq
    have hsetp := highNbrs_eq_pair (hl2mem p hp) (huAtH p.1 hpe.1) (huAtH p.2 hpe.2.1)
      (fun h => by have := huAt_inj hpe.1 hpe.2.1 h; omega) (hl2a p hp) (hl2b p hp)
    have hsetq := highNbrs_eq_pair (hl2mem q hq) (huAtH q.1 hqe.1) (huAtH q.2 hqe.2.1)
      (fun h => by have := huAt_inj hqe.1 hqe.2.1 h; omega) (hl2a q hq) (hl2b q hq)
    rw [heq] at hsetp
    have hpair : ({uAt p.1, uAt p.2} : Finset V) = {uAt q.1, uAt q.2} := hsetp.symm.trans hsetq
    have h1 : uAt p.1 ∈ ({uAt q.1, uAt q.2} : Finset V) := by rw [← hpair]; simp
    have h2 : uAt p.2 ∈ ({uAt q.1, uAt q.2} : Finset V) := by rw [← hpair]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have := huAt_inj hpe.1 hqe.1 h1; have := huAt_inj hpe.2.1 hqe.1 h2; omega
    · have e1 := huAt_inj hpe.1 hqe.1 h1; have e2 := huAt_inj hpe.2.1 hqe.2.1 h2; ext <;> omega
    · have := huAt_inj hpe.1 hqe.2.1 h1; have := huAt_inj hpe.2.1 hqe.1 h2; omega
    · have := huAt_inj hpe.1 hqe.2.1 h1; have := huAt_inj hpe.2.1 hqe.2.1 h2; omega
  have hL2_nd : L2.Nodup :=
    List.Nodup.map (fun ⟨p, hp⟩ ⟨q, hq⟩ heq => Subtype.ext (hl2_inj hp hq heq))
      (List.Nodup.attach (ddMEdgesH3_nodup eM heM_mem))
  have hL2_toFinset : L2.toFinset = lowVertsOf G 2 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      rw [List.mem_toFinset] at hv
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp hv
      exact hl2mem p hp
    · rw [List.toFinset_card_of_nodup hL2_nd, hL2_len, hcardL2]
  let S0 : Finset V := G.neighborFinset u₀ \ lowVertsOf G 2
  let S1 : Finset V := G.neighborFinset u₁ \ lowVertsOf G 2
  let S2 : Finset V := G.neighborFinset u₂ \ lowVertsOf G 2
  have hinter_L2 : ∀ (i : ℕ) (hi : i < 3),
      #(G.neighborFinset (uAt i) ∩ lowVertsOf G 2) =
        if i = 0 then dM0 else if i = 1 then dM1 else dM2 := by
    intro i hi
    have hsub : G.neighborFinset (uAt i) ∩ lowVertsOf G 2 =
        (((ddMEdgesH3 eM).attach.filter fun ⟨p, _⟩ => p.1 = i ∨ p.2 = i).map
          fun ⟨p, hp⟩ => l2of p hp).toFinset := by
      ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
        List.mem_map, List.mem_filter, List.mem_attach, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨huv, hv2⟩
        have hvL2 : v ∈ L2 := (List.mem_toFinset).mp (hL2_toFinset.symm ▸ hv2)
        obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.mp hvL2
        refine ⟨⟨p, hp⟩, ?_, rfl⟩
        have hpe := ddMEdgesH3_bounds eM heM_mem p hp
        have hsetp := highNbrs_eq_pair (hl2mem p hp) (huAtH p.1 hpe.1) (huAtH p.2 hpe.2.1)
          (fun h => by have := huAt_inj hpe.1 hpe.2.1 h; omega) (hl2a p hp) (hl2b p hp)
        have hui : uAt i ∈ ({uAt p.1, uAt p.2} : Finset V) := by
          rw [← hsetp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, mem_highVerts.mp (huAtH i hi)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hui
        rcases hui with h | h
        · exact Or.inl (huAt_inj hi hpe.1 h).symm
        · exact Or.inr (huAt_inj hi hpe.2.1 h).symm
      · rintro ⟨⟨p, hp⟩, hpi | hpi, rfl⟩
        · exact ⟨hpi ▸ (hl2a p hp).symm, hl2mem p hp⟩
        · exact ⟨hpi ▸ (hl2b p hp).symm, hl2mem p hp⟩
    rw [hsub]
    have hnd : (((ddMEdgesH3 eM).attach.filter fun ⟨p, _⟩ => p.1 = i ∨ p.2 = i).map
        fun ⟨p, hp⟩ => l2of p hp).Nodup :=
      List.Nodup.map (fun ⟨p, hp⟩ ⟨q, hq⟩ heq => Subtype.ext (hl2_inj hp hq heq))
        ((List.Nodup.attach (ddMEdgesH3_nodup eM heM_mem)).filter _)
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
    have hlen_eq : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → Bool),
        (l.attach.filter fun x => f x.1).length = (l.filter f).length := by
      intro l f; induction l with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.attach_cons, List.filter_cons]
        split_ifs <;> simp [List.filter_map, Function.comp_def, ← ih]
    rw [hlen_eq (ddMEdgesH3 eM) (fun p => decide (p.1 = i ∨ p.2 = i))]
    have hcnt := ddMEdgesH3_deg_count eM heM_mem i (mem_list_0_2 hi)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> exact hcnt
  have hS0card : #S0 = D0 - dM0 := by
    have := Finset.card_sdiff_add_card_inter (G.neighborFinset u₀) (lowVertsOf G 2)
    have h0 : #(G.neighborFinset u₀ ∩ lowVertsOf G 2) = dM0 := hinter_L2 0 (by omega)
    rw [G.card_neighborFinset_eq_degree, h0] at this
    change #S0 + dM0 = D0 at this; omega
  have hS1card : #S1 = D1 - dM1 := by
    have := Finset.card_sdiff_add_card_inter (G.neighborFinset u₁) (lowVertsOf G 2)
    have h1 : #(G.neighborFinset u₁ ∩ lowVertsOf G 2) = dM1 := hinter_L2 1 (by omega)
    rw [G.card_neighborFinset_eq_degree, h1] at this
    change #S1 + dM1 = D1 at this; omega
  have hS2card : #S2 = D2 - dM2 := by
    have := Finset.card_sdiff_add_card_inter (G.neighborFinset u₂) (lowVertsOf G 2)
    have h2 : #(G.neighborFinset u₂ ∩ lowVertsOf G 2) = dM2 := hinter_L2 2 (by omega)
    rw [G.card_neighborFinset_eq_degree, h2] at this
    change #S2 + dM2 = D2 at this; omega
  have hcommon_L2 : ∀ {x y z : V}, x ∈ highVerts G → y ∈ highVerts G → x ≠ y →
      G.Adj x z → G.Adj y z → z ∈ lowVertsOf G 2 := by
    intro x y z hx hy hxy hxz hyz
    have hzL : z ∈ lowVerts G := hG.adj_high_mem_low hx hxz
    refine mem_lowVertsOf.mpr ⟨mem_lowVerts.mp hzL, ?_⟩
    have hge2 : 2 ≤ #(Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u) := by
      have hsub : ({x, y} : Finset V) ⊆ Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz.symm, mem_highVerts.mp hx⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz.symm, mem_highVerts.mp hy⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at this; exact this
    obtain ⟨w, hwL, hzw⟩ := hG.exists_low_adj_of_low hzL
    have hsub : (Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u) ⊆
        (G.neighborFinset z).erase w := by
      intro u hu; rw [Finset.mem_filter] at hu
      refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset _ _).mpr hu.2.1⟩
      rintro rfl; have := mem_lowVerts.mp hwL; have := hu.2.2; omega
    have hle2 : #(Finset.univ.filter fun u => G.Adj z u ∧ 4 ≤ G.degree u) ≤ 2 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hzw),
        G.card_neighborFinset_eq_degree, mem_lowVerts.mp hzL] at this
      exact this
    omega
  have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun z hz0 hz1 =>
    (Finset.mem_sdiff.mp hz0).2 (hcommon_L2 hu₀H hu₁H hu01
      ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz0).1)
      ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz1).1))
  have hdisj02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun z hz0 hz2 =>
    (Finset.mem_sdiff.mp hz0).2 (hcommon_L2 hu₀H hu₂H hu02
      ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz0).1)
      ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz2).1))
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun z hz1 hz2 =>
    (Finset.mem_sdiff.mp hz1).2 (hcommon_L2 hu₁H hu₂H hu12
      ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz1).1)
      ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz2).1))
  let L : List V := [u₀, u₁, u₂] ++ L2 ++ S0.toList ++ S1.toList ++ S2.toList
  have hdM_sum : dM0 + dM1 + dM2 = 2 * eM := by
    dsimp [dM0, dM1, dM2]; split_ifs <;> omega
  have hL_len : L.length = 3 + eM + (D0 - dM0) + (D1 - dM1) + (D2 - dM2) := by
    simp only [L, List.length_append, List.length_cons, List.length_nil, hL2_len,
      Finset.length_toList, hS0card, hS1card, hS2card]
  have hL_nd : L.Nodup := by
    have hS01 : (S0.toList ++ S1.toList).Nodup := List.nodup_append.mpr
      ⟨S0.nodup_toList, S1.nodup_toList, fun x hx y hy hxy =>
        Finset.disjoint_left.mp hdisj01 (Finset.mem_toList.mp hx) (Finset.mem_toList.mp (hxy ▸ hy))⟩
    have hS012 : (S0.toList ++ S1.toList ++ S2.toList).Nodup := List.nodup_append.mpr
      ⟨hS01, S2.nodup_toList, fun x hx y hy hxy => by
        subst hxy
        rcases List.mem_append.mp hx with h | h
        · exact Finset.disjoint_left.mp hdisj02 (Finset.mem_toList.mp h) (Finset.mem_toList.mp hy)
        · exact Finset.disjoint_left.mp hdisj12 (Finset.mem_toList.mp h) (Finset.mem_toList.mp hy)⟩
    have hL2S : (L2 ++ (S0.toList ++ S1.toList ++ S2.toList)).Nodup := List.nodup_append.mpr
      ⟨hL2_nd, hS012, fun x hx y hy hxy => by
        subst hxy
        have hx2 : x ∈ lowVertsOf G 2 := hL2_toFinset ▸ List.mem_toFinset.mpr hx
        rcases List.mem_append.mp hy with h01 | h2
        · rcases List.mem_append.mp h01 with h0 | h1
          · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h0)).2 hx2
          · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h1)).2 hx2
        · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).2 hx2⟩
    have hL_eq : L = [u₀, u₁, u₂] ++ (L2 ++ (S0.toList ++ S1.toList ++ S2.toList)) := by
      simp [L, List.append_assoc]
    rw [hL_eq, List.nodup_append]
    refine ⟨by simp [hu01, hu02, hu12], hL2S, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hxH : x ∈ highVerts G := by rw [hH012]; simpa using hx
    have hxL : x ∈ lowVerts G := by
      rcases List.mem_append.mp hy with h2 | hS
      · exact mem_lowVerts.mpr (mem_lowVertsOf.mp (hL2_toFinset ▸ List.mem_toFinset.mpr h2)).1
      · rcases List.mem_append.mp hS with h01 | h2
        · rcases List.mem_append.mp h01 with h0 | h1
          · exact hG.adj_high_mem_low hu₀H
              ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp h0)).1)
          · exact hG.adj_high_mem_low hu₁H
              ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp h1)).1)
        · exact hG.adj_high_mem_low hu₂H
            ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).1)
    exact Finset.disjoint_left.mp disjoint_lowVerts_highVerts hxL hxH
  let e := equivOfNodupPrefix L hL_nd
  have hspec : (Fintype.card V, eM, D0, D1, D2) ∈ specsH3 := by
    obtain ⟨m, hm⟩ := hev
    refine mem_specsH3_of_ok _ (mem_list_10_15 hge10 hle15) _ heM_mem
      _ (mem_list_4_7 hD0_ge (by omega)) _ (mem_list_4_7 hD1_ge (by omega))
      _ (mem_list_4_7 hD2_ge (by omega)) ?_
    simp only [okH3, decide_eq_true_eq]
    exact ⟨hge10, hle15, heM3, hD0_ge, hD1_ge, hD2_ge, hD0_bd, hD1_bd, hD2_bd,
      fun h => hD0_odd ⟨D0 / 2, by omega⟩, fun h => hD1_odd ⟨D1 / 2, by omega⟩,
      fun h => hD2_odd ⟨D2 / 2, by omega⟩, hsum_le, by omega, hs0, hs1, hs2, hs3⟩
  have hL_0 : L[0]'(by omega) = u₀ := rfl
  have hL_1 : L[1]'(by omega) = u₁ := rfl
  have hL_2 : L[2]'(by omega) = u₂ := rfl
  have hL_uAt : ∀ (i : ℕ) (hi : i < 3), L[i]'(by omega) = uAt i := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rfl
  have hL_L2 : ∀ (k : ℕ) (hk : k < eM), L[3 + k]'(by omega) = L2[k]'(by omega) := by
    intro k hk
    have hL_eq : L = [u₀, u₁, u₂] ++ (L2 ++ (S0.toList ++ S1.toList ++ S2.toList)) := by
      simp [L, List.append_assoc]
    have h3 : ([u₀, u₁, u₂] : List V).length = 3 := rfl
    simp only [hL_eq]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    congr 1; omega
  have hL_S0 : ∀ (i : ℕ) (hi : i < D0 - dM0), L[3 + eM + i]'(by omega) ∈ S0 := by
    intro i hi
    have hpre : ([u₀, u₁, u₂] ++ L2).length = 3 + eM := by simp [hL2_len]; omega
    have hL_eq : L = ([u₀, u₁, u₂] ++ L2) ++ (S0.toList ++ (S1.toList ++ S2.toList)) := by
      simp [L, List.append_assoc]
    simp only [hL_eq]
    rw [List.getElem_append_right (hpre.le.trans (Nat.le_add_right _ _)),
      List.getElem_append_left (by rw [hpre, Nat.add_sub_cancel_left, Finset.length_toList, hS0card]; exact hi)]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have hL_S1 : ∀ (i : ℕ) (hi : i < D1 - dM1), L[3 + eM + (D0 - dM0) + i]'(by omega) ∈ S1 := by
    intro i hi
    have hpre : ([u₀, u₁, u₂] ++ L2 ++ S0.toList).length = 3 + eM + (D0 - dM0) := by
      simp [hL2_len, Finset.length_toList, hS0card]; omega
    have hL_eq : L = ([u₀, u₁, u₂] ++ L2 ++ S0.toList) ++ (S1.toList ++ S2.toList) := by
      simp [L, List.append_assoc]
    simp only [hL_eq]
    rw [List.getElem_append_right (hpre.le.trans (Nat.le_add_right _ _)),
      List.getElem_append_left (by rw [hpre, Nat.add_sub_cancel_left, Finset.length_toList, hS1card]; exact hi)]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have hL_S2 : ∀ (i : ℕ) (hi : i < D2 - dM2),
      L[3 + eM + (D0 - dM0) + (D1 - dM1) + i]'(by omega) ∈ S2 := by
    intro i hi
    have hpre : ([u₀, u₁, u₂] ++ L2 ++ S0.toList ++ S1.toList).length =
        3 + eM + (D0 - dM0) + (D1 - dM1) := by
      simp [hL2_len, Finset.length_toList, hS0card, hS1card]; omega
    dsimp only [L]
    rw [List.getElem_append_right (hpre.le.trans (Nat.le_add_right _ _))]
    exact Finset.mem_toList.mp (List.getElem_mem _)
  have he0 : e ⟨0, by omega⟩ = u₀ := (equivOfNodupPrefix_lt L hL_nd (by omega) (by omega)).trans hL_0
  have he1 : e ⟨1, by omega⟩ = u₁ := (equivOfNodupPrefix_lt L hL_nd (by omega) (by omega)).trans hL_1
  have he2 : e ⟨2, by omega⟩ = u₂ := (equivOfNodupPrefix_lt L hL_nd (by omega) (by omega)).trans hL_2
  have hdeg : ∀ i : Fin (Fintype.card V), G.degree (e i) = degOf [(0, D0), (1, D1), (2, D2)] i := by
    intro i
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, he0]; exact hD0_def.symm.trans (degOf_three_0 D0 D1 D2).symm
    · by_cases hi1 : i.1 = 1
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, he1]; exact hD1_def.symm.trans (degOf_three_1 D0 D1 D2).symm
      · by_cases hi2 : i.1 = 2
        · rw [show i = ⟨2, by omega⟩ from Fin.ext hi2, he2]; exact hD2_def.symm.trans (degOf_three_2 D0 D1 D2).symm
        · have hne0 : e i ≠ u₀ := by rw [← he0]; exact fun h => hi0 (congrArg Fin.val (e.injective h))
          have hne1 : e i ≠ u₁ := by rw [← he1]; exact fun h => hi1 (congrArg Fin.val (e.injective h))
          have hne2 : e i ≠ u₂ := by rw [← he2]; exact fun h => hi2 (congrArg Fin.val (e.injective h))
          exact (hlow_other _ hne0 hne1 hne2).trans (degOf_three_other D0 D1 D2 i.1 hi0 hi1 hi2).symm
  have hL_le_V : L.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hL_nd, ← Finset.card_univ]; exact Finset.card_le_univ _
  have hlenM : (ddMEdgesH3 eM).length = eM := ddMEdgesH3_len eM heM_mem
  refine false_of_ddInit e hdeg no4 no8 ?_ (fun _ h => by simp at h) ?_ (fun _ h => by simp at h)
    (refuted_h3 (Fintype.card V) eM D0 D1 D2 hspec)
  · intro p hp
    simp only [ddEdgesH3, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((⟨⟨⟨a', b'⟩, k⟩, hmem, rfl | rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · have hzip := List.mem_zipIdx hmem
      have hpe := ddMEdgesH3_bounds eM heM_mem (a', b') (hzip.2.2 ▸ List.getElem_mem _)
      dsimp only; exact ⟨by omega, by omega⟩
    · have hzip := List.mem_zipIdx hmem
      have hpe := ddMEdgesH3_bounds eM heM_mem (a', b') (hzip.2.2 ▸ List.getElem_mem _)
      dsimp only; exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · intro p hp h1 h2
    simp only [ddEdgesH3, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((⟨⟨⟨a', b'⟩, k⟩, hmem, rfl | rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
    · have hzip := List.mem_zipIdx hmem
      have hk : k < eM := by omega
      have hpe := ddMEdgesH3_bounds eM heM_mem (a', b') (hzip.2.2 ▸ List.getElem_mem _)
      dsimp only at h1 h2 ⊢
      rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_uAt a' hpe.1, hL_L2 k hk]
      dsimp only [L2]
      rw [List.getElem_map, List.getElem_attach]
      have hget : (ddMEdgesH3 eM)[k]'(by omega) = (a', b') := by simpa using hzip.2.2.symm
      have hadj := (hl2a ((ddMEdgesH3 eM)[k]'(by omega)) (List.getElem_mem (by omega))).symm
      simpa [hget] using hadj
    · have hzip := List.mem_zipIdx hmem
      have hk : k < eM := by omega
      have hpe := ddMEdgesH3_bounds eM heM_mem (a', b') (hzip.2.2 ▸ List.getElem_mem _)
      dsimp only at h1 h2 ⊢
      rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_uAt b' hpe.2.1, hL_L2 k hk]
      dsimp only [L2]
      rw [List.getElem_map, List.getElem_attach]
      have hget : (ddMEdgesH3 eM)[k]'(by omega) = (a', b') := by simpa using hzip.2.2.symm
      have hadj := (hl2b ((ddMEdgesH3 eM)[k]'(by omega)) (List.getElem_mem (by omega))).symm
      simpa [hget] using hadj
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_0]
      exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hL_S0 i hi)).1
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_1]
      exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hL_S1 i hi)).1
    · rw [equivOfNodupPrefix_lt L hL_nd (by omega) h1,
        equivOfNodupPrefix_lt L hL_nd (by omega) h2, hL_2]
      exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hL_S2 i hi)).1

/-! ### Main Royle (`n ≤ 15`) theorems -/

/-- **Royle's theorem for minimal counterexamples.** Every minimal Erdős–Gyárfás counterexample
has at least `16` vertices. -/
theorem IsMinCounterexample.sixteen_le_card {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinCounterexample G) : 16 ≤ Fintype.card V := by
  classical
  by_contra hlt
  have hle15 : Fintype.card V ≤ 15 := by omega
  have hge10 : 10 ≤ Fintype.card V := hG.ten_le_card
  have hh3 : #(highVerts G) ≤ 3 := hG.high_le_three_of_le_15 hle15
  have hcases : #(highVerts G) = 0 ∨ #(highVerts G) = 1 ∨ #(highVerts G) = 2 ∨
      #(highVerts G) = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact false_of_h0 hG hge10 hle15 h0
  · exact false_of_h1 hG hge10 hle15 h1
  · exact false_of_h2 hG hge10 hle15 h2
  · exact false_of_h3 hG hge10 hle15 h3

/-- **Royle's theorem (`n ≤ 15`, unconditional, no diameter assumption).** Every nonempty finite
simple graph of order at most `15` and minimum degree at least three contains a dyadic cycle. -/
theorem hasDyadicCycle_of_le_15 {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : ∀ v : V, 3 ≤ G.degree v) (hle : Fintype.card V ≤ 15) :
    HasDyadicCycle G := by
  by_contra hno
  obtain ⟨k, H, _, hk_le, hH⟩ := exists_min_counterexample ⟨‹Nonempty V›, hmin, hno⟩
  have h16 := hH.sixteen_le_card
  rw [Fintype.card_fin] at h16
  omega

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
