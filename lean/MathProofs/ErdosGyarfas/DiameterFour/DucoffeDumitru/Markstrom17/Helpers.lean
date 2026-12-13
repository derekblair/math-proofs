import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17.Defs
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Royle15.Defs
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.SmallOrders
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Doubling
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Cert16

/-!
# Shared structural and permutation helpers for Markström's theorem (`n ≤ 17`)
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17

open SimpleGraph Finset Completion
open Royle15 (ddEdgesH1 ddEdgesH3 ddMEdgesH3)

universe u

section MarkstromHelpers

variable {V : Type u}

/-- Any finite subset `S` whose induced subgraph has maximum degree `≤ 1` can be ordered as `t`
disjoint adjacent pairs followed by `#S - 2t` isolated vertices. -/
theorem m17_exists_matching_enum [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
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
        rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem huS, hcard]; omega
      have hn2 : 2 ≤ n := by
        have hsub : ({u, w} : Finset V) ⊆ S := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have := Finset.card_le_card hsub; rw [Finset.card_pair huw_ne, hcard] at this; exact this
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
        · rintro (rfl | rfl | hv); exact huS; exact hwS; exact hsubS' hv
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
          exact ⟨fun h => (hne_w (hdeg1 u huS L'[j'] (hsubS' hmemj) w hwS h huw)).elim,
            fun ⟨k, _, h1, h2⟩ => by omega⟩
        | 1, 0 => omega
        | 1, 1 => omega
        | 1, j' + 2 =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hj' : j' < L'.length := by simp at hj; omega
          have hmemj : L'[j'] ∈ S' := (hmem' _).mp (List.getElem_mem hj')
          have hne_u : L'[j'] ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmemj)
          exact ⟨fun h => (hne_u (hdeg1 w hwS L'[j'] (hsubS' hmemj) u huS h huw.symm)).elim,
            fun ⟨k, _, h1, _⟩ => by omega⟩
        | i' + 2, 0 => omega
        | i' + 2, 1 => omega
        | i' + 2, j' + 2 =>
          simp only [List.getElem_cons_succ]
          have hi' : i' < L'.length := by simp at hi; omega
          have hj' : j' < L'.length := by simp at hj; omega
          rw [hadj' i' j' hi' hj' (by omega)]
          exact ⟨fun ⟨k, hk, h1, h2⟩ => ⟨k + 1, by omega, by omega, by omega⟩,
            fun ⟨k, hk, h1, h2⟩ => ⟨k - 1, by omega, by omega, by omega⟩⟩
    · push Not at hex
      refine ⟨0, S.toList, by omega, S.nodup_toList, S.length_toList,
        fun v => Finset.mem_toList, fun i j hi hj _ => ?_⟩
      exact ⟨fun h => (hex S.toList[i] (Finset.mem_toList.mp (List.getElem_mem hi))
          S.toList[j] (Finset.mem_toList.mp (List.getElem_mem hj)) h).elim,
        fun ⟨k, hk, _⟩ => by omega⟩

noncomputable def m17EquivOfPrefix [Fintype V] [DecidableEq V]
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
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]; exact Finset.card_le_univ _
  have hfull_len : full.length = Fintype.card V := by
    dsimp only [full, rest]
    rw [List.length_append, Finset.length_toList,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      List.toFinset_card_of_nodup hnd]; omega
  refine Equiv.ofBijective (fun i : Fin (Fintype.card V) => full[i.1]'(by omega)) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff hfull_nd).mp hab), by simp⟩

theorem m17EquivOfPrefix_lt [Fintype V] [DecidableEq V]
    (L : List V) (hnd : L.Nodup) {i : ℕ} (hi : i < L.length) (hi' : i < Fintype.card V) :
    m17EquivOfPrefix L hnd ⟨i, hi'⟩ = L[i] := by
  dsimp only [m17EquivOfPrefix, Equiv.ofBijective_apply]
  exact List.getElem_append_left hi

noncomputable def reindexEquiv {n : ℕ} (e : Fin n ≃ V) (f : ℕ → ℕ)
    (hlt : ∀ a < n, f a < n) (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b) : Fin n ≃ V :=
  (Equiv.ofBijective (fun i : Fin n => (⟨f i.1, hlt i.1 i.2⟩ : Fin n))
    (Finite.injective_iff_bijective.mp fun a b hab =>
      Fin.ext (hinj a.1 a.2 b.1 b.2 (Fin.val_eq_of_eq hab)))).trans e

theorem m17_card_matchedNbrs_eq_two_mul [Fintype V] [DecidableEq V] {G : SimpleGraph V}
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
      rw [← hget]; exact List.getElem_mem (by omega)
    · intro hxt
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxt
      have hlen_take : (L.take (2 * t)).length = 2 * t := List.length_take_of_le ht
      have hiL : i < L.length := by omega
      rw [List.getElem_take]
      refine ⟨(hmem _).mp (List.getElem_mem hiL), ?_⟩
      by_cases hev : i % 2 = 0
      · refine ⟨L[i + 1]'(by omega), (hmem _).mp (List.getElem_mem (by omega)), ?_⟩
        exact (hadj i (i + 1) hiL (by omega) (by omega)).mpr ⟨i / 2, by omega, by omega, by omega⟩
      · refine ⟨L[i - 1]'(by omega), (hmem _).mp (List.getElem_mem (by omega)), ?_⟩
        exact ((hadj (i - 1) i (by omega) hiL (by omega)).mpr
          ⟨i / 2, by omega, by omega, by omega⟩).symm
  rw [heq, List.toFinset_card_of_nodup hnd.take, List.length_take_of_le ht]

theorem m17_sum_degrees_high_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G) :
    ∑ u ∈ highVerts G, G.degree u ≤ (Fintype.card V - #(highVerts G)) + #(lowVertsOf G 2) := by
  have hHL : #(lowVerts G) + #(highVerts G) = Fintype.card V :=
    card_lowVerts_add_highVerts hG.min_deg
  have hlhs : ∑ u ∈ highVerts G, G.degree u =
      ∑ u ∈ highVerts G, ∑ w ∈ lowVerts G, if G.Adj u w then 1 else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← G.card_neighborFinset_eq_degree]
    have heq : (lowVerts G).filter (G.Adj u) = G.neighborFinset u := by
      ext w; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨hG.adj_high_mem_low hu h, h⟩⟩
    rw [← heq, Finset.card_filter]
  rw [hlhs, Finset.sum_comm]
  have hper : ∀ w ∈ lowVerts G,
      (∑ u ∈ highVerts G, if G.Adj u w then 1 else 0) ≤
        1 + if w ∈ lowVertsOf G 2 then 1 else 0 := by
    intro w hw
    have hcnt : (∑ u ∈ highVerts G, if G.Adj u w then 1 else 0) =
        #(Finset.univ.filter fun u => G.Adj w u ∧ 4 ≤ G.degree u) := by
      rw [← Finset.card_filter]; congr 1; ext u; simp [mem_highVerts, G.adj_comm, and_comm]
    rw [hcnt]
    have hle2 := hG.card_high_nbrs_le_two_of_low hw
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

theorem m17_handshaking_high_low [Fintype V] [DecidableEq V] {G : SimpleGraph V}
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
    rw [Finset.sum_congr rfl fun v hv => mem_lowVerts.mp hv, Finset.sum_const, smul_eq_mul, mul_comm]
  have hHL := card_lowVerts_add_highVerts hmin
  rw [hsplit, hlow] at hsum
  exact ⟨#G.edgeFinset, by omega⟩

/-- Pick the two distinct ordered indices `a < b` of the neighbours of `e u` other than `e p`
when `deg(e u) = 3` and `G.Adj (e u) (e p)`. -/
theorem pick_two_other_idx [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (e : Fin n ≃ V) {u p : Fin n}
    (hd : G.degree (e u) = 3) (hup : G.Adj (e u) (e p)) :
    ∃ a b : Fin n, a.1 < b.1 ∧ a ≠ p ∧ b ≠ p ∧ G.Adj (e u) (e a) ∧ G.Adj (e u) (e b) := by
  have hcard : #((G.neighborFinset (e u)).erase (e p)) = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hup),
      G.card_neighborFinset_eq_degree, hd]
  obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hcard
  have hx : x ∈ (G.neighborFinset (e u)).erase (e p) := by rw [heq]; simp
  have hy : y ∈ (G.neighborFinset (e u)).erase (e p) := by rw [heq]; simp
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx hy
  let i := e.symm x
  let j := e.symm y
  have hij : i ≠ j := fun h => hxy (by simpa [i, j] using congrArg e h)
  have hi_eq : e i = x := e.apply_symm_apply x
  have hj_eq : e j = y := e.apply_symm_apply y
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
  · exact ⟨i, j, hlt, fun h => hx.1 (by rw [← hi_eq, h]), fun h => hy.1 (by rw [← hj_eq, h]),
      hi_eq.symm ▸ hx.2, hj_eq.symm ▸ hy.2⟩
  · exact ⟨j, i, hgt, fun h => hy.1 (by rw [← hj_eq, h]), fun h => hx.1 (by rw [← hi_eq, h]),
      hj_eq.symm ▸ hy.2, hi_eq.symm ▸ hx.2⟩

/-- Pick the unique third neighbour of a degree-`3` vertex `v` other than two distinct neighbours
`p ≠ q`. -/
theorem pick_third_nbr [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v p q : V} (hd : G.degree v = 3) (hpq : p ≠ q)
    (hvp : G.Adj v p) (hvq : G.Adj v q) :
    ∃ a : V, a ≠ p ∧ a ≠ q ∧ G.Adj v a := by
  have hq_mem : q ∈ (G.neighborFinset v).erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, (G.mem_neighborFinset _ _).mpr hvq⟩
  have hcard : #(((G.neighborFinset v).erase p).erase q) = 1 := by
    rw [Finset.card_erase_of_mem hq_mem,
      Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvp),
      G.card_neighborFinset_eq_degree, hd]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard
  have ha : a ∈ ((G.neighborFinset v).erase p).erase q := by rw [ha_eq]; simp
  rw [Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at ha
  exact ⟨a, ha.2.1, ha.1, ha.2.2⟩

/-- If `e 0` has degree `D` and `e 1, …, e D` are distinct neighbours of `e 0`, then no vertex
`e i` with `D < i` is adjacent to `e 0`. -/
theorem not_adj_zero_of_gt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n D : ℕ} (e : Fin n ≃ V) (hD : D < n)
    (hd0 : G.degree (e ⟨0, by omega⟩) = D)
    (hN : ∀ i : Fin D, G.Adj (e ⟨0, by omega⟩) (e ⟨i.1 + 1, by omega⟩))
    {k : Fin n} (hk : D < k.1) : ¬G.Adj (e ⟨0, by omega⟩) (e k) := by
  intro hadj
  let S : Finset V := Finset.univ.image (fun i : Fin D => e ⟨i.1 + 1, by omega⟩)
  have hsub : S ⊆ G.neighborFinset (e ⟨0, by omega⟩) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (G.mem_neighborFinset _ _).mpr (hN i)
  have hcard : #S = D := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have hval := congrArg Fin.val (e.injective hab); dsimp at hval; exact Fin.ext (by omega)), Finset.card_fin]
  have heq : S = G.neighborFinset (e ⟨0, by omega⟩) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hd0, hcard])
  have hmem : e k ∈ S := by rw [heq]; exact (G.mem_neighborFinset _ _).mpr hadj
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
  have hval := congrArg Fin.val (e.injective hi)
  dsimp at hval
  omega

/-- Unified `B₂(0)` star + matching + outside-neighbours embedding for a vertex `v` whose
neighbours all have degree `3`, also exposing `#(matchedNbrs G v) = 2 * t`. -/
theorem m17_exists_star_outside_equiv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : ∀ u : V, 3 ≤ G.degree u) (no4 : ¬HasCycleOfLength G 4)
    (v : V) (hN3 : ∀ u ∈ G.neighborFinset v, G.degree u = 3) :
    ∃ (t : ℕ) (e : Fin (Fintype.card V) ≃ V),
      2 * t ≤ G.degree v ∧ 1 + 3 * G.degree v - 2 * t ≤ Fintype.card V ∧
      #(matchedNbrs G v) = 2 * t ∧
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
  obtain ⟨t, N, htD, hNnd, hNlen, hNmem, hNadj⟩ := m17_exists_matching_enum (G.neighborFinset v) hdeg1
  rw [hNcard] at htD hNlen
  have hmatched : #(matchedNbrs G v) = 2 * t :=
    m17_card_matchedNbrs_eq_two_mul (by omega) hNnd hNmem hNadj
  have hbound : 1 + 3 * D - 2 * t ≤ Fintype.card V := by
    have := one_add_three_mul_sub_matched_le hmin no4 v; rw [hmatched] at this; exact this
  let B1 : Finset V := insert v (G.neighborFinset v)
  have hex1 : ∀ i : Fin (2 * t), ∃ x : V, x ∉ B1 ∧ G.Adj (N[i.1]'(by omega)) x := by
    intro ⟨i, hi⟩
    have hiL : i < N.length := by omega
    have huN : N[i] ∈ G.neighborFinset v := (hNmem _).mp (List.getElem_mem hiL)
    have hvu : G.Adj v N[i] := (G.mem_neighborFinset _ _).mp huN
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
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #(G.neighborFinset N[2 * t + j] \ B1))
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx hy
    exact ⟨x, y, hxy, hx.2, hy.2, hx.1, hy.1⟩
  choose out2a out2b hout2ne hout2aB hout2bB hout2aAdj hout2bAdj using hex2
  let L1 : List V := (List.finRange (2 * t)).map out1
  let L2 : List V := (List.finRange (D - 2 * t)).flatMap fun j => [out2a j, out2b j]
  let L : List V := [v] ++ N ++ L1 ++ L2
  have hL1_len : L1.length = 2 * t := by simp [L1]
  have hL2_len : L2.length = 2 * (D - 2 * t) := by
    dsimp only [L2]; rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  have hL_len : L.length = 1 + 3 * D - 2 * t := by
    simp only [L, List.length_append, List.length_singleton, hNlen, hL1_len, hL2_len]; omega
  have hout_inj : ∀ {i₁ i₂ : ℕ} (h1 : i₁ < N.length) (h2 : i₂ < N.length) {z : V},
      z ∉ B1 → G.Adj N[i₁] z → G.Adj N[i₂] z → i₁ = i₂ := by
    intro i₁ i₂ h1 h2 z hzB ha1 ha2
    have hv1 : G.Adj v N[i₁] := (G.mem_neighborFinset _ _).mp ((hNmem _).mp (List.getElem_mem h1))
    have hv2 : G.Adj v N[i₂] := (G.mem_neighborFinset _ _).mp ((hNmem _).mp (List.getElem_mem h2))
    have hzv : z ≠ v := fun h => hzB (h ▸ Finset.mem_insert_self _ _)
    exact (List.Nodup.getElem_inj_iff hNnd).mp (common_outside_nbr_eq_of_no_c4 no4 hv1 hv2 hzv ha1 ha2)
  have hL1_nd : L1.Nodup :=
    List.Nodup.map (fun a b hab => Fin.ext (hout_inj (by omega) (by omega) (hout1B a) (hout1Adj a)
      (hab ▸ hout1Adj b))) (List.nodup_finRange _)
  have hL2_nd : L2.Nodup := by
    dsimp only [L2]; rw [List.nodup_flatMap]
    refine ⟨fun j _ => by simp [hout2ne j], ?_⟩
    refine (List.nodup_finRange (D - 2 * t)).pairwise_of_forall_ne fun a _ b _ hab z hza hzb => ?_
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
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy1; exact hout1B a hxB
    · obtain ⟨b, -, hxb⟩ := List.mem_flatMap.mp hy2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
      rcases hxb with rfl | rfl
      · exact hout2aB b hxB
      · exact hout2bB b hxB
  let e := m17EquivOfPrefix L hL_nd
  have hL_0 : L[0]'(by omega) = v := rfl
  have hL_N : ∀ (i : ℕ) (hi : i < D), L[i + 1]'(by omega) = N[i]'(by omega) := by
    intro i hi
    have hL_eq : L = v :: (N ++ (L1 ++ L2)) := by simp [L, List.append_assoc]
    simp only [hL_eq, List.getElem_cons_succ]; exact List.getElem_append_left (by omega)
  have hL_L1 : ∀ (i : ℕ) (hi : i < 2 * t), L[D + 1 + i]'(by omega) = out1 ⟨i, hi⟩ := by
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
    have hgen : ∀ (xs : List (Fin (D - 2 * t))) (k : ℕ) (hk : k < xs.length),
        (xs.flatMap fun a => [out2a a, out2b a])[2 * k]'(by
          rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, smul_eq_mul]; omega) =
          out2a xs[k] ∧
        (xs.flatMap fun a => [out2a a, out2b a])[2 * k + 1]'(by
          rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, smul_eq_mul]; omega) =
          out2b xs[k] := by
      intro xs; induction xs with
      | nil => intro k hk; simp at hk
      | cons hd tl ih =>
        intro k hk; cases k with
        | zero => simp
        | succ k' =>
          have hstep := ih k' (by simpa using hk)
          simpa [List.flatMap_cons, Nat.mul_succ, Nat.add_assoc] using hstep
    have hfr : (List.finRange (D - 2 * t))[j]'(by simp [hj]) = ⟨j, hj⟩ := Fin.ext (by simp)
    simpa [L2, hfr] using hgen (List.finRange (D - 2 * t)) j (by simp [hj])
  have hL_L2a : ∀ (j : ℕ) (hj : j < D - 2 * t),
      L[D + 1 + 2 * t + 2 * j]'(by omega) = out2a ⟨j, hj⟩ := by
    intro j hj
    have hpre : ([v] ++ N ++ L1).length = D + 1 + 2 * t := by simp [hNlen, hL1_len]; omega
    dsimp only [L]; rw [List.getElem_append_right (by omega)]
    convert (hL2_get j hj).1 using 2; omega
  have hL_L2b : ∀ (j : ℕ) (hj : j < D - 2 * t),
      L[D + 1 + 2 * t + 2 * j + 1]'(by omega) = out2b ⟨j, hj⟩ := by
    intro j hj
    have hpre : ([v] ++ N ++ L1).length = D + 1 + 2 * t := by simp [hNlen, hL1_len]; omega
    dsimp only [L]; rw [List.getElem_append_right (by omega)]
    convert (hL2_get j hj).2 using 2; omega
  refine ⟨t, e, htD, hbound, hmatched, ?_, ?_, ?_⟩
  · rw [m17EquivOfPrefix_lt L hL_nd (by omega)]; exact hL_0
  · intro p hp
    simp only [ddEdgesH1, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl | rfl⟩) <;>
      dsimp only <;> omega
  · intro p hp h1 h2
    simp only [ddEdgesH1, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl | rfl⟩)
    · rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1,
        m17EquivOfPrefix_lt L hL_nd (by omega) h2, hL_0, hL_N i hi]
      exact (G.mem_neighborFinset _ _).mp ((hNmem _).mp (List.getElem_mem (by omega)))
    · rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1,
        m17EquivOfPrefix_lt L hL_nd (by omega) h2, hL_N (2 * i) (by omega),
        hL_N (2 * i + 1) (by omega)]
      exact (hNadj (2 * i) (2 * i + 1) (by omega) (by omega) (by omega)).mpr ⟨i, hi, rfl, rfl⟩
    · rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1,
        m17EquivOfPrefix_lt L hL_nd (by omega) h2, hL_N i (by omega), hL_L1 i hi]
      exact hout1Adj ⟨i, hi⟩
    · rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1, m17EquivOfPrefix_lt L hL_nd (by omega) h2]
      dsimp only
      have hidx : L[2 * t + 1 + j]'(by omega) = N[2 * t + j]'(by omega) := by
        convert hL_N (2 * t + j) (by omega) using 2; omega
      rw [hidx, hL_L2a j hj]; exact hout2aAdj ⟨j, hj⟩
    · rw [m17EquivOfPrefix_lt L hL_nd (by omega) h1, m17EquivOfPrefix_lt L hL_nd (by omega) h2]
      dsimp only
      have hidx : L[2 * t + 1 + j]'(by omega) = N[2 * t + j]'(by omega) := by
        convert hL_N (2 * t + j) (by omega) using 2; omega
      rw [hidx, hL_L2b j hj]; exact hout2bAdj ⟨j, hj⟩

end MarkstromHelpers

/-! ### Kernel-verified finite permutation normalizers and spec-table memberships -/

section Normalizers

def swap2 (a b x : ℕ) : ℕ :=
  if x == a then b else if x == b then a else x

def permSuffix (start n : ℕ) (front : List ℕ) (x : ℕ) : ℕ :=
  if start ≤ x then
    let rest := ((List.range (n - start)).map (start + ·)).filter (fun y => !front.contains y)
    (front ++ rest).getD (x - start) x
  else x

def listNoDupB : List ℕ → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNoDupB xs

theorem listNoDupB_spec {l : List ℕ} (h : listNoDupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [listNoDupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨fun hx => by rw [List.contains_iff_mem.mpr hx] at h; exact Bool.false_ne_true h.1.symm, ih h.2⟩

def isPermOn (n : ℕ) (f : ℕ → ℕ) : Bool :=
  let img := (List.range n).map f
  img.all (fun y => decide (y < n)) && listNoDupB img

def mapsEdges (f : ℕ → ℕ) (dst src : List (ℕ × ℕ)) : Bool :=
  dst.all fun p => src.contains (f p.1, f p.2) || src.contains (f p.2, f p.1)

theorem isPermOn_spec {n : ℕ} {f : ℕ → ℕ} (h : isPermOn n f = true) :
    (∀ a < n, f a < n) ∧ (∀ a < n, ∀ b < n, f a = f b → a = b) := by
  simp only [isPermOn, Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range,
    decide_eq_true_eq] at h
  refine ⟨fun a ha => h.1 (f a) ⟨a, ha, rfl⟩, fun a ha b hb hfab => ?_⟩
  have hnd : ((List.range n).map f).Nodup := listNoDupB_spec h.2
  have hinj := (List.nodup_map_iff_inj_on List.nodup_range).mp hnd
  exact hinj a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) hfab

theorem mapsEdges_spec {f : ℕ → ℕ} {dst src : List (ℕ × ℕ)} (h : mapsEdges f dst src = true) :
    ∀ p ∈ dst, (f p.1, f p.2) ∈ src ∨ (f p.2, f p.1) ∈ src := by
  simp only [mapsEdges, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  exact h

/-- Reindex a graph bijection along a kernel-verified permutation `f` mapping `dst` edges/non-edges
into `src` edges/non-edges. -/
theorem false_of_reindex {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} {ex : List (ℕ × ℕ)} {Edst NonEdst Esrc NonEsrc : List (ℕ × ℕ)}
    (e : Fin n ≃ V) (f : ℕ → ℕ)
    (hperm : isPermOn n f = true)
    (hmapE : mapsEdges f Edst Esrc = true)
    (hmapN : mapsEdges f NonEdst NonEsrc = true)
    (hdeg : ∀ i : Fin n, G.degree (e ⟨f i.1, (isPermOn_spec hperm).1 i.1 i.2⟩) = degOf ex i)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) (no16 : ¬HasCycleOfLength G 16)
    (hEdst_r : ∀ p ∈ Edst, p.1 < n ∧ p.2 < n)
    (hNdst_r : ∀ p ∈ NonEdst, p.1 < n ∧ p.2 < n)
    (hEsrc : ∀ p ∈ Esrc, ∀ (h1 : p.1 < n) (h2 : p.2 < n), G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩))
    (hNsrc : ∀ p ∈ NonEsrc, ∀ (h1 : p.1 < n) (h2 : p.2 < n), ¬G.Adj (e ⟨p.1, h1⟩) (e ⟨p.2, h2⟩))
    (href : RefutedDD16 n ex (ddInit n Edst NonEdst)) : False := by
  obtain ⟨hlt, hinj⟩ := isPermOn_spec hperm
  let e' := reindexEquiv e f hlt hinj
  refine false_of_dd16Init e' hdeg no4 no8 no16 hEdst_r hNdst_r ?_ ?_ href
  · intro p hp h1 h2
    rcases mapsEdges_spec hmapE p hp with hm | hm
    · exact hEsrc (f p.1, f p.2) hm (hlt p.1 h1) (hlt p.2 h2)
    · exact (hEsrc (f p.2, f p.1) hm (hlt p.2 h2) (hlt p.1 h1)).symm
  · intro p hp h1 h2
    rcases mapsEdges_spec hmapN p hp with hm | hm
    · exact hNsrc (f p.1, f p.2) hm (hlt p.1 h1) (hlt p.2 h2)
    · exact fun hadj => hNsrc (f p.2, f p.1) hm (hlt p.2 h2) (hlt p.1 h1) hadj.symm


theorem m17_ddMEdgesH3_len : ∀ eM ∈ ([0, 1, 2, 3] : List ℕ), (ddMEdgesH3 eM).length = eM := by
  decide +kernel

theorem m17_ddMEdgesH3_nodup : ∀ eM ∈ ([0, 1, 2, 3] : List ℕ), (ddMEdgesH3 eM).Nodup := by
  decide +kernel

theorem m17_ddMEdgesH3_bounds : ∀ eM ∈ ([0, 1, 2, 3] : List ℕ),
    ∀ p ∈ ddMEdgesH3 eM, p.1 < 3 ∧ p.2 < 3 ∧ p.1 < p.2 := by decide +kernel

theorem m17_ddMEdgesH3_deg_count : ∀ eM ∈ ([0, 1, 2, 3] : List ℕ),
    ∀ i ∈ ([0, 1, 2] : List ℕ),
      ((ddMEdgesH3 eM).filter fun p => decide (p.1 = i ∨ p.2 = i)).length =
        if i = 0 then (if 1 ≤ eM then 1 else 0) + (if 2 ≤ eM then 1 else 0)
        else if i = 1 then (if 1 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0)
        else (if 2 ≤ eM then 1 else 0) + (if 3 ≤ eM then 1 else 0) := by decide +kernel

theorem m17_ddMEdgesH3_mem_iff : ∀ eM ∈ ([0, 1, 2, 3] : List ℕ),
    ∀ p ∈ ddMEdgesH3 eM, (1 ≤ eM ∧ p = (0, 1)) ∨ (2 ≤ eM ∧ p = (0, 2)) ∨ (3 ≤ eM ∧ p = (1, 2)) := by
  decide +kernel

theorem degOf_pair_eval {u0 D0 u1 D1 i : ℕ} (h01 : u0 ≠ u1) :
    degOf [(u0, D0), (u1, D1)] i = if i = u0 then D0 else if i = u1 then D1 else 3 := by
  by_cases hi0 : i = u0
  · subst hi0; simp [degOf]
  · by_cases hi1 : i = u1
    · subst hi1; simp [degOf, hi0]
    · simp [degOf, hi0, hi1]

theorem degOf_one_eval {D i : ℕ} :
    degOf [(0, D)] i = if i = 0 then D else 3 := by
  cases i <;> rfl

theorem degOf_three_eval {D0 D1 D2 i : ℕ} :
    degOf [(0, D0), (1, D1), (2, D2)] i =
      if i = 0 then D0 else if i = 1 then D1 else if i = 2 then D2 else 3 := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

theorem degOf_h4_eval {pos5 i : ℕ} :
    degOf (m17ExH4 pos5) i =
      if i = 0 then (if pos5 == 0 then 5 else 4)
      else if i = 1 then (if pos5 == 1 then 5 else 4)
      else if i = 2 then 4
      else if i = 3 then (if pos5 == 3 then 5 else 4)
      else 3 := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

end Normalizers

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Markstrom17
