import MathProofs.Sheehan.Multigraph

/-!
# Berman's Theorem 5 and Thomason's 4-Regular Parity Theorems

This module proves Berman's spanning-tree partition parity theorem (1978, presented via
Cameron–Edmonds 1999, Theorem 5) and deduces Andrew Thomason's four parity corollaries
(1978, Theorem 2.1; Cameron–Edmonds Corollaries 5.1–5.4) for all finite loopless 4-regular
multigraphs:

- `berman_even_spanningTree_decomps`: For any finite loopless multigraph `G`, target degree
  function `h : V → ℕ`, and vertex `w` with `h w = 1`, the number of spanning trees `H` of `G`
  with complement spanning tree `Hᶜ` and degree profile `G.deg H = h` is even.
- `thomason_even_diff` (Cor. 5.1): For any two distinct edges `e₁, e₂` of a finite loopless
  4-regular multigraph `G`, the number of unordered Hamilton decompositions placing `e₁` and `e₂`
  in different cycles is even.
- `thomason_even_vertexSplit` (Cor. 5.2): For `3 ≤ |V|` and any vertex `v` with incident edges
  `e₁, e₂, e₃, e₄`, the number of unordered Hamilton decompositions pairing `{e₁, e₂}` against
  `{e₃, e₄}` is even.
- `thomason_even_total` (Cor. 5.3): For `3 ≤ |V|`, the total number of unordered Hamilton
  decompositions of a finite loopless 4-regular multigraph is even.
- `thomason_even_same` (Cor. 5.4): For `3 ≤ |V|` and any two distinct edges `e₁, e₂`, the number
  of unordered Hamilton decompositions placing `e₁` and `e₂` in the same cycle is even.
-/

open Finset
open scoped Classical

namespace Sheehan

/-! ### Fixed-point-free involution parity -/

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hn, card_empty]; exact ⟨0, rfl⟩
    · let y := f x
      have hy : y ∈ S := hmem x hx
      have hxy : y ≠ x := hne x hx
      let S' := (S.erase x).erase y
      have hy' : y ∈ S.erase x := mem_erase.mpr ⟨hxy, hy⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase x).card := card_erase_add_one hy'
        have h2 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
        omega
      have hlt : S'.card < n := by omega
      have hsub : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have hmem' : ∀ z ∈ S', f z ∈ S' := by
        intro z hz
        have hzy : z ≠ y := (mem_erase.mp hz).1
        have hzx : z ≠ x := (mem_erase.mp (mem_of_mem_erase hz)).1
        have hzS : z ∈ S := hsub hz
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem z hzS⟩⟩
        · intro hfy
          have := congrArg f hfy
          rw [hinv z hzS, hinv x hx] at this
          exact hzx this
        · intro hfx
          have := congrArg f hfx
          rw [hinv z hzS] at this
          exact hzy this
      have hev' : Even S'.card :=
        ih S'.card hlt S' hmem' (fun z hz => hinv z (hsub hz)) (fun z hz => hne z (hsub hz)) rfl
      rw [← hn, ← hcard']
      exact hev'.add even_two

/-- Double-counting parity: if every element of `A` has fiber size `1`, every element of `S \ A`
has even fiber size, and the total fiber sum over `S` is even, then `A.card` is even. -/
lemma even_card_of_even_fibers {α : Type*} [DecidableEq α] {S A : Finset α}
    (hAS : A ⊆ S) (c : α → ℕ)
    (h1 : ∀ x ∈ A, c x = 1)
    (heven_rest : ∀ x ∈ S \ A, Even (c x))
    (heven_total : Even (∑ x ∈ S, c x)) : Even A.card := by
  have hsplit : ∑ x ∈ S, c x = (∑ x ∈ A, c x) + ∑ x ∈ S \ A, c x := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hAS]
  have hA : ∑ x ∈ A, c x = A.card := by
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
  have hrest_gen : ∀ t : Finset α, (∀ x ∈ t, Even (c x)) → Even (∑ x ∈ t, c x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro hall
      rw [sum_insert ha]
      exact (hall a (mem_insert_self a t)).add (ih fun x hx => hall x (mem_insert_of_mem hx))
  have hrest : Even (∑ x ∈ S \ A, c x) := hrest_gen (S \ A) heven_rest
  rw [hsplit, hA] at heven_total
  rcases heven_total with ⟨m, hm⟩
  rcases hrest with ⟨r, hr⟩
  refine ⟨m - r, ?_⟩
  omega

namespace Multigraph

section Berman

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] [Fintype E] in
lemma mem_fundCycle_iff_isSpanningTree_swap (G : Multigraph V E) {S : Finset E}
    {f e : E} (hf : f ∉ S) (he : e ∈ S) :
    e ∈ G.fundCycle S f ↔ G.IsSpanningTree (insert f (S.erase e)) := by
  have hne : e ≠ f := fun h => hf (h ▸ he)
  have herase : (insert f S).erase e = insert f (S.erase e) := by
    ext g
    simp only [mem_erase, mem_insert]
    constructor
    · rintro ⟨hg1, rfl | hg2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hg1, hg2⟩
    · rintro (rfl | ⟨hg1, hg2⟩)
      · exact ⟨hne.symm, Or.inl rfl⟩
      · exact ⟨hg1, Or.inr hg2⟩
  unfold fundCycle
  simp only [mem_filter, mem_insert, he, or_true, true_and, herase]

/-- `T` is a spanning tree of `G` restricted to `V \ {w}` (with `w` isolated). -/
def IsTreeMinusW (G : Multigraph V E) (w : V) (T : Finset E) : Prop :=
  (∀ e ∈ T, w ∉ G.ends e) ∧
  (∀ a b : V, a ≠ w → b ≠ w → (G.toSimpleGraph T).Reachable a b) ∧
  T.card + 2 = Fintype.card V

omit [Fintype E] in
/-- Deleting the unique incident edge at a leaf `w` of a spanning tree yields a spanning tree on
`V \ {w}`. -/
lemma IsSpanningTree.erase_leaf_isTreeMinusW {G : Multigraph V E} {H : Finset E}
    (hH : G.IsSpanningTree H) {w : V} (hw : G.deg H w = 1) {e : E}
    (he : e ∈ H) (hwe : w ∈ G.ends e) :
    G.IsTreeMinusW w (H.erase e) := by
  have hdeg0 : G.deg (H.erase e) w = 0 := by
    have := G.deg_erase_mem_eq he hwe
    omega
  have hno_w : ∀ e' ∈ H.erase e, w ∉ G.ends e' := (G.deg_eq_zero_iff).mp hdeg0
  have hcard : (H.erase e).card + 2 = Fintype.card V := by
    have h1 := card_erase_add_one he
    have h2 := hH.2
    omega
  refine ⟨hno_w, ?_, hcard⟩
  intro a b haw hbw
  obtain ⟨p, hp⟩ := (hH.1 a b).exists_isPath
  have hnot_w : w ∉ p.support := by
    intro hmem
    obtain ⟨P, hPS, _, hPdeg⟩ := hH.walk_edges_deg p hp
    have hPw : G.deg P w = 2 := by
      have hab : a ≠ b := by
        intro h; subst h
        have hnil : p = .nil := by
          cases p with
          | nil => rfl
          | cons _ r =>
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact absurd r.end_mem_support hnd.1
        subst hnil
        simp at hmem
        exact haw hmem.symm
      rw [hPdeg w]
      simp [hab, haw.symm, hbw.symm, hmem]
    have hle := G.deg_mono hPS w
    omega
  have hwalk : ∀ {x y : V} (q : (G.toSimpleGraph H).Walk x y),
      w ∉ q.support → (G.toSimpleGraph (H.erase e)).Reachable x y := by
    intro x y q
    induction q with
    | nil => intro _; exact .refl _
    | @cons u v z huv r ih =>
      intro hnw
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnw
      obtain ⟨e', he'H, he'end⟩ := (G.adj_toSimpleGraph_iff H u v).mp huv
      have he'ne : e' ≠ e := by
        intro heq; subst heq
        rw [he'end, Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact hnw.1 rfl
        · exact hnw.2 r.start_mem_support
      have hstep : (G.toSimpleGraph (H.erase e)).Reachable u v :=
        SimpleGraph.Adj.reachable ⟨e', mem_erase.mpr ⟨he'ne, he'H⟩, he'end⟩
      exact hstep.trans (ih hnw.2)
  exact hwalk p hnot_w

omit [Fintype E] in
/-- Adding an edge incident to `w` to a spanning tree on `V \ {w}` yields a spanning tree on `V`. -/
lemma IsTreeMinusW.insert_isSpanningTree {G : Multigraph V E} {w : V} {T : Finset E}
    (hT : G.IsTreeMinusW w T) {e : E} (hwe : w ∈ G.ends e) :
    G.IsSpanningTree (insert e T) := by
  have : Nonempty V := ⟨w⟩
  have heT : e ∉ T := fun hm => hT.1 e hm hwe
  let x := G.other e w hwe
  have hxw : x ≠ w := G.other_ne e w hwe
  have hwx_reach : (G.toSimpleGraph (insert e T)).Reachable w x :=
    SimpleGraph.Adj.reachable ⟨e, mem_insert_self e T, G.ends_eq_mk_other e w hwe⟩
  have hconn : (G.toSimpleGraph (insert e T)).Connected := by
    refine ⟨fun a b => ?_⟩
    have hreach_x : ∀ u : V, (G.toSimpleGraph (insert e T)).Reachable u x := by
      intro u
      by_cases huw : u = w
      · subst huw; exact hwx_reach
      · exact G.reachable_mono (subset_insert e T) (hT.2.1 u x huw hxw)
    exact (hreach_x a).trans (hreach_x b).symm
  refine ⟨hconn, ?_⟩
  rw [card_insert_of_notMem heT]
  have := hT.2.2
  omega

/-- Restriction of a multigraph `G` to `V \ {w}` (given a fallback vertex `v₀ ≠ w` for total
endpoint mapping). -/
def deleteVertex (G : Multigraph V E) (w : V) (v₀ : {v : V // v ≠ w}) :
    Multigraph {v : V // v ≠ w} {e : E // w ∉ G.ends e} where
  ends e := (G.ends e.1).map (fun v => if hv : v ≠ w then ⟨v, hv⟩ else v₀)
  loopless e := by
    rcases G.exists_ends_pair e.1 with ⟨a, b, hab, hend⟩
    have haw : a ≠ w := fun h => e.2 (by rw [hend, h]; simp)
    have hbw : b ≠ w := fun h => e.2 (by rw [hend, h]; simp)
    rw [hend]
    change ¬ (s(if hv : a ≠ w then ⟨a, hv⟩ else v₀, if hv : b ≠ w then ⟨b, hv⟩ else v₀)).IsDiag
    rw [Sym2.mk_isDiag_iff]
    simp [haw, hbw, hab]

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma mem_ends_deleteVertex_iff (G : Multigraph V E) (w : V) (v₀ : {v : V // v ≠ w})
    (e : {e : E // w ∉ G.ends e}) (x : {v : V // v ≠ w}) :
    x ∈ (G.deleteVertex w v₀).ends e ↔ x.1 ∈ G.ends e.1 := by
  rcases G.exists_ends_pair e.1 with ⟨a, b, _, hend⟩
  have haw : a ≠ w := fun h => e.2 (by rw [hend, h]; simp)
  have hbw : b ≠ w := fun h => e.2 (by rw [hend, h]; simp)
  change x ∈ (G.ends e.1).map _ ↔ _
  rw [hend]
  change x ∈ s(if hv : a ≠ w then ⟨a, hv⟩ else v₀, if hv : b ≠ w then ⟨b, hv⟩ else v₀) ↔
    x.1 ∈ s(a, b)
  rw [Sym2.mem_iff, Sym2.mem_iff]
  simp [haw, hbw, Subtype.ext_iff]

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma ends_deleteVertex_eq_iff (G : Multigraph V E) (w : V) (v₀ : {v : V // v ≠ w})
    (e : {e : E // w ∉ G.ends e}) (x y : {v : V // v ≠ w}) :
    (G.deleteVertex w v₀).ends e = s(x, y) ↔ G.ends e.1 = s(x.1, y.1) := by
  rcases G.exists_ends_pair e.1 with ⟨a, b, _, hend⟩
  have haw : a ≠ w := fun h => e.2 (by rw [hend, h]; simp)
  have hbw : b ≠ w := fun h => e.2 (by rw [hend, h]; simp)
  change (G.ends e.1).map _ = s(x, y) ↔ _
  rw [hend]
  change s(if hv : a ≠ w then ⟨a, hv⟩ else v₀, if hv : b ≠ w then ⟨b, hv⟩ else v₀) = s(x, y) ↔
    s(a, b) = s(x.1, y.1)
  simp [haw, hbw, Subtype.ext_iff]

omit [Fintype E] [DecidableEq E] in
/-- Equivalence between `IsTreeMinusW` in `G` and `IsSpanningTree` in `G.deleteVertex w v₀`. -/
lemma isSpanningTree_deleteVertex_iff (G : Multigraph V E) (w : V) (v₀ : {v : V // v ≠ w})
    (S : Finset {e : E // w ∉ G.ends e}) :
    (G.deleteVertex w v₀).IsSpanningTree S ↔
      G.IsTreeMinusW w (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  have : Nonempty {v : V // v ≠ w} := ⟨v₀⟩
  have hcardV : Fintype.card {v : V // v ≠ w} + 1 = Fintype.card V := by
    have h1 := Fintype.card_subtype_compl (fun v : V => v = w)
    have h2 : Fintype.card {v : V // v = w} = 1 := Fintype.card_subtype_eq w
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
    change Fintype.card {v : V // ¬ v = w} + 1 = Fintype.card V
    omega
  have hreach_iff : ∀ x y : {v : V // v ≠ w},
      ((G.deleteVertex w v₀).toSimpleGraph S).Reachable x y ↔
        (G.toSimpleGraph (S.map ⟨Subtype.val, Subtype.val_injective⟩)).Reachable x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact .refl _
      | @cons a b c hab _ ih =>
        obtain ⟨e, heS, heend⟩ := ((G.deleteVertex w v₀).adj_toSimpleGraph_iff S a b).mp hab
        have hstep : (G.toSimpleGraph (S.map ⟨Subtype.val, Subtype.val_injective⟩)).Reachable a.1 b.1 :=
          SimpleGraph.Adj.reachable ⟨e.1, mem_map.mpr ⟨e, heS, rfl⟩,
            (G.ends_deleteVertex_eq_iff w v₀ e a b).mp heend⟩
        exact hstep.trans ih
    · intro hr
      rcases hr with ⟨p⟩
      have hlift : ∀ {u v : V} (q : (G.toSimpleGraph (S.map ⟨Subtype.val, Subtype.val_injective⟩)).Walk u v)
          (hu : u ≠ w) (hv : v ≠ w),
          ((G.deleteVertex w v₀).toSimpleGraph S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v q
        induction q with
        | nil => intro hu hv; exact .refl _
        | @cons a b c hab r ih =>
          intro ha hc
          obtain ⟨e₀, he₀M, he₀end⟩ := (G.adj_toSimpleGraph_iff _ a b).mp hab
          rcases mem_map.mp he₀M with ⟨e, heS, rfl⟩
          change G.ends e.1 = s(a, b) at he₀end
          have hb : b ≠ w := fun h => e.2 (by rw [he₀end, h]; simp)
          have hstep : ((G.deleteVertex w v₀).toSimpleGraph S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
            SimpleGraph.Adj.reachable ⟨e, heS,
              (G.ends_deleteVertex_eq_iff w v₀ e ⟨a, ha⟩ ⟨b, hb⟩).mpr he₀end⟩
          exact hstep.trans (ih hb hc)
      exact hlift p x.2 y.2
  constructor
  · rintro ⟨hconn, hcard⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases mem_map.mp he with ⟨e', _, rfl⟩
      exact e'.2
    · intro a b haw hbw
      exact (hreach_iff ⟨a, haw⟩ ⟨b, hbw⟩).mp (hconn ⟨a, haw⟩ ⟨b, hbw⟩)
    · rw [card_map]
      omega
  · rintro ⟨_, hreach, hcard⟩
    refine ⟨⟨fun x y => (hreach_iff x y).mpr (hreach x.1 y.1 x.2 y.2)⟩, ?_⟩
    rw [card_map] at hcard
    omega

/-- For any edge subset `H` avoiding `w` and any vertex `s ≠ w`, the number of edges `e₁ ∈ H`
incident to `s` whose deletion leaves a spanning tree on `V \ {w}` is even (`0` or `2`). -/
lemma even_card_cycle_inc_edges (G : Multigraph V E) (w s : V) (hsw : s ≠ w) (H : Finset E)
    (hno_w : ∀ e ∈ H, w ∉ G.ends e) :
    Even (H.filter fun e₁ => s ∈ G.ends e₁ ∧ G.IsTreeMinusW w (H.erase e₁)).card := by
  set F := H.filter fun e₁ => s ∈ G.ends e₁ ∧ G.IsTreeMinusW w (H.erase e₁)
  rcases F.eq_empty_or_nonempty with hEmpty | ⟨e₀, he₀F⟩
  · rw [hEmpty, card_empty]; exact ⟨0, rfl⟩
  · have he₀H : e₀ ∈ H := (mem_filter.mp he₀F).1
    have hse₀ : s ∈ G.ends e₀ := (mem_filter.mp he₀F).2.1
    have hT₀ : G.IsTreeMinusW w (H.erase e₀) := (mem_filter.mp he₀F).2.2
    let v₀ : {v : V // v ≠ w} := ⟨s, hsw⟩
    let Gw := G.deleteVertex w v₀
    let H' : Finset {e : E // w ∉ G.ends e} := univ.filter fun e => e.1 ∈ H
    let e₀' : {e : E // w ∉ G.ends e} := ⟨e₀, hno_w e₀ he₀H⟩
    have he₀'H : e₀' ∈ H' := by simp [H', e₀', he₀H]
    let T' : Finset {e : E // w ∉ G.ends e} := H'.erase e₀'
    have hT'map : T'.map ⟨Subtype.val, Subtype.val_injective⟩ = H.erase e₀ := by
      ext e
      simp only [mem_map, T', H', mem_erase, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨hne, hxH⟩, rfl⟩
        exact ⟨fun h => hne (Subtype.ext h), hxH⟩
      · rintro ⟨hne, heH⟩
        exact ⟨⟨e, hno_w e heH⟩, ⟨fun h => hne (congrArg Subtype.val h), heH⟩, rfl⟩
    have hT'_tree : Gw.IsSpanningTree T' :=
      (G.isSpanningTree_deleteVertex_iff w v₀ T').mpr (hT'map ▸ hT₀)
    have he₀'_notT : e₀' ∉ T' := notMem_erase e₀' H'
    have hF_card : F.card = Gw.deg (Gw.fundCycle T' e₀') v₀ := by
      unfold deg incEdges
      refine Finset.card_bij
        (fun e₁ he₁ => (⟨e₁, hno_w e₁ (mem_filter.mp he₁).1⟩ : {e : E // w ∉ G.ends e}))
        ?_ ?_ ?_
      · intro e₁ he₁
        have he₁H : e₁ ∈ H := (mem_filter.mp he₁).1
        have hse₁ : s ∈ G.ends e₁ := (mem_filter.mp he₁).2.1
        have hTe₁ : G.IsTreeMinusW w (H.erase e₁) := (mem_filter.mp he₁).2.2
        let e₁' : {e : E // w ∉ G.ends e} := ⟨e₁, hno_w e₁ he₁H⟩
        refine mem_filter.mpr ⟨?_, (G.mem_ends_deleteVertex_iff w v₀ e₁' v₀).mpr hse₁⟩
        show e₁' ∈ Gw.fundCycle T' e₀'
        by_cases hEq : e₁' = e₀'
        · rw [hEq]; exact Gw.mem_fundCycle_self hT'_tree he₀'_notT
        · have he₁'T : e₁' ∈ T' := mem_erase.mpr ⟨hEq, by simp [H', e₁', he₁H]⟩
          rw [Gw.mem_fundCycle_iff_isSpanningTree_swap he₀'_notT he₁'T]
          have hswap_map : (insert e₀' (T'.erase e₁')).map ⟨Subtype.val, Subtype.val_injective⟩ =
              H.erase e₁ := by
            ext e
            simp only [mem_map, mem_insert, mem_erase, T', H', mem_filter, mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨⟨x, _⟩, h1 | ⟨hne1, _, hxH⟩, rfl⟩
              · have hx0 : x = e₀ := congrArg Subtype.val h1
                subst hx0
                exact ⟨fun h => hEq (Subtype.ext h.symm), he₀H⟩
              · exact ⟨fun h => hne1 (Subtype.ext h), hxH⟩
            · rintro ⟨hne1, heH⟩
              by_cases h0 : e = e₀
              · subst h0
                exact ⟨e₀', Or.inl rfl, rfl⟩
              · exact ⟨⟨e, hno_w e heH⟩,
                  Or.inr ⟨fun h => hne1 (congrArg Subtype.val h),
                    fun h => h0 (congrArg Subtype.val h), heH⟩, rfl⟩
          exact (G.isSpanningTree_deleteVertex_iff w v₀ _).mpr (hswap_map ▸ hTe₁)
      · intro a _ b _ h
        exact congrArg Subtype.val h
      · intro e₁' he₁'
        rcases mem_filter.mp he₁' with ⟨hfc, hv₀⟩
        have hsub := Gw.fundCycle_subset T' e₀' hfc
        have he₁'H : e₁'.1 ∈ H := by
          rcases mem_insert.mp hsub with rfl | hm
          · exact he₀H
          · exact (mem_filter.mp (mem_of_mem_erase hm)).2
        have hse₁ : s ∈ G.ends e₁'.1 := (G.mem_ends_deleteVertex_iff w v₀ e₁' v₀).mp hv₀
        have hTe₁ : G.IsTreeMinusW w (H.erase e₁'.1) := by
          by_cases hEq : e₁' = e₀'
          · rw [hEq]; exact hT₀
          · have he₁'T : e₁' ∈ T' := by
              rcases mem_insert.mp hsub with rfl | hm
              · exact absurd rfl hEq
              · exact hm
            have hst := (Gw.mem_fundCycle_iff_isSpanningTree_swap he₀'_notT he₁'T).mp hfc
            have hswap_map : (insert e₀' (T'.erase e₁')).map ⟨Subtype.val, Subtype.val_injective⟩ =
                H.erase e₁'.1 := by
              ext e
              simp only [mem_map, mem_insert, mem_erase, T', H', mem_filter, mem_univ, true_and,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨⟨x, _⟩, h1 | ⟨hne1, _, hxH⟩, rfl⟩
                · have hx0 : x = e₀ := congrArg Subtype.val h1
                  subst hx0
                  exact ⟨fun h => hEq (Subtype.ext h.symm), he₀H⟩
                · exact ⟨fun h => hne1 (Subtype.ext h), hxH⟩
              · rintro ⟨hne1, heH⟩
                by_cases h0 : e = e₀
                · subst h0
                  exact ⟨e₀', Or.inl rfl, rfl⟩
                · exact ⟨⟨e, hno_w e heH⟩,
                    Or.inr ⟨fun h => hne1 (congrArg Subtype.val h),
                      fun h => h0 (congrArg Subtype.val h), heH⟩, rfl⟩
            exact hswap_map ▸ (G.isSpanningTree_deleteVertex_iff w v₀ _).mp hst
        exact ⟨e₁'.1, mem_filter.mpr ⟨he₁'H, hse₁, hTe₁⟩, Subtype.ext rfl⟩
    rw [hF_card]
    have hv₀_mem : v₀ ∈ Gw.ends e₀' := (G.mem_ends_deleteVertex_iff w v₀ e₀' v₀).mpr hse₀
    have hdeg2 : Gw.deg (Gw.fundCycle T' e₀') v₀ = 2 :=
      (Gw.fundCycle_deg_endpoints hT'_tree he₀'_notT (Gw.ends_eq_mk_other e₀' v₀ hv₀_mem)).1
    rw [hdeg2]
    exact even_two

/-- Unified Berman exchange state-edge triple `(H, s, e₁)`. -/
def IsBermanTriple (G : Multigraph V E) (h : V → ℕ) (w : V)
    (H : Finset E) (s : V) (e₁ : E) : Prop :=
  G.IsSpanningTree Hᶜ ∧
  e₁ ∈ H ∧
  s ∈ G.ends e₁ ∧
  G.IsTreeMinusW w (H.erase e₁) ∧
  ∀ v : V, G.deg H v + (if v = w then 1 else 0) = h v + (if v = s then 1 else 0)

/-- The canonical spanning-tree exchange map on Berman triples. -/
noncomputable def bermanStep (G : Multigraph V E) (h : V → ℕ) (w : V)
    (t : Finset E × V × E) : Finset E × V × E :=
  if ht : G.IsBermanTriple h w t.1 t.2.1 t.2.2 then
    let x := G.other t.2.2 t.2.1 ht.2.2.1
    have hx : x ∈ G.ends t.2.2 := G.other_mem t.2.2 t.2.1 ht.2.2.1
    have he₁_not : t.2.2 ∉ t.1ᶜ := by simpa using ht.2.1
    have huniq := G.fundCycle_existsUnique_other_inc ht.1 he₁_not hx
    let e₂ := Classical.choose huniq
    have he₂_spec : e₂ ∈ (G.fundCycle t.1ᶜ t.2.2).erase t.2.2 ∧ x ∈ G.ends e₂ :=
      (Classical.choose_spec huniq).1
    let s' := G.other e₂ x he₂_spec.2
    (insert e₂ (t.1.erase t.2.2), s', e₂)
  else
    t

lemma bermanStep_spec (G : Multigraph V E) (h : V → ℕ) (w : V)
    {H : Finset E} {s : V} {e₁ : E} (ht : G.IsBermanTriple h w H s e₁) :
    let t' := G.bermanStep h w (H, s, e₁)
    G.IsBermanTriple h w t'.1 t'.2.1 t'.2.2 ∧
    G.bermanStep h w t' = (H, s, e₁) ∧
    t' ≠ (H, s, e₁) := by
  let x := G.other e₁ s ht.2.2.1
  have hx : x ∈ G.ends e₁ := G.other_mem e₁ s ht.2.2.1
  have he₁_not : e₁ ∉ Hᶜ := by simpa using ht.2.1
  have huniq : ∃! e : E, e ∈ (G.fundCycle Hᶜ e₁).erase e₁ ∧ x ∈ G.ends e :=
    G.fundCycle_existsUnique_other_inc ht.1 he₁_not hx
  let e₂ := Classical.choose huniq
  have he₂_all := Classical.choose_spec huniq
  have he₂_mem_er : e₂ ∈ (G.fundCycle Hᶜ e₁).erase e₁ := he₂_all.1.1
  have hx₂ : x ∈ G.ends e₂ := he₂_all.1.2
  have he₂_ne : e₂ ≠ e₁ := (mem_erase.mp he₂_mem_er).1
  have he₂_fc : e₂ ∈ G.fundCycle Hᶜ e₁ := mem_of_mem_erase he₂_mem_er
  have he₂_Hc : e₂ ∈ Hᶜ := by
    have hsub := G.fundCycle_subset Hᶜ e₁ he₂_fc
    rcases mem_insert.mp hsub with hEq | hm
    · exact absurd hEq he₂_ne
    · exact hm
  have he₂_notH : e₂ ∉ H := by simpa using he₂_Hc
  have he₂_notHer : e₂ ∉ H.erase e₁ := fun hm => he₂_notH (mem_of_mem_erase hm)
  let s' := G.other e₂ x hx₂
  let H' := insert e₂ (H.erase e₁)
  have ht'_eq : G.bermanStep h w (H, s, e₁) = (H', s', e₂) := by
    unfold bermanStep
    simp only [ht, ↓reduceDIte]
    rfl
  have hH'c : H'ᶜ = insert e₁ (Hᶜ.erase e₂) := by
    ext e
    simp only [H', mem_compl, mem_insert, mem_erase, not_or, not_and_or, not_not]
    by_cases h1 : e = e₁
    · subst h1; simp [he₂_ne.symm]
    · by_cases h2 : e = e₂
      · subst h2; simp [he₂_ne]
      · simp [h1, h2]
  have hH'c_tree : G.IsSpanningTree H'ᶜ := by
    rw [hH'c]
    exact (G.mem_fundCycle_iff_isSpanningTree_swap he₁_not he₂_Hc).mp he₂_fc
  have hH'er : H'.erase e₂ = H.erase e₁ := erase_insert he₂_notHer
  have hdeg' : ∀ v : V, G.deg H' v + (if v = w then 1 else 0) = h v + (if v = s' then 1 else 0) := by
    intro v
    have h1 := G.deg_insert_of_notMem he₂_notHer v
    have h2 := G.deg_erase_of_mem ht.2.1 v
    have h3 := ht.2.2.2.2 v
    have he₁_ends : G.ends e₁ = s(s, x) := G.ends_eq_mk_other e₁ s ht.2.2.1
    have hsx : s ≠ x := (G.other_ne e₁ s ht.2.2.1).symm
    have he₂_ends : G.ends e₂ = s(x, s') := G.ends_eq_mk_other e₂ x hx₂
    have hxs' : x ≠ s' := (G.other_ne e₂ x hx₂).symm
    have hi1 : (if v ∈ G.ends e₁ then 1 else 0) =
        (if v = s then 1 else 0) + (if v = x then 1 else 0) := by
      simp only [he₁_ends, Sym2.mem_iff]
      by_cases hvs : v = s <;> by_cases hvx : v = x <;> simp [hvs, hvx, hsx, hsx.symm]
    have hi2 : (if v ∈ G.ends e₂ then 1 else 0) =
        (if v = x then 1 else 0) + (if v = s' then 1 else 0) := by
      simp only [he₂_ends, Sym2.mem_iff]
      by_cases hvx : v = x <;> by_cases hvs' : v = s' <;> simp [hvx, hvs', hxs', hxs'.symm]
    change G.deg (insert e₂ (H.erase e₁)) v + _ = _
    omega
  have ht' : G.IsBermanTriple h w H' s' e₂ :=
    ⟨hH'c_tree, mem_insert_self e₂ _, G.other_mem e₂ x hx₂, hH'er ▸ ht.2.2.2.1, hdeg'⟩
  have hstep2 : G.bermanStep h w (H', s', e₂) = (H, s, e₁) := by
    unfold bermanStep
    simp only [ht', ↓reduceDIte]
    let x' := G.other e₂ s' ht'.2.2.1
    have hx'eq : x' = x := G.other_other e₂ x hx₂
    have he₂_not' : e₂ ∉ H'ᶜ := by simpa using ht'.2.1
    have hfc_eq : G.fundCycle H'ᶜ e₂ = G.fundCycle Hᶜ e₁ := by
      rw [hH'c]
      exact G.fundCycle_swap_eq he₂_Hc
    have huniq' : ∃! e : E, e ∈ (G.fundCycle H'ᶜ e₂).erase e₂ ∧ x' ∈ G.ends e :=
      G.fundCycle_existsUnique_other_inc ht'.1 he₂_not' (G.other_mem e₂ s' ht'.2.2.1)
    let e₃ := Classical.choose huniq'
    have he₁_satisfies : e₁ ∈ (G.fundCycle H'ᶜ e₂).erase e₂ ∧ x' ∈ G.ends e₁ := by
      rw [hfc_eq, hx'eq]
      exact ⟨mem_erase.mpr ⟨he₂_ne.symm, G.mem_fundCycle_self ht.1 he₁_not⟩, hx⟩
    have he₃_eq : e₃ = e₁ := ((Classical.choose_spec huniq').2 e₁ he₁_satisfies).symm
    have hH'' : insert e₃ (H'.erase e₂) = H := by
      rw [he₃_eq, hH'er, insert_erase ht.2.1]
    have hs'' : G.other e₃ x' (Classical.choose_spec huniq').1.2 = s := by
      have h1 : G.ends e₃ = s(x', G.other e₃ x' (Classical.choose_spec huniq').1.2) :=
        G.ends_eq_mk_other e₃ x' (Classical.choose_spec huniq').1.2
      have h2 : G.ends e₁ = s(x, G.other e₃ x' (Classical.choose_spec huniq').1.2) := by
        rw [← he₃_eq, ← hx'eq]; exact h1
      exact (G.other_eq_of_ends_eq h2 hx).symm.trans (G.other_other e₁ s ht.2.2.1)
    exact Prod.ext hH'' (Prod.ext hs'' he₃_eq)
  dsimp only
  rw [ht'_eq]
  refine ⟨ht', hstep2, ?_⟩
  intro heq
  exact he₂_ne (congrArg (fun p => p.2.2) heq)

/-- **Berman's Theorem 5** (1978; Cameron–Edmonds 1999, Theorem 5):
For any finite loopless multigraph `G`, target degree profile `h : V → ℕ`, and special vertex `w`
with `h w = 1`, the number of spanning trees `H` whose complement `Hᶜ` is also a spanning tree and
whose degrees satisfy `∀ v, G.deg H v = h v` is even. -/
theorem berman_even_spanningTree_decomps (G : Multigraph V E) (h : V → ℕ) (w : V)
    (hw : h w = 1) :
    Even (univ.filter fun H : Finset E =>
      G.IsSpanningTree H ∧ G.IsSpanningTree Hᶜ ∧ ∀ v : V, G.deg H v = h v).card := by
  let T : Finset (Finset E × V × E) :=
    univ.filter fun t => G.IsBermanTriple h w t.1 t.2.1 t.2.2
  have hT_even : Even T.card := by
    refine even_card_of_involution T (G.bermanStep h w) ?_ ?_ ?_
    · intro t ht
      have hspec := G.bermanStep_spec h w (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _, hspec.1⟩
    · intro t ht
      exact (G.bermanStep_spec h w (mem_filter.mp ht).2).2.1
    · intro t ht
      exact (G.bermanStep_spec h w (mem_filter.mp ht).2).2.2
  let fiber (H : Finset E) : Finset (V × E) :=
    univ.filter fun p => G.IsBermanTriple h w H p.1 p.2
  have hsum_eq : ∑ H : Finset E, (fiber H).card = T.card := by
    have hbij : T.card = (univ.sigma fun H : Finset E => fiber H).card := by
      refine Finset.card_bij (fun t _ => ⟨t.1, (t.2.1, t.2.2)⟩) ?_ ?_ ?_
      · intro t ht
        exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩⟩
      · intro a _ b _ hab
        have h1 : a.1 = b.1 := congrArg Sigma.fst hab
        have h2 : (a.2.1, a.2.2) = (b.2.1, b.2.2) := by
          cases a with | mk a1 a2 =>
          cases b with | mk b1 b2 =>
          simp only at h1
          subst h1
          simpa using hab
        exact Prod.ext h1 (Prod.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2))
      · intro ⟨H, s, e₁⟩ hmem
        have ht : G.IsBermanTriple h w H s e₁ := (mem_filter.mp (mem_sigma.mp hmem).2).2
        exact ⟨(H, s, e₁), mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩
    rw [hbij, card_sigma]
  let A : Finset (Finset E) :=
    univ.filter fun H => G.IsSpanningTree H ∧ G.IsSpanningTree Hᶜ ∧ ∀ v : V, G.deg H v = h v
  refine even_card_of_even_fibers (subset_univ A) (fun H => (fiber H).card) ?_ ?_ ?_
  · intro H hHA
    rcases (mem_filter.mp hHA).2 with ⟨hH, hHc, hdeg⟩
    have hdegw : G.deg H w = 1 := by rw [hdeg w, hw]
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hdegw
    have he₀_mem : e₀ ∈ G.incEdges H w := by rw [he₀]; exact mem_singleton_self e₀
    have he₀H : e₀ ∈ H := (mem_incEdges.mp he₀_mem).1
    have hwe₀ : w ∈ G.ends e₀ := (mem_incEdges.mp he₀_mem).2
    have hfib : fiber H = {(w, e₀)} := by
      ext ⟨s, e₁⟩
      simp only [fiber, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
      constructor
      · intro ht
        have hsw : s = w := by
          by_contra hne
          have h1 := ht.2.2.2.2 w
          rw [hdeg w] at h1
          simp at h1
          exact hne h1.symm
        subst s
        refine ⟨rfl, ?_⟩
        have hm : e₁ ∈ G.incEdges H w := mem_incEdges.mpr ⟨ht.2.1, ht.2.2.1⟩
        rw [he₀] at hm
        exact mem_singleton.mp hm
      · rintro ⟨rfl, rfl⟩
        exact ⟨hHc, he₀H, hwe₀, hH.erase_leaf_isTreeMinusW hdegw he₀H hwe₀,
          fun v => by rw [hdeg v]⟩
    rw [hfib, card_singleton]
  · intro H hHrest
    have hnotA : H ∉ A := (mem_sdiff.mp hHrest).2
    rcases (fiber H).eq_empty_or_nonempty with hEmpty | ⟨⟨s₀, e₀⟩, hmem₀⟩
    · rw [hEmpty, card_empty]; exact ⟨0, rfl⟩
    · have ht₀ : G.IsBermanTriple h w H s₀ e₀ := (mem_filter.mp hmem₀).2
      have hs₀w : s₀ ≠ w := by
        intro heq; subst heq
        have hdeg : ∀ v, G.deg H v = h v := fun v => by
          have := ht₀.2.2.2.2 v; omega
        have hHtree : G.IsSpanningTree H := by
          have := ht₀.2.2.2.1.insert_isSpanningTree ht₀.2.2.1
          rwa [insert_erase ht₀.2.1] at this
        exact hnotA (mem_filter.mpr ⟨mem_univ _, hHtree, ht₀.1, hdeg⟩)
      have hdegw0 : G.deg H w = 0 := by
        have := ht₀.2.2.2.2 w
        simp [hs₀w.symm, hw] at this
        exact this
      have hno_w : ∀ e ∈ H, w ∉ G.ends e := (G.deg_eq_zero_iff).mp hdegw0
      have hcard_eq : (fiber H).card =
          (H.filter fun e₁ => s₀ ∈ G.ends e₁ ∧ G.IsTreeMinusW w (H.erase e₁)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro ⟨s, e₁⟩ hp
          have ht : G.IsBermanTriple h w H s e₁ := (mem_filter.mp hp).2
          have hs_eq : s = s₀ := by
            by_contra hne
            have h1 := ht.2.2.2.2 s₀
            have h2 := ht₀.2.2.2.2 s₀
            have hne' : s₀ ≠ s := fun h => hne h.symm
            simp [hs₀w, hne'] at h1 h2
            omega
          subst hs_eq
          exact mem_filter.mpr ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
        · intro ⟨s₁, e₁⟩ hp₁ ⟨s₂, e₂⟩ hp₂ heq
          have h1 : s₁ = s₀ := by
            have ht := (mem_filter.mp hp₁).2
            by_contra hne
            have ha := ht.2.2.2.2 s₀
            have hb := ht₀.2.2.2.2 s₀
            have hne' : s₀ ≠ s₁ := fun h => hne h.symm
            simp [hs₀w, hne'] at ha hb
            omega
          have h2 : s₂ = s₀ := by
            have ht := (mem_filter.mp hp₂).2
            by_contra hne
            have ha := ht.2.2.2.2 s₀
            have hb := ht₀.2.2.2.2 s₀
            have hne' : s₀ ≠ s₂ := fun h => hne h.symm
            simp [hs₀w, hne'] at ha hb
            omega
          exact Prod.ext (h1.trans h2.symm) heq
        · intro e₁ he₁
          rcases mem_filter.mp he₁ with ⟨he₁H, hs₀e₁, htree⟩
          exact ⟨(s₀, e₁),
            mem_filter.mpr ⟨mem_univ _, ht₀.1, he₁H, hs₀e₁, htree, ht₀.2.2.2.2⟩, rfl⟩
      rw [hcard_eq]
      exact G.even_card_cycle_inc_edges w s₀ hs₀w H hno_w
  · rw [hsum_eq]; exact hT_even

end Berman

/-! ### Thomason's 4-regular Hamilton-decomposition parity theorems (Corollaries 5.1–5.4) -/

section Thomason

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Restriction of `G` by deleting two distinct edges `e₁, e₂`. -/
def deleteTwoEdges (G : Multigraph V E) (e₁ e₂ : E) :
    Multigraph V {e : E // e ≠ e₁ ∧ e ≠ e₂} where
  ends e := G.ends e.1
  loopless e := G.loopless e.1

/-- **Thomason Corollary 5.1** (ordered form):
In any finite loopless 4-regular multigraph `G`, for any two distinct edges `e₁ ≠ e₂`,
the number of ordered Hamilton decompositions `(C₁, C₁ᶜ)` with `e₁ ∈ C₁` and `e₂ ∈ C₁ᶜ` is even. -/
theorem thomason_even_diff_ordered (G : Multigraph V E) (hreg : G.IsFourRegular)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    Even (univ.filter fun C₁ : Finset E =>
      G.IsOrderedHamDecomp C₁ C₁ᶜ ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁ᶜ).card := by
  let G' := G.deleteTwoEdges e₁ e₂
  let h : V → ℕ := fun v => 2 - if v ∈ G.ends e₁ then 1 else 0
  rcases G.exists_ends_pair e₁ with ⟨w, _, _, hw_end⟩
  have hwe₁ : w ∈ G.ends e₁ := by simp [hw_end]
  have hhw : h w = 1 := by simp [h, hwe₁]
  have heven := G'.berman_even_spanningTree_decomps h w hhw
  have hsub_embed : ∀ S : Finset {e : E // e ≠ e₁ ∧ e ≠ e₂},
      G'.toSimpleGraph S = G.toSimpleGraph (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro S
    ext u v
    simp only [toSimpleGraph, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e, heS, hend⟩; exact ⟨e.1, ⟨e, heS, rfl⟩, hend⟩
    · rintro ⟨e₀, ⟨e, heS, rfl⟩, hend⟩; exact ⟨e, heS, hend⟩
  have hdeg_map : ∀ (S : Finset {e : E // e ≠ e₁ ∧ e ≠ e₂}) (v : V),
      G'.deg S v = G.deg (S.map ⟨Subtype.val, Subtype.val_injective⟩) v := by
    intro S v
    unfold deg incEdges
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      rcases mem_filter.mp he with ⟨heS, hv⟩
      exact mem_filter.mpr ⟨mem_map.mpr ⟨e, heS, rfl⟩, hv⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro e₀ he₀
      rcases mem_filter.mp he₀ with ⟨hm, hv⟩
      rcases mem_map.mp hm with ⟨e, heS, rfl⟩
      exact ⟨e, mem_filter.mpr ⟨heS, hv⟩, rfl⟩
  have hst_iff : ∀ S : Finset {e : E // e ≠ e₁ ∧ e ≠ e₂},
      G'.IsSpanningTree S ↔ G.IsSpanningTree (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro S
    unfold IsSpanningTree
    rw [hsub_embed S, card_map]
  have hdeg_G'_univ : ∀ v : V,
      G'.deg univ v + (if v ∈ G.ends e₁ then 1 else 0) + (if v ∈ G.ends e₂ then 1 else 0) = 4 := by
    intro v
    have hmap_univ : (univ : Finset {e : E // e ≠ e₁ ∧ e ≠ e₂}).map
        ⟨Subtype.val, Subtype.val_injective⟩ = (univ.erase e₁).erase e₂ := by
      ext e
      simp only [mem_map, mem_univ, true_and, mem_erase, and_true, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨x, hx1, hx2⟩, rfl⟩; exact ⟨hx2, hx1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨e, h1, h2⟩, rfl⟩
    rw [hdeg_map univ v, hmap_univ]
    have h1 := G.deg_erase_of_mem (S := univ.erase e₁) (mem_erase.mpr ⟨hne.symm, mem_univ e₂⟩) v
    have h2 := G.deg_erase_of_mem (S := univ) (mem_univ e₁) v
    have h3 := hreg v
    omega
  suffices hcard :
      (univ.filter fun C₁ : Finset E => G.IsOrderedHamDecomp C₁ C₁ᶜ ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁ᶜ).card =
      (univ.filter fun H : Finset {e : E // e ≠ e₁ ∧ e ≠ e₂} =>
        G'.IsSpanningTree H ∧ G'.IsSpanningTree Hᶜ ∧ ∀ v : V, G'.deg H v = h v).card by
    rw [hcard]; exact heven
  refine Finset.card_bij
    (fun C₁ _ => (univ : Finset {e : E // e ≠ e₁ ∧ e ≠ e₂}).filter fun e => e.1 ∈ C₁)
    ?_ ?_ ?_
  · intro C₁ hC₁
    rcases (mem_filter.mp hC₁).2 with ⟨⟨_, _, h1, h2⟩, he₁C, he₂Cc⟩
    have he₂_notC : e₂ ∉ C₁ := by simpa using he₂Cc
    set H : Finset {e : E // e ≠ e₁ ∧ e ≠ e₂} := univ.filter fun e => e.1 ∈ C₁
    have hHmap : H.map ⟨Subtype.val, Subtype.val_injective⟩ = C₁.erase e₁ := by
      ext e
      simp only [H, mem_map, mem_filter, mem_univ, true_and, mem_erase,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨x, hx1, _⟩, hxC, rfl⟩; exact ⟨hx1, hxC⟩
      · rintro ⟨h1ne, heC⟩
        exact ⟨⟨e, h1ne, fun h => he₂_notC (h ▸ heC)⟩, heC, rfl⟩
    have hHcmap : Hᶜ.map ⟨Subtype.val, Subtype.val_injective⟩ = C₁ᶜ.erase e₂ := by
      ext e
      simp only [H, mem_map, mem_compl, mem_filter, mem_univ, true_and, mem_erase,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨x, _, hx2⟩, hxnot, rfl⟩; exact ⟨hx2, hxnot⟩
      · rintro ⟨h2ne, henot⟩
        exact ⟨⟨e, fun h => henot (h ▸ he₁C), h2ne⟩, henot, rfl⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
    · rw [hst_iff H, hHmap]; exact h1.erase_isSpanningTree he₁C
    · rw [hst_iff Hᶜ, hHcmap]; exact h2.erase_isSpanningTree he₂Cc
    · intro v
      rw [hdeg_map H v, hHmap]
      have hd1 := G.deg_erase_of_mem he₁C v
      have hd2 := h1.2 v
      simp only [h]; omega
  · intro A hA B hB hEq
    rcases (mem_filter.mp hA).2 with ⟨_, he₁A, he₂Ac⟩
    rcases (mem_filter.mp hB).2 with ⟨_, he₁B, he₂Bc⟩
    have he₂A : e₂ ∉ A := by simpa using he₂Ac
    have he₂B : e₂ ∉ B := by simpa using he₂Bc
    ext e
    by_cases h1 : e = e₁
    · subst h1; simp [he₁A, he₁B]
    · by_cases h2 : e = e₂
      · subst h2; simp [he₂A, he₂B]
      · have := Finset.ext_iff.mp hEq ⟨e, h1, h2⟩
        simpa using this
  · intro H hH
    rcases (mem_filter.mp hH).2 with ⟨hHt, hHct, hdegH⟩
    let C₁ : Finset E := insert e₁ (H.map ⟨Subtype.val, Subtype.val_injective⟩)
    have he₁_notM : e₁ ∉ H.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [mem_map, not_exists, not_and, Function.Embedding.coeFn_mk]
      intro e _ h; exact e.2.1 h
    have he₂_notM' : e₂ ∉ Hᶜ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [mem_map, not_exists, not_and, Function.Embedding.coeFn_mk]
      intro e _ h; exact e.2.2 h
    have hC₁c : C₁ᶜ = insert e₂ (Hᶜ.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      ext e
      simp only [C₁, mem_compl, mem_insert, mem_map, Function.Embedding.coeFn_mk]
      by_cases h1 : e = e₁
      · subst h1
        simp only [true_or, not_true_eq_false, hne, false_or, false_iff, not_exists, not_and]
        intro x _ hx; exact x.2.1 hx
      · by_cases h2 : e = e₂
        · subst h2
          simp only [hne.symm, false_or, true_or, iff_true, not_exists, not_and]
          intro x _ hx; exact x.2.2 hx
        · simp only [h1, h2, false_or]
          constructor
          · intro hnot
            refine ⟨⟨e, h1, h2⟩, ?_, rfl⟩
            intro hm; exact hnot ⟨⟨e, h1, h2⟩, hm, rfl⟩
          · rintro ⟨x, hxc, rfl⟩ ⟨y, hy, hyx⟩
            have hxy : x = y := Subtype.ext hyx.symm
            exact hxc (hxy ▸ hy)
    have hC₁_ham : G.IsHamiltonCycle C₁ := by
      refine ((hst_iff H).mp hHt).insert_isHamiltonCycle he₁_notM fun v => ?_
      rw [← hdeg_map H v, hdegH v]
      simp only [h]; split_ifs <;> omega
    have hC₁c_ham : G.IsHamiltonCycle C₁ᶜ := by
      rw [hC₁c]
      refine ((hst_iff Hᶜ).mp hHct).insert_isHamiltonCycle he₂_notM' fun v => ?_
      rw [← hdeg_map Hᶜ v]
      have hdsum : G'.deg H v + G'.deg Hᶜ v = G'.deg univ v := by
        rw [← G'.deg_union_of_disjoint disjoint_compl_right, union_compl]
      have h4 := hdeg_G'_univ v
      have hdH := hdegH v
      simp only [h] at hdH
      split_ifs at h4 hdH ⊢ <;> omega
    have hC₁_mem : C₁ ∈ univ.filter fun C₁ : Finset E =>
        G.IsOrderedHamDecomp C₁ C₁ᶜ ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁ᶜ := by
      refine mem_filter.mpr ⟨mem_univ _, ⟨disjoint_compl_right, union_compl C₁, hC₁_ham, hC₁c_ham⟩,
        mem_insert_self e₁ _, ?_⟩
      rw [hC₁c]; exact mem_insert_self e₂ _
    refine ⟨C₁, hC₁_mem, ?_⟩
    ext ⟨e, h1, h2⟩
    simp only [C₁, mem_filter, mem_univ, true_and, mem_insert, mem_map,
      Function.Embedding.coeFn_mk, h1, false_or]
    constructor
    · rintro ⟨x, hx, hxe⟩
      have : x = ⟨e, h1, h2⟩ := Subtype.ext hxe
      exact this ▸ hx
    · intro heH; exact ⟨⟨e, h1, h2⟩, heH, rfl⟩

/-- **Thomason Corollary 5.1** (unordered form):
In any finite loopless 4-regular multigraph `G`, for any two distinct edges `e₁ ≠ e₂`,
the number of unordered Hamilton decompositions placing `e₁` and `e₂` in different cycles is even. -/
theorem thomason_even_diff (G : Multigraph V E) (hreg : G.IsFourRegular)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    Even (univ.filter fun D : Sym2 (Finset E) =>
      G.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₂).card := by
  have hcard :
      (univ.filter fun D : Sym2 (Finset E) =>
        G.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₂).card =
      (univ.filter fun C₁ : Finset E =>
        G.IsOrderedHamDecomp C₁ C₁ᶜ ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁ᶜ).card := by
    symm
    refine Finset.card_bij (fun C₁ _ => s(C₁, C₁ᶜ)) ?_ ?_ ?_
    · intro C₁ hC₁
      rcases (mem_filter.mp hC₁).2 with ⟨hD, he₁, he₂⟩
      exact mem_filter.mpr ⟨mem_univ _, hD, C₁, C₁ᶜ, rfl, he₁, he₂⟩
    · intro A hA B hB hEq
      rcases (mem_filter.mp hA).2 with ⟨_, he₁A, _⟩
      rcases (mem_filter.mp hB).2 with ⟨_, he₁B, _⟩
      rcases Sym2.eq_iff.mp hEq with ⟨hAB, _⟩ | ⟨hABc, _⟩
      · exact hAB
      · exfalso
        have : e₁ ∈ Bᶜ := hABc ▸ he₁A
        exact (mem_compl.mp this) he₁B
    · intro D hD
      rcases (mem_filter.mp hD).2 with ⟨hHam, C₁, C₂, hDeq, he₁, he₂⟩
      subst hDeq
      have hord : G.IsOrderedHamDecomp C₁ C₂ := hHam
      have hC₂ : C₂ = C₁ᶜ := by
        ext e
        simp only [mem_compl]
        constructor
        · intro hm2 hm1; exact Finset.disjoint_left.mp hord.1 hm1 hm2
        · intro hnot
          have hu : e ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ e
          rcases mem_union.mp hu with hm1 | hm2
          · exact absurd hm1 hnot
          · exact hm2
      subst hC₂
      exact ⟨C₁, mem_filter.mpr ⟨mem_univ _, hord, he₁, he₂⟩, rfl⟩
  rw [hcard]
  exact G.thomason_even_diff_ordered hreg hne

/-- Auxiliary vertex-split multigraph obtained from `G` by deleting `v` (and its 4 incident edges
`e₁, e₂, e₃, e₄` with other endpoints `u₁, u₂, u₃, u₄`, assuming `u₁ ≠ u₂` and `u₃ ≠ u₄`) and
adding two fresh edges `f₁ = s(u₁, u₂)` and `f₂ = s(u₃, u₄)`. -/
def splitVertex (G : Multigraph V E) (v : V)
    (u₁ u₂ u₃ u₄ : {x : V // x ≠ v}) (h12 : u₁ ≠ u₂) (h34 : u₃ ≠ u₄) :
    Multigraph {x : V // x ≠ v} (Sum (Fin 2) {e : E // v ∉ G.ends e}) where
  ends
    | Sum.inl 0 => s(u₁, u₂)
    | Sum.inl 1 => s(u₃, u₄)
    | Sum.inr e => (G.ends e.1).map (fun x => if hx : x ≠ v then ⟨x, hx⟩ else u₁)
  loopless
    | Sum.inl 0 => by simpa [Sym2.mk_isDiag_iff] using h12
    | Sum.inl 1 => by simpa [Sym2.mk_isDiag_iff] using h34
    | Sum.inr e => by
      dsimp only
      rcases G.exists_ends_pair e.1 with ⟨a, b, hab, hend⟩
      have hav : a ≠ v := fun h => e.2 (by rw [hend, h]; simp)
      have hbv : b ≠ v := fun h => e.2 (by rw [hend, h]; simp)
      rw [hend]
      change ¬ (s(if hx : a ≠ v then ⟨a, hx⟩ else u₁, if hx : b ≠ v then ⟨b, hx⟩ else u₁)).IsDiag
      rw [Sym2.mk_isDiag_iff]
      simp [hav, hbv, hab]

/-- **Thomason Corollary 5.2**:
For a finite loopless 4-regular multigraph `G` with `3 ≤ |V|`, any vertex `v`, and any partition
of its 4 distinct incident edges into `{e₁, e₂}` and `{e₃, e₄}`, the number of unordered Hamilton
decompositions pairing `{e₁, e₂}` in one cycle and `{e₃, e₄}` in the other is even. -/
theorem thomason_even_vertexSplit (G : Multigraph V E) (hreg : G.IsFourRegular)
    (hV : 3 ≤ Fintype.card V) (v : V) {e₁ e₂ e₃ e₄ : E}
    (hinc : G.incEdges univ v = {e₁, e₂, e₃, e₄})
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    Even (univ.filter fun D : Sym2 (Finset E) =>
      G.IsHamDecomp D ∧
      ∃ C₁ C₂, D = s(C₁, C₂) ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁ ∧ e₃ ∈ C₂ ∧ e₄ ∈ C₂).card := by
  have hv₁ : v ∈ G.ends e₁ := (mem_incEdges.mp (by rw [hinc]; simp)).2
  have hv₂ : v ∈ G.ends e₂ := (mem_incEdges.mp (by rw [hinc]; simp)).2
  have hv₃ : v ∈ G.ends e₃ := (mem_incEdges.mp (by rw [hinc]; simp)).2
  have hv₄ : v ∈ G.ends e₄ := (mem_incEdges.mp (by rw [hinc]; simp)).2
  let u₁ : {x : V // x ≠ v} := ⟨G.other e₁ v hv₁, G.other_ne e₁ v hv₁⟩
  let u₂ : {x : V // x ≠ v} := ⟨G.other e₂ v hv₂, G.other_ne e₂ v hv₂⟩
  let u₃ : {x : V // x ≠ v} := ⟨G.other e₃ v hv₃, G.other_ne e₃ v hv₃⟩
  let u₄ : {x : V // x ≠ v} := ⟨G.other e₄ v hv₄, G.other_ne e₄ v hv₄⟩
  have hno_parallel : ∀ {C : Finset E} {ea eb : E}, G.IsHamiltonCycle C →
      ea ∈ C → eb ∈ C → ea ≠ eb → (hva : v ∈ G.ends ea) → (hvb : v ∈ G.ends eb) →
      G.other ea v hva ≠ G.other eb v hvb := by
    intro C ea eb hC hea heb hne hva hvb hEq
    let u := G.other ea v hva
    have huv : u ≠ v := G.other_ne ea v hva
    have hclosed : ∀ e ∈ C, ∀ a ∈ ({v, u} : Finset V), ∀ b, G.ends e = s(a, b) →
        b ∈ ({v, u} : Finset V) := by
      intro e heC a ha b hend
      have h_ea_end : G.ends ea = s(v, u) := G.ends_eq_mk_other ea v hva
      have h_eb_end : G.ends eb = s(v, u) := by
        have := G.ends_eq_mk_other eb v hvb
        rwa [← hEq] at this
      have he_eq : e = ea ∨ e = eb := by
        have hsub : ({ea, eb} : Finset E) ⊆ G.incEdges C a := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx2
          · refine mem_incEdges.mpr ⟨hea, ?_⟩
            rw [h_ea_end, Sym2.mem_iff]
            rcases mem_insert.mp ha with rfl | ha2
            · exact Or.inl rfl
            · rw [mem_singleton.mp ha2]; exact Or.inr rfl
          · rw [mem_singleton.mp hx2]
            refine mem_incEdges.mpr ⟨heb, ?_⟩
            rw [h_eb_end, Sym2.mem_iff]
            rcases mem_insert.mp ha with rfl | ha2
            · exact Or.inl rfl
            · rw [mem_singleton.mp ha2]; exact Or.inr rfl
        have hcard2 : ({ea, eb} : Finset E).card = (G.incEdges C a).card := by
          rw [card_pair hne]; exact (hC.2 a).symm
        have hset_eq : ({ea, eb} : Finset E) = G.incEdges C a :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard2.symm)
        have hm : e ∈ G.incEdges C a := mem_incEdges.mpr ⟨heC, by simp [hend]⟩
        rw [← hset_eq, mem_insert, mem_singleton] at hm
        exact hm
      have hb_mem : b ∈ G.ends e := by simp [hend]
      rcases he_eq with rfl | rfl
      · rw [h_ea_end, Sym2.mem_iff] at hb_mem
        rcases hb_mem with rfl | rfl <;> simp
      · rw [h_eb_end, Sym2.mem_iff] at hb_mem
        rcases hb_mem with rfl | rfl <;> simp
    have hreach_closed : ∀ x : V, (G.toSimpleGraph C).Reachable v x → x ∈ ({v, u} : Finset V) := by
      intro x ⟨w⟩
      have hwalk : ∀ {a b : V} (q : (G.toSimpleGraph C).Walk a b),
          a ∈ ({v, u} : Finset V) → b ∈ ({v, u} : Finset V) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x₁ x₂ z hx _ ih =>
          intro hx₁
          obtain ⟨e, heC, heend⟩ := (G.adj_toSimpleGraph_iff C x₁ x₂).mp hx
          exact ih (hclosed e heC x₁ hx₁ x₂ heend)
      exact hwalk w (mem_insert_self v {u})
    have hall : (univ : Finset V) ⊆ {v, u} := fun x _ => hreach_closed x (hC.1 v x)
    have hle : Fintype.card V ≤ ({v, u} : Finset V).card := card_le_card hall
    have hcp : ({v, u} : Finset V).card = 2 := card_pair huv.symm
    omega
  by_cases hu12 : u₁ = u₂
  · have hEmpty : (univ.filter fun D : Sym2 (Finset E) =>
        G.IsHamDecomp D ∧
        ∃ C₁ C₂, D = s(C₁, C₂) ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁ ∧ e₃ ∈ C₂ ∧ e₄ ∈ C₂) = ∅ := by
      rw [filter_eq_empty_iff]
      intro D _ ⟨hHam, C₁, C₂, hDeq, he₁, he₂, _, _⟩
      subst hDeq
      have hord : G.IsOrderedHamDecomp C₁ C₂ := hHam
      exact hno_parallel hord.2.2.1 he₁ he₂ h12 hv₁ hv₂ (congrArg Subtype.val hu12)
    rw [hEmpty, card_empty]; exact ⟨0, rfl⟩
  by_cases hu34 : u₃ = u₄
  · have hEmpty : (univ.filter fun D : Sym2 (Finset E) =>
        G.IsHamDecomp D ∧
        ∃ C₁ C₂, D = s(C₁, C₂) ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁ ∧ e₃ ∈ C₂ ∧ e₄ ∈ C₂) = ∅ := by
      rw [filter_eq_empty_iff]
      intro D _ ⟨hHam, C₁, C₂, hDeq, _, _, he₃, he₄⟩
      subst hDeq
      have hord : G.IsOrderedHamDecomp C₁ C₂ := hHam
      exact hno_parallel hord.2.2.2 he₃ he₄ h34 hv₃ hv₄ (congrArg Subtype.val hu34)
    rw [hEmpty, card_empty]; exact ⟨0, rfl⟩
  let G' := G.splitVertex v u₁ u₂ u₃ u₄ hu12 hu34
  let f₁ : Sum (Fin 2) {e : E // v ∉ G.ends e} := Sum.inl 0
  let f₂ : Sum (Fin 2) {e : E // v ∉ G.ends e} := Sum.inl 1
  have hf_ne : f₁ ≠ f₂ := by simp [f₁, f₂]
  have hinr_mem : ∀ (e : {e : E // v ∉ G.ends e}) (x : {x : V // x ≠ v}),
      x ∈ G'.ends (Sum.inr e) ↔ x.1 ∈ G.ends e.1 := by
    intro e x
    rcases G.exists_ends_pair e.1 with ⟨a, b, _, hend⟩
    have hav : a ≠ v := fun h => e.2 (by rw [hend, h]; simp)
    have hbv : b ≠ v := fun h => e.2 (by rw [hend, h]; simp)
    change x ∈ (G.ends e.1).map _ ↔ _
    rw [hend]
    change x ∈ s(if hx : a ≠ v then ⟨a, hx⟩ else u₁, if hx : b ≠ v then ⟨b, hx⟩ else u₁) ↔
      x.1 ∈ s(a, b)
    rw [Sym2.mem_iff, Sym2.mem_iff]
    simp [hav, hbv, Subtype.ext_iff]
  have hinr_ends : ∀ (e : {e : E // v ∉ G.ends e}) (x y : {x : V // x ≠ v}),
      G'.ends (Sum.inr e) = s(x, y) ↔ G.ends e.1 = s(x.1, y.1) := by
    intro e x y
    rcases G.exists_ends_pair e.1 with ⟨a, b, _, hend⟩
    have hav : a ≠ v := fun h => e.2 (by rw [hend, h]; simp)
    have hbv : b ≠ v := fun h => e.2 (by rw [hend, h]; simp)
    change (G.ends e.1).map _ = s(x, y) ↔ _
    rw [hend]
    change s(if hx : a ≠ v then ⟨a, hx⟩ else u₁, if hx : b ≠ v then ⟨b, hx⟩ else u₁) = s(x, y) ↔
      s(a, b) = s(x.1, y.1)
    simp [hav, hbv, Subtype.ext_iff]
  have hmem_e_iff : ∀ (i : E) (hvi : v ∈ G.ends i) (x : {x : V // x ≠ v}),
      x.1 ∈ G.ends i ↔ x.1 = G.other i v hvi := by
    intro i hvi x
    rw [G.ends_eq_mk_other i v hvi, Sym2.mem_iff]
    simp [x.2]
  have hf₁_deg : ∀ x : {x : V // x ≠ v},
      (if x ∈ G'.ends f₁ then 1 else 0) =
      (if x.1 ∈ G.ends e₁ then 1 else 0) + (if x.1 ∈ G.ends e₂ then 1 else 0) := by
    intro x
    change (if x ∈ s(u₁, u₂) then 1 else 0) = _
    simp only [Sym2.mem_iff, hmem_e_iff e₁ hv₁ x, hmem_e_iff e₂ hv₂ x]
    have hne12 : u₁.1 ≠ u₂.1 := fun h => hu12 (Subtype.ext h)
    by_cases hx1 : x = u₁ <;> by_cases hx2 : x = u₂
    · exact absurd (hx1.symm.trans hx2) hu12
    · subst hx1; simp [u₁, u₂, hne12]
    · subst hx2; simp [u₁, u₂, hne12.symm]
    · have h1 : x.1 ≠ u₁.1 := fun h => hx1 (Subtype.ext h)
      have h2 : x.1 ≠ u₂.1 := fun h => hx2 (Subtype.ext h)
      simp [hx1, hx2, u₁, u₂, h1, h2]
  have hf₂_deg : ∀ x : {x : V // x ≠ v},
      (if x ∈ G'.ends f₂ then 1 else 0) =
      (if x.1 ∈ G.ends e₃ then 1 else 0) + (if x.1 ∈ G.ends e₄ then 1 else 0) := by
    intro x
    change (if x ∈ s(u₃, u₄) then 1 else 0) = _
    simp only [Sym2.mem_iff, hmem_e_iff e₃ hv₃ x, hmem_e_iff e₄ hv₄ x]
    have hne34 : u₃.1 ≠ u₄.1 := fun h => hu34 (Subtype.ext h)
    by_cases hx3 : x = u₃ <;> by_cases hx4 : x = u₄
    · exact absurd (hx3.symm.trans hx4) hu34
    · subst hx3; simp [u₃, u₄, hne34]
    · subst hx4; simp [u₃, u₄, hne34.symm]
    · have h3 : x.1 ≠ u₃.1 := fun h => hx3 (Subtype.ext h)
      have h4 : x.1 ≠ u₄.1 := fun h => hx4 (Subtype.ext h)
      simp [hx3, hx4, u₃, u₄, h3, h4]
  have hdeg_inr : ∀ (S₀ : Finset {e : E // v ∉ G.ends e}) (x : {x : V // x ≠ v}),
      G'.deg (S₀.map ⟨Sum.inr, Sum.inr_injective⟩) x =
        G.deg (S₀.map ⟨Subtype.val, Subtype.val_injective⟩) x.1 := by
    intro S₀ x
    unfold deg incEdges
    refine Finset.card_bij
      (fun g _ => match g with | Sum.inr e => e.1 | Sum.inl _ => e₁)
      ?_ ?_ ?_
    · intro g hg
      rcases mem_filter.mp hg with ⟨hm, hx⟩
      rcases mem_map.mp hm with ⟨e, heS, rfl⟩
      exact mem_filter.mpr ⟨mem_map.mpr ⟨e, heS, rfl⟩, (hinr_mem e x).mp hx⟩
    · intro g₁ hg₁ g₂ hg₂ h
      rcases mem_map.mp (mem_filter.mp hg₁).1 with ⟨e₁', _, rfl⟩
      rcases mem_map.mp (mem_filter.mp hg₂).1 with ⟨e₂', _, rfl⟩
      exact congrArg Sum.inr (Subtype.ext h)
    · intro e₀ he₀
      rcases mem_filter.mp he₀ with ⟨hm, hx⟩
      rcases mem_map.mp hm with ⟨e, heS, rfl⟩
      exact ⟨Sum.inr e, mem_filter.mpr ⟨mem_map.mpr ⟨e, heS, rfl⟩, (hinr_mem e x).mpr hx⟩, rfl⟩
  have hfin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨k, hk⟩ => by
    by_cases h0 : k = 0
    · left; exact Fin.ext h0
    · right; exact Fin.ext (show k = 1 by omega)
  have hreg' : G'.IsFourRegular := by
    intro x
    have huniv' : (univ : Finset (Sum (Fin 2) {e : E // v ∉ G.ends e})) =
        insert f₁ (insert f₂ ((univ : Finset {e : E // v ∉ G.ends e}).map
          ⟨Sum.inr, Sum.inr_injective⟩)) := by
      ext g
      rcases g with i | e
      · rcases hfin2_cases i with rfl | rfl <;> simp [f₁, f₂]
      · simp [f₁, f₂]
    have hf₁_not : f₁ ∉ insert f₂ ((univ : Finset {e : E // v ∉ G.ends e}).map
        ⟨Sum.inr, Sum.inr_injective⟩) := by simp [f₁, f₂]
    have hf₂_not : f₂ ∉ (univ : Finset {e : E // v ∉ G.ends e}).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by simp [f₂]
    rw [huniv', G'.deg_insert_of_notMem hf₁_not x, G'.deg_insert_of_notMem hf₂_not x,
      hdeg_inr univ x, hf₁_deg x, hf₂_deg x]
    have hdisj : Disjoint (G.incEdges univ v)
        ((univ : Finset {e : E // v ∉ G.ends e}).map ⟨Subtype.val, Subtype.val_injective⟩) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_map.mp he2 with ⟨e', _, rfl⟩
      exact e'.2 (mem_incEdges.mp he1).2
    have hunion : G.incEdges univ v ∪
        ((univ : Finset {e : E // v ∉ G.ends e}).map ⟨Subtype.val, Subtype.val_injective⟩) = univ := by
      ext e
      simp only [mem_union, mem_incEdges, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
        iff_true]
      by_cases hv : v ∈ G.ends e
      · exact Or.inl hv
      · exact Or.inr ⟨⟨e, hv⟩, rfl⟩
    have h4 := hreg x.1
    rw [← hunion, G.deg_union_of_disjoint hdisj x.1, hinc] at h4
    have hd_inc : G.deg ({e₁, e₂, e₃, e₄} : Finset E) x.1 =
        (if x.1 ∈ G.ends e₁ then 1 else 0) + (if x.1 ∈ G.ends e₂ then 1 else 0) +
        (if x.1 ∈ G.ends e₃ then 1 else 0) + (if x.1 ∈ G.ends e₄ then 1 else 0) := by
      rw [G.deg_insert_of_notMem (by simp [h12, h13, h14]),
          G.deg_insert_of_notMem (by simp [h23, h24]),
          G.deg_insert_of_notMem (by simp [h34]),
          ← insert_empty_eq e₄,
          G.deg_insert_of_notMem (by simp), G.deg_empty]
      omega
    omega
  have heven' := G'.thomason_even_diff_ordered hreg' hf_ne
  have hham_equiv : ∀ (ea eb : E)
      (hva : v ∈ G.ends ea) (hvb : v ∈ G.ends eb)
      (ua ub : {x : V // x ≠ v}) (hua : ua.1 = G.other ea v hva) (hub : ub.1 = G.other eb v hvb)
      (j : Fin 2)
      (hf_end : G'.ends (Sum.inl j) = s(ua, ub))
      (hf_deg : ∀ x : {x : V // x ≠ v},
        (if x ∈ G'.ends (Sum.inl j) then 1 else 0) =
        (if x.1 ∈ G.ends ea then 1 else 0) + (if x.1 ∈ G.ends eb then 1 else 0))
      (hab_ne : ea ≠ eb)
      (S₀ : Finset {e : E // v ∉ G.ends e}),
      G.IsHamiltonCycle (insert ea (insert eb (S₀.map ⟨Subtype.val, Subtype.val_injective⟩))) ↔
      G'.IsHamiltonCycle (insert (Sum.inl j) (S₀.map ⟨Sum.inr, Sum.inr_injective⟩)) := by
    intro ea eb hva hvb ua ub hua hub j hf_end hf_deg hab_ne S₀
    have : Nonempty V := ⟨v⟩
    have : Nonempty {x : V // x ≠ v} := ⟨ua⟩
    set M := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
    set M' := S₀.map ⟨Sum.inr, Sum.inr_injective⟩
    set C := insert ea (insert eb M)
    set C' := insert (Sum.inl j) M'
    have heaM : ea ∉ M := by
      simp only [M, mem_map, not_exists, not_and, Function.Embedding.coeFn_mk]
      intro e _ h; exact e.2 (h ▸ hva)
    have hebM : eb ∉ M := by
      simp only [M, mem_map, not_exists, not_and, Function.Embedding.coeFn_mk]
      intro e _ h; exact e.2 (h ▸ hvb)
    have hea_not : ea ∉ insert eb M := by simp [hab_ne, heaM]
    have hf_not : (Sum.inl j : Sum (Fin 2) {e : E // v ∉ G.ends e}) ∉ M' := by
      simp [M']
    have hdegM_v : G.deg M v = 0 := by
      rw [G.deg_eq_zero_iff]
      intro e he
      rcases mem_map.mp he with ⟨e', _, rfl⟩
      exact e'.2
    have hdeg_iff : (∀ x : V, G.deg C x = 2) ↔ (∀ x : {x : V // x ≠ v}, G'.deg C' x = 2) := by
      have hC_deg_v : G.deg C v = 2 := by
        rw [G.deg_insert_of_notMem hea_not v, G.deg_insert_of_notMem hebM v, hdegM_v]
        simp [hva, hvb]
      have hC_deg_ne : ∀ x : {x : V // x ≠ v}, G.deg C x.1 = G'.deg C' x := by
        intro x
        rw [G.deg_insert_of_notMem hea_not x.1, G.deg_insert_of_notMem hebM x.1,
          G'.deg_insert_of_notMem hf_not x]
        change G.deg (S₀.map ⟨Subtype.val, Subtype.val_injective⟩) x.1 + _ + _ =
          G'.deg (S₀.map ⟨Sum.inr, Sum.inr_injective⟩) x + _
        rw [hdeg_inr S₀ x, hf_deg x]
        omega
      constructor
      · intro hC x; rw [← hC_deg_ne x]; exact hC x.1
      · intro hC' x
        by_cases hxv : x = v
        · subst hxv; exact hC_deg_v
        · rw [hC_deg_ne ⟨x, hxv⟩]; exact hC' ⟨x, hxv⟩
    have hea_end : G.ends ea = s(v, ua.1) := by rw [hua]; exact G.ends_eq_mk_other ea v hva
    have heb_end : G.ends eb = s(v, ub.1) := by rw [hub]; exact G.ends_eq_mk_other eb v hvb
    have hconn_iff : (G.toSimpleGraph C).Connected ↔ (G'.toSimpleGraph C').Connected := by
      constructor
      · intro hconn
        refine ⟨fun x y => ?_⟩
        by_contra hnr
        let P : V → Prop := fun z =>
          if hz : z ≠ v then (G'.toSimpleGraph C').Reachable x ⟨z, hz⟩
          else (G'.toSimpleGraph C').Reachable x ua
        have hPx : P x.1 := by simp [P, x.2]
        have hnotPy : ¬ P y.1 := by simp [P, y.2, hnr]
        have hstep : ∀ a b : V, (G.toSimpleGraph C).Adj a b → P a → P b := by
          intro a b hab hPa
          obtain ⟨e, heC, heend⟩ := (G.adj_toSimpleGraph_iff C a b).mp hab
          have huab : (G'.toSimpleGraph C').Reachable ua ub :=
            SimpleGraph.Adj.reachable ⟨Sum.inl j, mem_insert_self _ _, hf_end⟩
          rcases mem_insert.mp heC with rfl | he2
          · rw [hea_end] at heend
            rcases Sym2.eq_iff.mp heend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [P, ua.2] at hPa ⊢; exact hPa
            · simp [P, ua.2] at hPa ⊢; exact hPa
          · rcases mem_insert.mp he2 with rfl | heM
            · rw [heb_end] at heend
              rcases Sym2.eq_iff.mp heend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [P, ub.2] at hPa ⊢
                exact hPa.trans huab
              · simp [P, ub.2] at hPa ⊢
                exact hPa.trans huab.symm
            · rcases mem_map.mp heM with ⟨e', he'S, rfl⟩
              change G.ends e'.1 = s(a, b) at heend
              have hav : a ≠ v := fun h => e'.2 (by rw [heend, h]; simp)
              have hbv : b ≠ v := fun h => e'.2 (by rw [heend, h]; simp)
              simp [P, hav, hbv] at hPa ⊢
              have hadj' : (G'.toSimpleGraph C').Adj ⟨a, hav⟩ ⟨b, hbv⟩ :=
                ⟨Sum.inr e', mem_insert_of_mem (mem_map.mpr ⟨e', he'S, rfl⟩),
                  (hinr_ends e' ⟨a, hav⟩ ⟨b, hbv⟩).mpr heend⟩
              exact hPa.trans hadj'.reachable
        have hwalk : ∀ {a b : V} (w : (G.toSimpleGraph C).Walk a b), P a → P b := by
          intro a b w
          induction w with
          | nil => exact id
          | cons hab _ ih => intro hPa; exact ih (hstep _ _ hab hPa)
        rcases hconn x.1 y.1 with ⟨w⟩
        exact hnotPy (hwalk w hPx)
      · intro hconn'
        have hlift : ∀ x y : {x : V // x ≠ v},
            (G'.toSimpleGraph C').Reachable x y → (G.toSimpleGraph C).Reachable x.1 y.1 := by
          intro x y ⟨w⟩
          induction w with
          | nil => exact .refl _
          | @cons a b c hab _ ih =>
            obtain ⟨g, hgC', hgend⟩ := (G'.adj_toSimpleGraph_iff C' a b).mp hab
            have hstep : (G.toSimpleGraph C).Reachable a.1 b.1 := by
              rcases mem_insert.mp hgC' with rfl | hgM'
              · rw [hf_end] at hgend
                have hva_r : (G.toSimpleGraph C).Reachable ua.1 v :=
                  SimpleGraph.Adj.reachable ⟨ea, mem_insert_self _ _, by rw [hea_end, Sym2.eq_swap]⟩
                have hvb_r : (G.toSimpleGraph C).Reachable v ub.1 :=
                  SimpleGraph.Adj.reachable ⟨eb, mem_insert_of_mem (mem_insert_self _ _), heb_end⟩
                rcases Sym2.eq_iff.mp hgend with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [← h1, ← h2]; exact hva_r.trans hvb_r
                · rw [← h1, ← h2]; exact (hva_r.trans hvb_r).symm
              · rcases mem_map.mp hgM' with ⟨e', he'S, rfl⟩
                exact SimpleGraph.Adj.reachable ⟨e'.1,
                  mem_insert_of_mem (mem_insert_of_mem (mem_map.mpr ⟨e', he'S, rfl⟩)),
                  (hinr_ends e' a b).mp hgend⟩
            exact hstep.trans ih
        have hreach_v : ∀ x : V, (G.toSimpleGraph C).Reachable x v := by
          intro x
          by_cases hxv : x = v
          · subst hxv; exact .refl _
          · have h1 : (G.toSimpleGraph C).Reachable x ua.1 := hlift ⟨x, hxv⟩ ua (hconn' ⟨x, hxv⟩ ua)
            have h2 : (G.toSimpleGraph C).Reachable ua.1 v :=
              SimpleGraph.Adj.reachable ⟨ea, mem_insert_self _ _, by rw [hea_end, Sym2.eq_swap]⟩
            exact h1.trans h2
        exact ⟨fun x y => (hreach_v x).trans (hreach_v y).symm⟩
    exact and_congr hconn_iff hdeg_iff
  suffices hcard :
      (univ.filter fun D : Sym2 (Finset E) =>
        G.IsHamDecomp D ∧
        ∃ C₁ C₂, D = s(C₁, C₂) ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁ ∧ e₃ ∈ C₂ ∧ e₄ ∈ C₂).card =
      (univ.filter fun C₁' : Finset (Sum (Fin 2) {e : E // v ∉ G.ends e}) =>
        G'.IsOrderedHamDecomp C₁' C₁'ᶜ ∧ f₁ ∈ C₁' ∧ f₂ ∈ C₁'ᶜ).card by
    rw [hcard]; exact heven'
  let extract (C : Finset E) : Finset {e : E // v ∉ G.ends e} := univ.filter fun e => e.1 ∈ C
  have hmem_v_iff : ∀ e : E, v ∈ G.ends e ↔ e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = e₄ := by
    intro e
    have : e ∈ G.incEdges univ v ↔ v ∈ G.ends e := by simp
    rw [← this, hinc]; simp
  have hdecomp_C : ∀ {C : Finset E}, e₁ ∈ C → e₂ ∈ C → e₃ ∉ C → e₄ ∉ C →
      C = insert e₁ (insert e₂ ((extract C).map ⟨Subtype.val, Subtype.val_injective⟩)) := by
    intro C h1 h2 h3 h4
    ext e
    simp only [mem_insert, mem_map, extract, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    by_cases hv : v ∈ G.ends e
    · rcases (hmem_v_iff e).mp hv with rfl | rfl | rfl | rfl
      · simp [h1]
      · simp [h2]
      · simp only [h3, h13.symm, h23.symm, false_or, false_iff, not_exists, not_and]
        intro x _ hx; exact x.2 (hx ▸ hv)
      · simp only [h4, h14.symm, h24.symm, false_or, false_iff, not_exists, not_and]
        intro x _ hx; exact x.2 (hx ▸ hv)
    · have hne1 : e ≠ e₁ := fun h => hv (h ▸ hv₁)
      have hne2 : e ≠ e₂ := fun h => hv (h ▸ hv₂)
      simp only [hne1, hne2, false_or]
      exact ⟨fun hC => ⟨⟨e, hv⟩, hC, rfl⟩, fun ⟨x, hxC, hxe⟩ => hxe ▸ hxC⟩
  have hdecomp_C2 : ∀ {C : Finset E}, e₃ ∈ C → e₄ ∈ C → e₁ ∉ C → e₂ ∉ C →
      C = insert e₃ (insert e₄ ((extract C).map ⟨Subtype.val, Subtype.val_injective⟩)) := by
    intro C h3 h4 h1 h2
    ext e
    simp only [mem_insert, mem_map, extract, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    by_cases hv : v ∈ G.ends e
    · rcases (hmem_v_iff e).mp hv with rfl | rfl | rfl | rfl
      · simp only [h1, h13, h14, false_or, false_iff, not_exists, not_and]
        intro x _ hx; exact x.2 (hx ▸ hv)
      · simp only [h2, h23, h24, false_or, false_iff, not_exists, not_and]
        intro x _ hx; exact x.2 (hx ▸ hv)
      · simp [h3]
      · simp [h4]
    · have hne3 : e ≠ e₃ := fun h => hv (h ▸ hv₃)
      have hne4 : e ≠ e₄ := fun h => hv (h ▸ hv₄)
      simp only [hne3, hne4, false_or]
      exact ⟨fun hC => ⟨⟨e, hv⟩, hC, rfl⟩, fun ⟨x, hxC, hxe⟩ => hxe ▸ hxC⟩
  symm
  refine Finset.card_bij
    (fun C₁' _ =>
      let S₁ : Finset {e : E // v ∉ G.ends e} := univ.filter fun e => Sum.inr e ∈ C₁'
      let S₂ : Finset {e : E // v ∉ G.ends e} := univ.filter fun e => Sum.inr e ∈ C₁'ᶜ
      s(insert e₁ (insert e₂ (S₁.map ⟨Subtype.val, Subtype.val_injective⟩)),
        insert e₃ (insert e₄ (S₂.map ⟨Subtype.val, Subtype.val_injective⟩))))
    ?_ ?_ ?_
  · intro C₁' hC₁'
    rcases (mem_filter.mp hC₁').2 with ⟨⟨_, _, h1', h2'⟩, hf₁C, hf₂Cc⟩
    have hf₂_notC : f₂ ∉ C₁' := by simpa using hf₂Cc
    have hf₁_notCc : f₁ ∉ C₁'ᶜ := by simp [hf₁C]
    set S₁ : Finset {e : E // v ∉ G.ends e} := univ.filter fun e => Sum.inr e ∈ C₁'
    set S₂ : Finset {e : E // v ∉ G.ends e} := univ.filter fun e => Sum.inr e ∈ C₁'ᶜ
    have hC₁'_eq : C₁' = insert f₁ (S₁.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext g
      rcases g with i | e
      · rcases hfin2_cases i with rfl | rfl
        · simp [f₁, hf₁C]
        · simp [f₁, f₂, hf₂_notC]
      · simp [f₁, S₁]
    have hC₁'c_eq : C₁'ᶜ = insert f₂ (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext g
      rcases g with i | e
      · rcases hfin2_cases i with rfl | rfl
        · simp [f₁, f₂, hf₁_notCc]
        · simp [f₂, hf₂Cc]
      · simp [f₂, S₂]
    set C₁ := insert e₁ (insert e₂ (S₁.map ⟨Subtype.val, Subtype.val_injective⟩))
    set C₂ := insert e₃ (insert e₄ (S₂.map ⟨Subtype.val, Subtype.val_injective⟩))
    have hC₁_ham : G.IsHamiltonCycle C₁ :=
      (hham_equiv e₁ e₂ hv₁ hv₂ u₁ u₂ rfl rfl 0 rfl hf₁_deg h12 S₁).mpr (hC₁'_eq ▸ h1')
    have hC₂_ham : G.IsHamiltonCycle C₂ :=
      (hham_equiv e₃ e₄ hv₃ hv₄ u₃ u₄ rfl rfl 1 rfl hf₂_deg h34 S₂).mpr (hC₁'c_eq ▸ h2')
    have hdisj : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_insert.mp he1 with rfl | he1'
      · rcases mem_insert.mp he2 with h | he2'
        · exact h13 h
        · rcases mem_insert.mp he2' with h | hm
          · exact h14 h
          · rcases mem_map.mp hm with ⟨x, _, hx⟩; exact x.2 ((show x.1 = e from hx) ▸ hv₁)
      · rcases mem_insert.mp he1' with rfl | hm1
        · rcases mem_insert.mp he2 with h | he2'
          · exact h23 h
          · rcases mem_insert.mp he2' with h | hm
            · exact h24 h
            · rcases mem_map.mp hm with ⟨x, _, hx⟩; exact x.2 ((show x.1 = e from hx) ▸ hv₂)
        · rcases mem_map.mp hm1 with ⟨x, hx1, rfl⟩
          rcases mem_insert.mp he2 with h | he2'
          · exact x.2 ((show x.1 = e₃ from h) ▸ hv₃)
          · rcases mem_insert.mp he2' with h | hm2
            · exact x.2 ((show x.1 = e₄ from h) ▸ hv₄)
            · rcases mem_map.mp hm2 with ⟨y, hy2, hyx⟩
              have hxy : x = y := Subtype.ext (show y.1 = x.1 from hyx).symm
              rw [← hxy] at hy2
              have h1 := (mem_filter.mp hx1).2
              have h2 := (mem_filter.mp hy2).2
              exact (mem_compl.mp h2) h1
    have hunion : C₁ ∪ C₂ = univ := by
      ext e
      simp only [mem_union, mem_univ, iff_true]
      by_cases hv : v ∈ G.ends e
      · rcases (hmem_v_iff e).mp hv with rfl | rfl | rfl | rfl
        · exact Or.inl (mem_insert_self _ _)
        · exact Or.inl (mem_insert_of_mem (mem_insert_self _ _))
        · exact Or.inr (mem_insert_self _ _)
        · exact Or.inr (mem_insert_of_mem (mem_insert_self _ _))
      · by_cases hm : Sum.inr ⟨e, hv⟩ ∈ C₁'
        · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem
            (mem_map.mpr ⟨⟨e, hv⟩, mem_filter.mpr ⟨mem_univ _, hm⟩, rfl⟩)))
        · exact Or.inr (mem_insert_of_mem (mem_insert_of_mem
            (mem_map.mpr ⟨⟨e, hv⟩, mem_filter.mpr ⟨mem_univ _, mem_compl.mpr hm⟩, rfl⟩)))
    refine mem_filter.mpr ⟨mem_univ _, ⟨hdisj, hunion, hC₁_ham, hC₂_ham⟩,
      C₁, C₂, rfl, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
      mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
  · intro A hA B hB hEq
    rcases (mem_filter.mp hA).2 with ⟨_, hf₁A, hf₂Ac⟩
    rcases (mem_filter.mp hB).2 with ⟨_, hf₁B, hf₂Bc⟩
    have hf₂A : f₂ ∉ A := by simpa using hf₂Ac
    have hf₂B : f₂ ∉ B := by simpa using hf₂Bc
    have hnot_swap : insert e₁ (insert e₂
        ((univ.filter fun e : {e : E // v ∉ G.ends e} => Sum.inr e ∈ A).map
          ⟨Subtype.val, Subtype.val_injective⟩)) ≠
        insert e₃ (insert e₄
        ((univ.filter fun e : {e : E // v ∉ G.ends e} => Sum.inr e ∈ Bᶜ).map
          ⟨Subtype.val, Subtype.val_injective⟩)) := by
      intro h
      have hm : e₁ ∈ insert e₃ (insert e₄
          ((univ.filter fun e : {e : E // v ∉ G.ends e} => Sum.inr e ∈ Bᶜ).map
            ⟨Subtype.val, Subtype.val_injective⟩)) := h ▸ mem_insert_self e₁ _
      rcases mem_insert.mp hm with h1 | hm'
      · exact h13 h1
      · rcases mem_insert.mp hm' with h2 | hm''
        · exact h14 h2
        · rcases mem_map.mp hm'' with ⟨x, _, hx⟩; exact x.2 ((show x.1 = e₁ from hx) ▸ hv₁)
    have hC1_eq : insert e₁ (insert e₂
        ((univ.filter fun e : {e : E // v ∉ G.ends e} => Sum.inr e ∈ A).map
          ⟨Subtype.val, Subtype.val_injective⟩)) =
        insert e₁ (insert e₂
        ((univ.filter fun e : {e : E // v ∉ G.ends e} => Sum.inr e ∈ B).map
          ⟨Subtype.val, Subtype.val_injective⟩)) := by
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 hnot_swap
    ext g
    rcases g with i | e
    · rcases hfin2_cases i with rfl | rfl
      · simp [f₁, hf₁A, hf₁B]
      · simp [f₂, hf₂A, hf₂B]
    · have := Finset.ext_iff.mp hC1_eq e.1
      have hne1 : e.1 ≠ e₁ := fun h => e.2 (h ▸ hv₁)
      have hne2 : e.1 ≠ e₂ := fun h => e.2 (h ▸ hv₂)
      simp only [mem_insert, hne1, hne2, false_or, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk] at this
      constructor
      · intro hA'
        rcases this.mp ⟨e, hA', rfl⟩ with ⟨x, hxB, hxe⟩
        have : x = e := Subtype.ext hxe
        exact this ▸ hxB
      · intro hB'
        rcases this.mpr ⟨e, hB', rfl⟩ with ⟨x, hxA, hxe⟩
        have : x = e := Subtype.ext hxe
        exact this ▸ hxA
  · intro D hD
    rcases (mem_filter.mp hD).2 with ⟨hHam, C₁, C₂, hDeq, he₁, he₂, he₃, he₄⟩
    subst hDeq
    have hord : G.IsOrderedHamDecomp C₁ C₂ := hHam
    have he₃_not1 : e₃ ∉ C₁ := fun hm => Finset.disjoint_left.mp hord.1 hm he₃
    have he₄_not1 : e₄ ∉ C₁ := fun hm => Finset.disjoint_left.mp hord.1 hm he₄
    have he₁_not2 : e₁ ∉ C₂ := fun hm => Finset.disjoint_left.mp hord.1 he₁ hm
    have he₂_not2 : e₂ ∉ C₂ := fun hm => Finset.disjoint_left.mp hord.1 he₂ hm
    let S₁ := extract C₁
    let S₂ := extract C₂
    have hC₁_eq : C₁ = insert e₁ (insert e₂ (S₁.map ⟨Subtype.val, Subtype.val_injective⟩)) :=
      hdecomp_C he₁ he₂ he₃_not1 he₄_not1
    have hC₂_eq : C₂ = insert e₃ (insert e₄ (S₂.map ⟨Subtype.val, Subtype.val_injective⟩)) :=
      hdecomp_C2 he₃ he₄ he₁_not2 he₂_not2
    let C₁' : Finset (Sum (Fin 2) {e : E // v ∉ G.ends e}) :=
      insert f₁ (S₁.map ⟨Sum.inr, Sum.inr_injective⟩)
    have hC₁'c_eq : C₁'ᶜ = insert f₂ (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext g
      rcases g with i | e
      · rcases hfin2_cases i with rfl | rfl <;> simp [C₁', f₁, f₂]
      · simp only [C₁', mem_compl, mem_insert, mem_map, Function.Embedding.coeFn_mk,
          Sum.inr.injEq, false_or, S₁, S₂, extract, mem_filter, mem_univ, true_and,
          exists_eq_right, reduceCtorEq]
        constructor
        · intro hnot
          have hu : e.1 ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ e.1
          rcases mem_union.mp hu with h1 | h2
          · exact absurd h1 hnot
          · exact h2
        · intro h2 h1
          exact Finset.disjoint_left.mp hord.1 h1 h2
    have h1' : G'.IsHamiltonCycle C₁' :=
      (hham_equiv e₁ e₂ hv₁ hv₂ u₁ u₂ rfl rfl 0 rfl hf₁_deg h12 S₁).mp (hC₁_eq ▸ hord.2.2.1)
    have h2' : G'.IsHamiltonCycle C₁'ᶜ := by
      rw [hC₁'c_eq]
      exact (hham_equiv e₃ e₄ hv₃ hv₄ u₃ u₄ rfl rfl 1 rfl hf₂_deg h34 S₂).mp (hC₂_eq ▸ hord.2.2.2)
    have hC₁'_mem : C₁' ∈ univ.filter fun C₁' : Finset (Sum (Fin 2) {e : E // v ∉ G.ends e}) =>
        G'.IsOrderedHamDecomp C₁' C₁'ᶜ ∧ f₁ ∈ C₁' ∧ f₂ ∈ C₁'ᶜ := by
      refine mem_filter.mpr ⟨mem_univ _, ⟨disjoint_compl_right, union_compl C₁', h1', h2'⟩,
        mem_insert_self f₁ _, ?_⟩
      rw [hC₁'c_eq]; exact mem_insert_self f₂ _
    refine ⟨C₁', hC₁'_mem, ?_⟩
    have hS1_eq : (univ.filter fun e : {e : E // v ∉ G.ends e} => Sum.inr e ∈ C₁') = S₁ := by
      ext e; simp [C₁', f₁]
    have hS2_eq : (univ.filter fun e : {e : E // v ∉ G.ends e} => Sum.inr e ∈ C₁'ᶜ) = S₂ := by
      ext e; rw [hC₁'c_eq]; simp [f₂]
    dsimp only
    rw [hS1_eq, hS2_eq, ← hC₁_eq, ← hC₂_eq]

/-- **Thomason Corollary 5.3**:
Every finite loopless 4-regular multigraph on at least 3 vertices has an even number of unordered
Hamilton decompositions. -/
theorem thomason_even_total (G : Multigraph V E) (hreg : G.IsFourRegular)
    (hV : 3 ≤ Fintype.card V) :
    Even (univ.filter fun D : Sym2 (Finset E) => G.IsHamDecomp D).card := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hneV
  have hdeg4 : (G.incEdges univ v).card = 4 := hreg v
  obtain ⟨e₁, he₁, hcard3⟩ : ∃ e₁ ∈ G.incEdges univ v, ((G.incEdges univ v).erase e₁).card = 3 := by
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.incEdges univ v).card)
    exact ⟨e₁, he₁, by have := card_erase_add_one he₁; omega⟩
  obtain ⟨e₂, he₂', hcard2⟩ : ∃ e₂ ∈ (G.incEdges univ v).erase e₁,
      (((G.incEdges univ v).erase e₁).erase e₂).card = 2 := by
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp (by omega : 0 < ((G.incEdges univ v).erase e₁).card)
    exact ⟨e₂, he₂, by have := card_erase_add_one he₂; omega⟩
  obtain ⟨e₃, e₄, h34, hpair⟩ := Finset.card_eq_two.mp hcard2
  have h12 : e₁ ≠ e₂ := (mem_erase.mp he₂').1.symm
  have he₃' : e₃ ∈ ((G.incEdges univ v).erase e₁).erase e₂ := by rw [hpair]; simp
  have he₄' : e₄ ∈ ((G.incEdges univ v).erase e₁).erase e₂ := by rw [hpair]; simp
  have h23 : e₂ ≠ e₃ := (mem_erase.mp he₃').1.symm
  have h24 : e₂ ≠ e₄ := (mem_erase.mp he₄').1.symm
  have h13 : e₁ ≠ e₃ := (mem_erase.mp (mem_of_mem_erase he₃')).1.symm
  have h14 : e₁ ≠ e₄ := (mem_erase.mp (mem_of_mem_erase he₄')).1.symm
  have hinc : G.incEdges univ v = {e₁, e₂, e₃, e₄} := by
    have h1 := insert_erase he₁
    have h2 := insert_erase he₂'
    rw [hpair] at h2
    rw [← h1, ← h2]
  let S (ea eb ec ed : E) : Finset (Sym2 (Finset E)) :=
    univ.filter fun D => G.IsHamDecomp D ∧
      ∃ C₁ C₂, D = s(C₁, C₂) ∧ ea ∈ C₁ ∧ eb ∈ C₁ ∧ ec ∈ C₂ ∧ ed ∈ C₂
  have hS12 : Even (S e₁ e₂ e₃ e₄).card :=
    G.thomason_even_vertexSplit hreg hV v hinc h12 h13 h14 h23 h24 h34
  have hinc13 : G.incEdges univ v = {e₁, e₃, e₂, e₄} := by
    rw [hinc]; ext e; simp only [mem_insert, mem_singleton]; tauto
  have hS13 : Even (S e₁ e₃ e₂ e₄).card :=
    G.thomason_even_vertexSplit hreg hV v hinc13 h13 h12 h14 h23.symm h34 h24
  have hinc14 : G.incEdges univ v = {e₁, e₄, e₂, e₃} := by
    rw [hinc]; ext e; simp only [mem_insert, mem_singleton]; tauto
  have hS14 : Even (S e₁ e₄ e₂ e₃).card :=
    G.thomason_even_vertexSplit hreg hV v hinc14 h14 h12 h13 h24.symm h34.symm h23
  have hd12_13 : Disjoint (S e₁ e₂ e₃ e₄) (S e₁ e₃ e₂ e₄) := by
    rw [Finset.disjoint_left]
    intro D hA hB
    rcases (mem_filter.mp hA).2 with ⟨hHam, C₁, C₂, hDeq, h1, _, h3, _⟩
    subst hDeq
    rcases (mem_filter.mp hB).2 with ⟨_, D₁, D₂, hEq, g1, g3, _, _⟩
    have hord : G.IsOrderedHamDecomp C₁ C₂ := hHam
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 g3 h3
    · exact Finset.disjoint_left.mp hord.1 h1 g1
  have hd12_14 : Disjoint (S e₁ e₂ e₃ e₄) (S e₁ e₄ e₂ e₃) := by
    rw [Finset.disjoint_left]
    intro D hA hB
    rcases (mem_filter.mp hA).2 with ⟨hHam, C₁, C₂, hDeq, h1, _, _, h4⟩
    subst hDeq
    rcases (mem_filter.mp hB).2 with ⟨_, D₁, D₂, hEq, g1, g4, _, _⟩
    have hord : G.IsOrderedHamDecomp C₁ C₂ := hHam
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 g4 h4
    · exact Finset.disjoint_left.mp hord.1 h1 g1
  have hd13_14 : Disjoint (S e₁ e₃ e₂ e₄) (S e₁ e₄ e₂ e₃) := by
    rw [Finset.disjoint_left]
    intro D hA hB
    rcases (mem_filter.mp hA).2 with ⟨hHam, C₁, C₂, hDeq, h1, _, _, h4⟩
    subst hDeq
    rcases (mem_filter.mp hB).2 with ⟨_, D₁, D₂, hEq, g1, g4, _, _⟩
    have hord : G.IsOrderedHamDecomp C₁ C₂ := hHam
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 g4 h4
    · exact Finset.disjoint_left.mp hord.1 h1 g1
  have hunion : (univ.filter fun D : Sym2 (Finset E) => G.IsHamDecomp D) =
      S e₁ e₂ e₃ e₄ ∪ (S e₁ e₃ e₂ e₄ ∪ S e₁ e₄ e₂ e₃) := by
    ext D
    simp only [mem_filter, mem_univ, true_and, mem_union, S]
    constructor
    · intro hD
      induction D using Sym2.ind with
      | _ A B =>
        have hord : G.IsOrderedHamDecomp A B := hD
        have hpart : ∀ (C₁ C₂ : Finset E), s(A, B) = s(C₁, C₂) →
            G.IsOrderedHamDecomp C₁ C₂ → e₁ ∈ C₁ →
            (∃ X Y, s(A, B) = s(X, Y) ∧ e₁ ∈ X ∧ e₂ ∈ X ∧ e₃ ∈ Y ∧ e₄ ∈ Y) ∨
            (∃ X Y, s(A, B) = s(X, Y) ∧ e₁ ∈ X ∧ e₃ ∈ X ∧ e₂ ∈ Y ∧ e₄ ∈ Y) ∨
            (∃ X Y, s(A, B) = s(X, Y) ∧ e₁ ∈ X ∧ e₄ ∈ X ∧ e₂ ∈ Y ∧ e₃ ∈ Y) := by
          intro C₁ C₂ hEq ho he₁C1
          have hmem : ∀ e, e ∈ ({e₁, e₂, e₃, e₄} : Finset E) → e ∈ C₁ ∨ e ∈ C₂ := fun e _ => by
            have hu : e ∈ C₁ ∪ C₂ := by rw [ho.2.1]; exact mem_univ e
            exact mem_union.mp hu
          have hv_mem : ∀ e ∈ ({e₁, e₂, e₃, e₄} : Finset E), v ∈ G.ends e := fun e he =>
            (mem_incEdges.mp (by rw [hinc]; exact he)).2
          have hcard1 : (G.incEdges C₁ v).card = 2 := ho.2.2.1.2 v
          have hcard2 : (G.incEdges C₂ v).card = 2 := ho.2.2.2.2 v
          by_cases h2 : e₂ ∈ C₁
          · have h3 : e₃ ∉ C₁ := by
              intro h3
              have hsub : ({e₁, e₂, e₃} : Finset E) ⊆ G.incEdges C₁ v := by
                intro x hx
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;>
                  exact mem_incEdges.mpr ⟨‹_›, hv_mem _ (by simp)⟩
              have hle := card_le_card hsub
              have hc3 : ({e₁, e₂, e₃} : Finset E).card = 3 := by
                rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
              omega
            have h4 : e₄ ∉ C₁ := by
              intro h4
              have hsub : ({e₁, e₂, e₄} : Finset E) ⊆ G.incEdges C₁ v := by
                intro x hx
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;>
                  exact mem_incEdges.mpr ⟨‹_›, hv_mem _ (by simp)⟩
              have hle := card_le_card hsub
              have hc3 : ({e₁, e₂, e₄} : Finset E).card = 3 := by
                rw [card_insert_of_notMem (by simp [h12, h14]), card_pair h24]
              omega
            have h3C2 : e₃ ∈ C₂ := (hmem e₃ (by simp)).resolve_left h3
            have h4C2 : e₄ ∈ C₂ := (hmem e₄ (by simp)).resolve_left h4
            exact Or.inl ⟨C₁, C₂, hEq, he₁C1, h2, h3C2, h4C2⟩
          · have h2C2 : e₂ ∈ C₂ := (hmem e₂ (by simp)).resolve_left h2
            by_cases h3 : e₃ ∈ C₁
            · have h4 : e₄ ∉ C₁ := by
                intro h4
                have hsub : ({e₁, e₃, e₄} : Finset E) ⊆ G.incEdges C₁ v := by
                  intro x hx
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;>
                    exact mem_incEdges.mpr ⟨‹_›, hv_mem _ (by simp)⟩
                have hle := card_le_card hsub
                have hc3 : ({e₁, e₃, e₄} : Finset E).card = 3 := by
                  rw [card_insert_of_notMem (by simp [h13, h14]), card_pair h34]
                omega
              have h4C2 : e₄ ∈ C₂ := (hmem e₄ (by simp)).resolve_left h4
              exact Or.inr (Or.inl ⟨C₁, C₂, hEq, he₁C1, h3, h2C2, h4C2⟩)
            · have h3C2 : e₃ ∈ C₂ := (hmem e₃ (by simp)).resolve_left h3
              have h4 : e₄ ∈ C₁ := by
                by_contra h4not
                have h4C2 : e₄ ∈ C₂ := (hmem e₄ (by simp)).resolve_left h4not
                have hsub : ({e₂, e₃, e₄} : Finset E) ⊆ G.incEdges C₂ v := by
                  intro x hx
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;>
                    exact mem_incEdges.mpr ⟨‹_›, hv_mem _ (by simp)⟩
                have hle := card_le_card hsub
                have hc3 : ({e₂, e₃, e₄} : Finset E).card = 3 := by
                  rw [card_insert_of_notMem (by simp [h23, h24]), card_pair h34]
                omega
              exact Or.inr (Or.inr ⟨C₁, C₂, hEq, he₁C1, h4, h2C2, h3C2⟩)
        have he1_union : e₁ ∈ A ∪ B := by rw [hord.2.1]; exact mem_univ e₁
        rcases mem_union.mp he1_union with h1A | h1B
        · rcases hpart A B rfl hord h1A with h | h | h
          · exact Or.inl ⟨hD, h⟩
          · exact Or.inr (Or.inl ⟨hD, h⟩)
          · exact Or.inr (Or.inr ⟨hD, h⟩)
        · have hord_sw : G.IsOrderedHamDecomp B A :=
            ⟨hord.1.symm, by rw [union_comm]; exact hord.2.1, hord.2.2.2, hord.2.2.1⟩
          rcases hpart B A Sym2.eq_swap hord_sw h1B with h | h | h
          · exact Or.inl ⟨hD, h⟩
          · exact Or.inr (Or.inl ⟨hD, h⟩)
          · exact Or.inr (Or.inr ⟨hD, h⟩)
    · rintro (⟨hD, _⟩ | ⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD
  rw [hunion, card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12_13, hd12_14⟩),
    card_union_of_disjoint hd13_14]
  exact hS12.add (hS13.add hS14)

/-- **Thomason Corollary 5.4**:
In any finite loopless 4-regular multigraph `G` with `3 ≤ |V|`, for any two distinct edges
`e₁ ≠ e₂`, the number of unordered Hamilton decompositions placing `e₁` and `e₂` in the same cycle
is even. -/
theorem thomason_even_same (G : Multigraph V E) (hreg : G.IsFourRegular)
    (hV : 3 ≤ Fintype.card V) {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    Even (univ.filter fun D : Sym2 (Finset E) =>
      G.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁).card := by
  let S_all := univ.filter fun D : Sym2 (Finset E) => G.IsHamDecomp D
  let S_same := univ.filter fun D : Sym2 (Finset E) =>
    G.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₁
  let S_diff := univ.filter fun D : Sym2 (Finset E) =>
    G.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ e₁ ∈ C₁ ∧ e₂ ∈ C₂
  have hdisj : Disjoint S_same S_diff := by
    rw [Finset.disjoint_left]
    intro D hA hB
    rcases (mem_filter.mp hA).2 with ⟨hHam, C₁, C₂, hDeq, h1, h2⟩
    subst hDeq
    rcases (mem_filter.mp hB).2 with ⟨_, D₁, D₂, hEq, g1, g2⟩
    have hord : G.IsOrderedHamDecomp C₁ C₂ := hHam
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 h2 g2
    · exact Finset.disjoint_left.mp hord.1 h1 g1
  have hunion : S_all = S_same ∪ S_diff := by
    ext D
    simp only [S_all, S_same, S_diff, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro hD
      induction D using Sym2.ind with
      | _ A B =>
        have hord : G.IsOrderedHamDecomp A B := hD
        have h1 : e₁ ∈ A ∪ B := by rw [hord.2.1]; exact mem_univ e₁
        have h2 : e₂ ∈ A ∪ B := by rw [hord.2.1]; exact mem_univ e₂
        rcases mem_union.mp h1 with h1A | h1B <;> rcases mem_union.mp h2 with h2A | h2B
        · exact Or.inl ⟨hD, A, B, rfl, h1A, h2A⟩
        · exact Or.inr ⟨hD, A, B, rfl, h1A, h2B⟩
        · exact Or.inr ⟨hD, B, A, Sym2.eq_swap, h1B, h2A⟩
        · exact Or.inl ⟨hD, B, A, Sym2.eq_swap, h1B, h2B⟩
    · rintro (⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD
  have hall_even : Even S_all.card := G.thomason_even_total hreg hV
  have hdiff_even : Even S_diff.card := G.thomason_even_diff hreg hne
  change Even S_same.card
  rw [hunion, card_union_of_disjoint hdisj] at hall_even
  rcases hall_even with ⟨m, hm⟩
  rcases hdiff_even with ⟨d, hd⟩
  refine ⟨m - d, ?_⟩
  omega

/-! ### Existential second-decomposition corollaries -/

/-- Any member of an even-cardinality finite set has a distinct partner in the same set. -/
lemma exists_ne_of_mem_of_even_card {α : Type*} {S : Finset α} {x : α}
    (hx : x ∈ S) (heven : Even S.card) : ∃ y ∈ S, y ≠ x := by
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
  rcases heven with ⟨k, hk⟩
  have hge2 : 2 ≤ S.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  by_cases hax : a = x
  · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
  · exact ⟨a, ha, hax⟩

/-- Given a Hamilton decomposition placing `e₁ ≠ e₂` in different cycles, there exists a second
unordered Hamilton decomposition also placing `e₁` and `e₂` in different cycles. -/
theorem exists_second_hamDecomp_diff (G : Multigraph V E) (hreg : G.IsFourRegular)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) {C₁ C₂ : Finset E}
    (hD : G.IsOrderedHamDecomp C₁ C₂) (he₁ : e₁ ∈ C₁) (he₂ : e₂ ∈ C₂) :
    ∃ D₁ D₂ : Finset E, G.IsOrderedHamDecomp D₁ D₂ ∧ e₁ ∈ D₁ ∧ e₂ ∈ D₂ ∧
      s(D₁, D₂) ≠ s(C₁, C₂) := by
  let S := univ.filter fun D : Sym2 (Finset E) =>
    G.IsHamDecomp D ∧ ∃ A B, D = s(A, B) ∧ e₁ ∈ A ∧ e₂ ∈ B
  have hmem : s(C₁, C₂) ∈ S := mem_filter.mpr ⟨mem_univ _, hD, C₁, C₂, rfl, he₁, he₂⟩
  obtain ⟨D', hD'mem, hD'ne⟩ := exists_ne_of_mem_of_even_card hmem (G.thomason_even_diff hreg hne)
  rcases (mem_filter.mp hD'mem).2 with ⟨hHam, D₁, D₂, hDeq, h1, h2⟩
  subst hDeq
  exact ⟨D₁, D₂, hHam, h1, h2, hD'ne⟩

/-- Given a Hamilton decomposition on `3 ≤ |V|` placing `e₁ ≠ e₂` in the same cycle, there exists a
second unordered Hamilton decomposition also placing `e₁` and `e₂` in the same cycle. -/
theorem exists_second_hamDecomp_same (G : Multigraph V E) (hreg : G.IsFourRegular)
    (hV : 3 ≤ Fintype.card V) {e₁ e₂ : E} (hne : e₁ ≠ e₂) {C₁ C₂ : Finset E}
    (hD : G.IsOrderedHamDecomp C₁ C₂) (he₁ : e₁ ∈ C₁) (he₂ : e₂ ∈ C₁) :
    ∃ D₁ D₂ : Finset E, G.IsOrderedHamDecomp D₁ D₂ ∧ e₁ ∈ D₁ ∧ e₂ ∈ D₁ ∧
      s(D₁, D₂) ≠ s(C₁, C₂) := by
  let S := univ.filter fun D : Sym2 (Finset E) =>
    G.IsHamDecomp D ∧ ∃ A B, D = s(A, B) ∧ e₁ ∈ A ∧ e₂ ∈ A
  have hmem : s(C₁, C₂) ∈ S := mem_filter.mpr ⟨mem_univ _, hD, C₁, C₂, rfl, he₁, he₂⟩
  obtain ⟨D', hD'mem, hD'ne⟩ := exists_ne_of_mem_of_even_card hmem (G.thomason_even_same hreg hV hne)
  rcases (mem_filter.mp hD'mem).2 with ⟨hHam, D₁, D₂, hDeq, h1, h2⟩
  subst hDeq
  exact ⟨D₁, D₂, hHam, h1, h2, hD'ne⟩

/-- Given any Hamilton decomposition on `3 ≤ |V|`, there exists a second unordered Hamilton
decomposition. -/
theorem exists_second_hamDecomp (G : Multigraph V E) (hreg : G.IsFourRegular)
    (hV : 3 ≤ Fintype.card V) {C₁ C₂ : Finset E} (hD : G.IsOrderedHamDecomp C₁ C₂) :
    ∃ D₁ D₂ : Finset E, G.IsOrderedHamDecomp D₁ D₂ ∧ s(D₁, D₂) ≠ s(C₁, C₂) := by
  let S := univ.filter fun D : Sym2 (Finset E) => G.IsHamDecomp D
  have hmem : s(C₁, C₂) ∈ S := mem_filter.mpr ⟨mem_univ _, hD⟩
  obtain ⟨D', hD'mem, hD'ne⟩ := exists_ne_of_mem_of_even_card hmem (G.thomason_even_total hreg hV)
  induction D' using Sym2.ind with
  | _ D₁ D₂ =>
    exact ⟨D₁, D₂, (mem_filter.mp hD'mem).2, hD'ne⟩

end Thomason

end Multigraph

end Sheehan
