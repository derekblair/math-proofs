import MathProofs.Sheehan.PortCut

/-!
# The Six-Cut Two-Cycle Sheehan Theorem

This module proves the unconditional **Six-Cut Two-Cycle Sheehan Theorem** on finite simple
4-regular graphs (allowing coincident cut-edge endpoints):

- `sixCut_twoCycle_second_hamilton`: Let `G` be a finite simple 4-regular graph with a specified
  Hamilton cycle `R`, and suppose `G \ R` decomposes into two complementary cycles `B_X` on `X`
  and `B_Y` on `Xᶜ` joined by exactly 6 cut edges. Then either `G` has a second Hamilton cycle
  using all 6 cut edges, or at least 9 distinct 2-element subsets of the 6 cut edges are each the
  exact cut-edge set of a Hamilton cycle of `G`.
- `sixCut_twoCycle_exists_second`: Immediate corollary giving a second Hamilton cycle `H ≠ R`
  under the same hypotheses.

The proof combines:
1. A fast kernel-checked finite matching table over the 15 perfect matchings of `Fin 6` (all 128
   valid affine parity profiles give support size exactly 12, so two sides intersect in at least
   `12 + 12 - 15 = 9` pairs).
2. `PerfMatch.exists_perm_canonical_fin6` to normalize any connected reference pair `(P_X, P_Y)`.
3. Loopless multigraph completion (`Multigraph.completeSide`) and Thomason's same-cycle pair
   parity (`Multigraph.thomason_even_same`), observing that any matching with a loop at coincident
   ports automatically has odd-parity count `A(M) = 0`.
4. Exact 1-path extraction (`Multigraph.completeSide_subset_isPathCover`) and 2-crossing splicing
   (`splice_pathCovers`).
-/

open Finset
open scoped Classical

namespace Sheehan

/-! ### Cycle predicate on a vertex subset -/

section CycleOn

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `B` is a spanning cycle on the vertex subset `X` inside `G`. -/
def IsCycleOn (G : SimpleGraph V) (X : Finset V) (B : Finset (Sym2 V)) : Prop :=
  X.Nonempty ∧
  B ⊆ internalEdges G X ∧
  (∀ u ∈ X, ∀ v ∈ X, (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Reachable u v) ∧
  (∀ v ∈ X, edgeSetDeg B v = 2)

lemma IsCycleOn.isHamiltonCycle_side {G : SimpleGraph V} {B E_X : Finset (Sym2 V)}
    {X_v : Finset V} {hsub : E_X ⊆ internalEdges G X_v} (v₀ : {v : V // v ∈ X_v})
    (hB : IsCycleOn G X_v B) (hBE : B ⊆ E_X) :
    (sideMultigraph G X_v E_X hsub v₀).IsHamiltonCycle (univ.filter fun e => e.1 ∈ B) := by
  set S : Finset {e : Sym2 V // e ∈ E_X} := univ.filter fun e => e.1 ∈ B
  have hSmap : S.map ⟨Subtype.val, Subtype.val_injective⟩ = B := by
    ext e
    simp only [mem_map, S, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨x, hxB, hxe⟩ => hxe ▸ hxB, fun heB => ⟨⟨e, hBE heB⟩, heB, rfl⟩⟩
  refine ⟨?_, fun x => ?_⟩
  · have : Nonempty {v : V // v ∈ X_v} := ⟨v₀⟩
    refine ⟨fun x y => ?_⟩
    rcases hB.2.2.1 x.1 x.2 y.1 y.2 with ⟨w⟩
    have hlift : ∀ {a b : V} (q : (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Walk a b)
        (ha : a ∈ X_v) (hb : b ∈ X_v),
        ((sideMultigraph G X_v E_X hsub v₀).toSimpleGraph S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact .refl _
      | @cons u v z huv _ ih =>
        intro hu hz
        have heB : s(u, v) ∈ B := by rw [SimpleGraph.fromEdgeSet_adj] at huv; exact huv.1
        have heI := hB.2.1 heB
        have hv : v ∈ X_v := (mem_filter.mp heI).2 v (by simp)
        let e' : {e : Sym2 V // e ∈ E_X} := ⟨s(u, v), hBE heB⟩
        have hadj : ((sideMultigraph G X_v E_X hsub v₀).toSimpleGraph S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
          refine ⟨e', mem_filter.mpr ⟨mem_univ _, heB⟩, ?_⟩
          change (s(u, v)).map _ = _
          change s((if hx : u ∈ X_v then ⟨u, hx⟩ else v₀ : {v : V // v ∈ X_v}),
            (if hx : v ∈ X_v then ⟨v, hx⟩ else v₀ : {v : V // v ∈ X_v})) = _
          simp [hu, hv]
        exact hadj.reachable.trans (ih hv hz)
    exact hlift w x.2 y.2
  · rw [sideMultigraph_deg, hSmap]
    exact hB.2.2.2 x.1 x.2

lemma IsCycleOn.card_ge_three {G : SimpleGraph V} {X : Finset V} {B : Finset (Sym2 V)}
    (hB : IsCycleOn G X B) : 3 ≤ X.card := by
  obtain ⟨v, hvX⟩ := hB.1
  have hdeg2 : (B.filter fun e => v ∈ e).card = 2 := hB.2.2.2 v hvX
  obtain ⟨e₁, e₂, h12, hpair⟩ := Finset.card_eq_two.mp hdeg2
  have he₁ : e₁ ∈ B.filter fun e => v ∈ e := by rw [hpair]; simp
  have he₂ : e₂ ∈ B.filter fun e => v ∈ e := by rw [hpair]; simp
  rcases mem_filter.mp he₁ with ⟨he₁B, hv₁⟩
  rcases mem_filter.mp he₂ with ⟨he₂B, hv₂⟩
  have he₁I := hB.2.1 he₁B
  have he₂I := hB.2.1 he₂B
  have he₁G : e₁ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he₁I).1
  have he₂G : e₂ ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he₂I).1
  let u₁ := (Multigraph.ofSimpleGraph G).other ⟨e₁, he₁G⟩ v hv₁
  let u₂ := (Multigraph.ofSimpleGraph G).other ⟨e₂, he₂G⟩ v hv₂
  have hu₁v : u₁ ≠ v := (Multigraph.ofSimpleGraph G).other_ne ⟨e₁, he₁G⟩ v hv₁
  have hu₂v : u₂ ≠ v := (Multigraph.ofSimpleGraph G).other_ne ⟨e₂, he₂G⟩ v hv₂
  have hu₁₂ : u₁ ≠ u₂ := by
    intro hEq
    have h1 := (Multigraph.ofSimpleGraph G).ends_eq_mk_other ⟨e₁, he₁G⟩ v hv₁
    have h2 := (Multigraph.ofSimpleGraph G).ends_eq_mk_other ⟨e₂, he₂G⟩ v hv₂
    change e₁ = s(v, u₁) at h1; change e₂ = s(v, u₂) at h2
    exact h12 (h1.trans (hEq ▸ h2.symm))
  have hu₁X : u₁ ∈ X := (mem_filter.mp he₁I).2 u₁ ((Multigraph.ofSimpleGraph G).other_mem ⟨e₁, he₁G⟩ v hv₁)
  have hu₂X : u₂ ∈ X := (mem_filter.mp he₂I).2 u₂ ((Multigraph.ofSimpleGraph G).other_mem ⟨e₂, he₂G⟩ v hv₂)
  have hsub : ({v, u₁, u₂} : Finset V) ⊆ X := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle := card_le_card hsub
  have hc3 : ({v, u₁, u₂} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hu₁v.symm, hu₂v.symm]), card_pair hu₁₂]
  omega

/-- In a 4-regular simple graph with Hamilton cycle `R` and disjoint complementary cycles `B_X` on
`X` and `B_Y` on `Xᶜ`, `R ∪ B_X ∪ B_Y = G.edgeFinset` and `cutEdges G X ⊆ R`. -/
lemma twoCycle_decomp_edges (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    {R B_X B_Y : Finset (Sym2 V)} {X : Finset V}
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y) :
    R ∪ B_X ∪ B_Y = G.edgeFinset ∧
    cutEdges G X ⊆ R ∧
    (∀ v : V, v ∈ X →
      edgeSetDeg (internalEdges G X) v + edgeSetDeg (cutEdges G X) v = 4) ∧
    (∀ v : V, v ∈ Xᶜ →
      edgeSetDeg (internalEdges G Xᶜ) v + edgeSetDeg (cutEdges G X) v = 4) ∧
    (internalEdges G X) \ B_X = R ∩ internalEdges G X ∧
    (internalEdges G Xᶜ) \ B_Y = R ∩ internalEdges G Xᶜ := by
  have hdisjXY : Disjoint B_X B_Y := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have heI := hBX.2.1 h1
    have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heI).1
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heG⟩ with ⟨a, _, _, hend⟩
    change e = s(a, _) at hend
    have haX := (mem_filter.mp heI).2 a (by simp [hend])
    have haY := (mem_filter.mp (hBY.2.1 h2)).2 a (by simp [hend])
    exact (mem_compl.mp haY) haX
  have hsub_G : R ∪ B_X ∪ B_Y ⊆ G.edgeFinset := by
    intro e he
    rcases mem_union.mp he with h1 | hY
    · rcases mem_union.mp h1 with hRe | hX
      · exact SimpleGraph.mem_edgeFinset.mpr (hR.1 e hRe)
      · exact (mem_filter.mp (hBX.2.1 hX)).1
    · exact (mem_filter.mp (hBY.2.1 hY)).1
  have hdeg_union : ∀ v : V, edgeSetDeg (R ∪ B_X ∪ B_Y) v = 4 := by
    intro v
    unfold edgeSetDeg
    rw [filter_union, card_union_of_disjoint
        ((Finset.disjoint_union_left.mpr ⟨hdisjY, hdisjXY⟩).mono
          (filter_subset _ _) (filter_subset _ _)),
      filter_union, card_union_of_disjoint (hdisjX.mono (filter_subset _ _) (filter_subset _ _))]
    have hR2 : (R.filter fun e => v ∈ e).card = 2 := hR.2.2 v
    by_cases hv : v ∈ X
    · have hX2 : (B_X.filter fun e => v ∈ e).card = 2 := hBX.2.2.2 v hv
      have hY0 : (B_Y.filter fun e => v ∈ e).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he hve; exact (mem_compl.mp ((mem_filter.mp (hBY.2.1 he)).2 v hve)) hv
      omega
    · have hvY : v ∈ Xᶜ := mem_compl.mpr hv
      have hY2 : (B_Y.filter fun e => v ∈ e).card = 2 := hBY.2.2.2 v hvY
      have hX0 : (B_X.filter fun e => v ∈ e).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e he hve; exact hv ((mem_filter.mp (hBX.2.1 he)).2 v hve)
      omega
  have hunion : R ∪ B_X ∪ B_Y = G.edgeFinset := by
    by_contra hne
    have hssub : R ∪ B_X ∪ B_Y ⊂ G.edgeFinset := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_G, hne⟩
    obtain ⟨e, heG, henot⟩ := Finset.exists_of_ssubset hssub
    have he_set : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heG
    rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, he_set⟩ with ⟨v, _, _, hend⟩
    change e = s(v, _) at hend
    have hv_in : v ∈ e := by simp [hend]
    have hlt : edgeSetDeg (R ∪ B_X ∪ B_Y) v < edgeSetDeg G.edgeFinset v := by
      unfold edgeSetDeg
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset_filter _ hsub_G, ?_⟩)
      intro hEq
      have hm : e ∈ (R ∪ B_X ∪ B_Y).filter fun e => v ∈ e := by
        rw [hEq]; exact mem_filter.mpr ⟨heG, hv_in⟩
      exact henot (mem_filter.mp hm).1
    rw [hdeg_union v, edgeSetDeg_edgeFinset, hreg v] at hlt
    omega
  have hcut_sub : cutEdges G X ⊆ R := by
    intro e he
    have heF : e ∈ G.edgeFinset := (mem_filter.mp he).1
    rw [← hunion] at heF
    rcases (mem_filter.mp he).2 with ⟨⟨x, hxX, hxe⟩, ⟨y, hyY, hye⟩⟩
    rcases mem_union.mp heF with h1 | hY
    · rcases mem_union.mp h1 with hRe | hX
      · exact hRe
      · exact absurd ((mem_filter.mp (hBX.2.1 hX)).2 y hye) (mem_compl.mp hyY)
    · exact absurd hxX (mem_compl.mp ((mem_filter.mp (hBY.2.1 hY)).2 x hxe))
  have hdeg_side : ∀ (Z : Finset V) (v : V), v ∈ Z →
      edgeSetDeg (internalEdges G Z) v + edgeSetDeg (cutEdges G Z) v = 4 := by
    intro Z v hvZ
    unfold edgeSetDeg
    have hdisj : Disjoint ((internalEdges G Z).filter fun e => v ∈ e)
        ((cutEdges G Z).filter fun e => v ∈ e) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases (mem_filter.mp (mem_filter.mp h2).1).2.2 with ⟨y, hyZc, hye⟩
      exact (mem_compl.mp hyZc) ((mem_filter.mp (mem_filter.mp h1).1).2 y hye)
    have hu : ((internalEdges G Z).filter fun e => v ∈ e) ∪
        ((cutEdges G Z).filter fun e => v ∈ e) = G.edgeFinset.filter fun e => v ∈ e := by
      ext e
      simp only [mem_union, mem_filter, internalEdges, cutEdges]
      constructor
      · rintro (⟨⟨heG, _⟩, hv⟩ | ⟨⟨heG, _⟩, hv⟩) <;> exact ⟨heG, hv⟩
      · rintro ⟨heG, hv⟩
        have heS : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heG
        rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heS⟩ with ⟨a, b, _, hend⟩
        change e = s(a, b) at hend
        have hvab : v = a ∨ v = b := by rw [hend, Sym2.mem_iff] at hv; exact hv
        by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
        · left; refine ⟨⟨heG, fun y hy => ?_⟩, hv⟩
          rw [hend, Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;> assumption
        · right; exact ⟨⟨heG, ⟨a, ha, by simp [hend]⟩, ⟨b, mem_compl.mpr hb, by simp [hend]⟩⟩, hv⟩
        · right; exact ⟨⟨heG, ⟨b, hb, by simp [hend]⟩, ⟨a, mem_compl.mpr ha, by simp [hend]⟩⟩, hv⟩
        · rcases hvab with rfl | rfl <;> contradiction
    rw [← card_union_of_disjoint hdisj, hu]
    change edgeSetDeg G.edgeFinset v = 4
    rw [edgeSetDeg_edgeFinset, hreg v]
  have hcut_sym : cutEdges G Xᶜ = cutEdges G X := by
    ext e; simp only [cutEdges, mem_filter, compl_compl]; tauto
  have hsdiffX : (internalEdges G X) \ B_X = R ∩ internalEdges G X := by
    ext e
    simp only [mem_sdiff, mem_inter]
    constructor
    · rintro ⟨heI, heNotBX⟩
      have heF : e ∈ G.edgeFinset := (mem_filter.mp heI).1
      rw [← hunion] at heF
      refine ⟨?_, heI⟩
      rcases mem_union.mp heF with h1 | hY
      · exact (mem_union.mp h1).resolve_right heNotBX
      · exfalso
        have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heI).1
        rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heG⟩ with ⟨a, _, _, hend⟩
        change e = s(a, _) at hend
        exact (mem_compl.mp ((mem_filter.mp (hBY.2.1 hY)).2 a (by simp [hend])))
          ((mem_filter.mp heI).2 a (by simp [hend]))
    · rintro ⟨heR, heI⟩
      exact ⟨heI, fun hm => Finset.disjoint_left.mp hdisjX heR hm⟩
  have hsdiffY : (internalEdges G Xᶜ) \ B_Y = R ∩ internalEdges G Xᶜ := by
    ext e
    simp only [mem_sdiff, mem_inter]
    constructor
    · rintro ⟨heI, heNotBY⟩
      have heF : e ∈ G.edgeFinset := (mem_filter.mp heI).1
      rw [← hunion] at heF
      refine ⟨?_, heI⟩
      rcases mem_union.mp heF with h1 | hY
      · rcases mem_union.mp h1 with hRe | hX
        · exact hRe
        · exfalso
          have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heI).1
          rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heG⟩ with ⟨a, _, _, hend⟩
          change e = s(a, _) at hend
          exact (mem_compl.mp ((mem_filter.mp heI).2 a (by simp [hend])))
            ((mem_filter.mp (hBX.2.1 hX)).2 a (by simp [hend]))
      · exact absurd hY heNotBY
    · rintro ⟨heR, heI⟩
      exact ⟨heI, fun hm => Finset.disjoint_left.mp hdisjY heR hm⟩
  exact ⟨hunion, hcut_sub, hdeg_side X, fun v hv => hcut_sym ▸ hdeg_side Xᶜ v hv, hsdiffX, hsdiffY⟩

end CycleOn

/-! ### Fast kernel-checked 6-port matching table (15 matchings, 128 parity states) -/

namespace SixCutTable

/-- Explicit enumeration of all 15 perfect matchings on `Fin 6` (as `Fin 6 → Fin 6` maps).
Index 0 is `01|23|45` (`canFin6A`); index 1 is `02|14|35` (`canFin6B`). -/
def mate15 : Fin 15 → Fin 6 → Fin 6
  | 0  => fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 -- 01|23|45 (refA)
  | 1  => fun | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3 -- 02|14|35 (refB)
  | 2  => fun | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 -- 01|24|35
  | 3  => fun | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 -- 01|25|34
  | 4  => fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 5 | 5 => 4 -- 02|13|45
  | 5  => fun | 0 => 2 | 1 => 5 | 2 => 0 | 3 => 4 | 4 => 3 | 5 => 1 -- 02|15|34
  | 6  => fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | 5 => 4 -- 03|12|45
  | 7  => fun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 -- 03|14|25
  | 8  => fun | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 1 -- 03|15|24
  | 9  => fun | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 5 | 4 => 0 | 5 => 3 -- 04|12|35
  | 10 => fun | 0 => 4 | 1 => 3 | 2 => 5 | 3 => 1 | 4 => 0 | 5 => 2 -- 04|13|25
  | 11 => fun | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 1 -- 04|15|23
  | 12 => fun | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 0 -- 05|12|34
  | 13 => fun | 0 => 5 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 0 -- 05|13|24
  | 14 => fun | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0 -- 05|14|23

/-- Convert `Fin 15` index to a `PerfMatch 6`. -/
def pm15 (k : Fin 15) : PerfMatch 6 where
  mate := mate15 k
  invol := by revert k; decide
  ne_self := by revert k; decide

lemma pm15_injective : Function.Injective pm15 := by
  intro a b h
  have hm : mate15 a = mate15 b := congrArg PerfMatch.mate h
  have hdec : ∀ a b : Fin 15, (∀ i : Fin 6, mate15 a i = mate15 b i) → a = b := by decide
  exact hdec a b (fun i => congrFun hm i)

/-- Every `PerfMatch 6` appears in `pm15`. -/
lemma pm15_surjective : Function.Surjective pm15 := by
  intro μ
  -- Helper: given `i, j, k, l, m, n : Fin 6` forming 3 disjoint pairs, match `μ`.
  have hfin6 : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := fun ⟨v, hv⟩ => by
    by_cases h0 : v = 0; · exact Or.inl (Fin.ext h0)
    by_cases h1 : v = 1; · exact Or.inr (Or.inl (Fin.ext h1))
    by_cases h2 : v = 2; · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
    by_cases h3 : v = 3; · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h3))))
    by_cases h4 : v = 4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4)))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (show v = 5 by omega))))))
  have hmatch : ∀ (k : Fin 15) (a b c d e f : Fin 6),
      (∀ x : Fin 6, x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f) →
      (e ≠ f ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧ f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d) →
      μ.mate a = b → μ.mate c = d →
      mate15 k a = b → mate15 k b = a →
      mate15 k c = d → mate15 k d = c →
      mate15 k e = f → mate15 k f = e →
      pm15 k = μ := by
    intro k a b c d e f huniv hne_all hab hcd m1 m2 m3 m4 m5 m6
    have hba : μ.mate b = a := by rw [← hab, μ.invol]
    have hdc : μ.mate d = c := by rw [← hcd, μ.invol]
    have hef : μ.mate e = f := by
      rcases huniv (μ.mate e) with h | h | h | h | h | h
      · exfalso; have := congrArg μ.mate h; rw [μ.invol, hab] at this; exact hne_all.2.2.1 this
      · exfalso; have := congrArg μ.mate h; rw [μ.invol, hba] at this; exact hne_all.2.1 this
      · exfalso; have := congrArg μ.mate h; rw [μ.invol, hcd] at this; exact hne_all.2.2.2.2.1 this
      · exfalso; have := congrArg μ.mate h; rw [μ.invol, hdc] at this; exact hne_all.2.2.2.1 this
      · exact absurd h (μ.ne_self e)
      · exact h
    have hfe : μ.mate f = e := by rw [← hef, μ.invol]
    apply PerfMatch.ext; funext x
    rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact m1.trans hab.symm
    · exact m2.trans hba.symm
    · exact m3.trans hcd.symm
    · exact m4.trans hdc.symm
    · exact m5.trans hef.symm
    · exact m6.trans hfe.symm
  -- Branch on `μ.mate 0` (5 choices) and then the smallest remaining vertex (3 choices).
  rcases hfin6 (μ.mate 0) with h0 | h0 | h0 | h0 | h0 | h0
  · exact absurd h0 (μ.ne_self 0)
  · rcases hfin6 (μ.mate 2) with h2 | h2 | h2 | h2 | h2 | h2
    · exfalso; have := congrArg μ.mate h2; rw [μ.invol, h0] at this; exact nomatch this
    · exfalso; have := congrArg μ.mate h2; rw [μ.invol, ← h0, μ.invol] at this; exact nomatch this
    · exact absurd h2 (μ.ne_self 2)
    · exact ⟨0, hmatch 0 0 1 2 3 4 5 (by decide) (by decide) h0 h2 rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨2, hmatch 2 0 1 2 4 3 5 (by decide) (by decide) h0 h2 rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨3, hmatch 3 0 1 2 5 3 4 (by decide) (by decide) h0 h2 rfl rfl rfl rfl rfl rfl⟩
  · rcases hfin6 (μ.mate 1) with h1 | h1 | h1 | h1 | h1 | h1
    · exfalso; have := congrArg μ.mate h1; rw [μ.invol, h0] at this; exact nomatch this
    · exact absurd h1 (μ.ne_self 1)
    · exfalso; have := congrArg μ.mate h1; rw [μ.invol, ← h0, μ.invol] at this; exact nomatch this
    · exact ⟨4, hmatch 4 0 2 1 3 4 5 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨1, hmatch 1 0 2 1 4 3 5 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨5, hmatch 5 0 2 1 5 3 4 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
  · rcases hfin6 (μ.mate 1) with h1 | h1 | h1 | h1 | h1 | h1
    · exfalso; have := congrArg μ.mate h1; rw [μ.invol, h0] at this; exact nomatch this
    · exact absurd h1 (μ.ne_self 1)
    · exact ⟨6, hmatch 6 0 3 1 2 4 5 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
    · exfalso; have := congrArg μ.mate h1; rw [μ.invol, ← h0, μ.invol] at this; exact nomatch this
    · exact ⟨7, hmatch 7 0 3 1 4 2 5 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨8, hmatch 8 0 3 1 5 2 4 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
  · rcases hfin6 (μ.mate 1) with h1 | h1 | h1 | h1 | h1 | h1
    · exfalso; have := congrArg μ.mate h1; rw [μ.invol, h0] at this; exact nomatch this
    · exact absurd h1 (μ.ne_self 1)
    · exact ⟨9, hmatch 9 0 4 1 2 3 5 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨10, hmatch 10 0 4 1 3 2 5 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
    · exfalso; have := congrArg μ.mate h1; rw [μ.invol, ← h0, μ.invol] at this; exact nomatch this
    · exact ⟨11, hmatch 11 0 4 1 5 2 3 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
  · rcases hfin6 (μ.mate 1) with h1 | h1 | h1 | h1 | h1 | h1
    · exfalso; have := congrArg μ.mate h1; rw [μ.invol, h0] at this; exact nomatch this
    · exact absurd h1 (μ.ne_self 1)
    · exact ⟨12, hmatch 12 0 5 1 2 3 4 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨13, hmatch 13 0 5 1 3 2 4 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨14, hmatch 14 0 5 1 4 2 3 (by decide) (by decide) h0 h1 rfl rfl rfl rfl rfl rfl⟩
    · exfalso; have := congrArg μ.mate h1; rw [μ.invol, ← h0, μ.invol] at this; exact nomatch this

/-- Equiv between `Fin 15` and `PerfMatch 6`. -/
noncomputable def equivFin15 : Fin 15 ≃ PerfMatch 6 :=
  Equiv.ofBijective pm15 ⟨pm15_injective, pm15_surjective⟩

/-- Boolean disjointness (connected alternating union) on `Fin 15` matching indices. -/
def disj15 (a b : Fin 15) : Bool :=
  (List.finRange 6).all fun i => decide (mate15 a i ≠ mate15 b i)

lemma disj15_eq_true_iff (a b : Fin 15) :
    disj15 a b = true ↔ PerfMatch.MatchConnected (pm15 a) (pm15 b) := by
  rw [PerfMatch.matchConnected_fin6_iff]
  simp [disj15, pm15, List.all_eq_true]

/-- The 7 indices of matchings NOT connected to `refB = pm15 1` (i.e. sharing a pair with `refB`).
These are `{1, 2, 4, 5, 7, 9, 14}`. -/
def freeIdx : List (Fin 15) := [1, 2, 4, 5, 7, 9, 14]

lemma freeIdx_spec : ∀ k : Fin 15, (k ∈ freeIdx) ↔ disj15 k 1 = false := by decide

/-- Bitmask representation of the 15 pairs of `Fin 6`: pair `(a, b)` with `a < b` gets index `0..14`. -/
def pairBit (a b : Fin 6) : Nat :=
  let lo := min a.1 b.1
  let hi := max a.1 b.1
  match lo, hi with
  | 0, 1 => 1 <<< 0  | 0, 2 => 1 <<< 1  | 0, 3 => 1 <<< 2  | 0, 4 => 1 <<< 3  | 0, 5 => 1 <<< 4
  | 1, 2 => 1 <<< 5  | 1, 3 => 1 <<< 6  | 1, 4 => 1 <<< 7  | 1, 5 => 1 <<< 8
  | 2, 3 => 1 <<< 9  | 2, 4 => 1 <<< 10 | 2, 5 => 1 <<< 11
  | 3, 4 => 1 <<< 12 | 3, 5 => 1 <<< 13
  | 4, 5 => 1 <<< 14
  | _, _ => 0

/-- 15-bit pair mask of matching `k : Fin 15`. -/
def matchMask (k : Fin 15) : Nat :=
  (List.finRange 6).foldl (fun acc i => acc ||| pairBit i (mate15 k i)) 0

/-- Explicit 15-bit pair masks for the 15 matchings (for fast O(1) kernel checks). -/
def mask15 (k : Fin 15) : Nat :=
  match k with
  | 0  => (1 <<< 0) ||| (1 <<< 9)  ||| (1 <<< 14) -- 01|23|45
  | 1  => (1 <<< 1) ||| (1 <<< 7)  ||| (1 <<< 13) -- 02|14|35
  | 2  => (1 <<< 0) ||| (1 <<< 10) ||| (1 <<< 13) -- 01|24|35
  | 3  => (1 <<< 0) ||| (1 <<< 11) ||| (1 <<< 12) -- 01|25|34
  | 4  => (1 <<< 1) ||| (1 <<< 6)  ||| (1 <<< 14) -- 02|13|45
  | 5  => (1 <<< 1) ||| (1 <<< 8)  ||| (1 <<< 12) -- 02|15|34
  | 6  => (1 <<< 2) ||| (1 <<< 5)  ||| (1 <<< 14) -- 03|12|45
  | 7  => (1 <<< 2) ||| (1 <<< 7)  ||| (1 <<< 11) -- 03|14|25
  | 8  => (1 <<< 2) ||| (1 <<< 8)  ||| (1 <<< 10) -- 03|15|24
  | 9  => (1 <<< 3) ||| (1 <<< 5)  ||| (1 <<< 13) -- 04|12|35
  | 10 => (1 <<< 3) ||| (1 <<< 6)  ||| (1 <<< 11) -- 04|13|25
  | 11 => (1 <<< 3) ||| (1 <<< 8)  ||| (1 <<< 9)  -- 04|15|23
  | 12 => (1 <<< 4) ||| (1 <<< 5)  ||| (1 <<< 12) -- 05|12|34
  | 13 => (1 <<< 4) ||| (1 <<< 6)  ||| (1 <<< 10) -- 05|13|24
  | 14 => (1 <<< 4) ||| (1 <<< 7)  ||| (1 <<< 9)  -- 05|14|23

lemma mask15_eq_matchMask : ∀ k : Fin 15, mask15 k = matchMask k := by decide

/-- Popcount over the 15 low bits. -/
def pop15 (m : Nat) : Nat :=
  (List.range 15).foldl (fun acc b => acc + ((m >>> b) &&& 1)) 0

/-- Given a 7-bit assignment `bits : Fin 128` to the 7 free matchings `freeIdx`, compute the
15-bit mask of all pairs belonging to at least one matching `M` with odd `A(M)`. -/
def supportMask (bits : Fin 128) : Nat :=
  let active : List (Fin 15) :=
    0 :: (freeIdx.zipIdx.filterMap fun (idx, pos) =>
      if bits.1.testBit pos then some idx else none)
  (List.finRange 15).foldl (fun acc M =>
    let cnt := (active.filter fun P => disj15 P M).length
    if cnt % 2 == 1 then acc ||| mask15 M else acc) 0

/-- **Kernel-checked 6-cut support theorem**: for all 128 parity profiles `x : Fin 15 → Bool`
satisfying `x 0 = true` and `∀ k ≠ 0, disj15 k 1 = true → x k = false`, the union of pairs
from matchings `M` with odd `∑_{P : disj P M} x P` has cardinality **exactly 12**. -/
theorem all_128_support_eq_12 :
    (List.finRange 128).all (fun bits => pop15 (supportMask bits) == 12) = true := by
  decide

/-- Bridge from an arbitrary Boolean profile `x : PerfMatch 6 → Bool` (matching the canonical
reference pair `pm15 0, pm15 1`) to the `Finset (Sym2 (Fin 6))` of supported pairs. -/
theorem canonical_support_card_ge_twelve (x : PerfMatch 6 → Bool)
    (href : x (pm15 0) = true)
    (hother : ∀ μ : PerfMatch 6, μ ≠ pm15 0 → PerfMatch.MatchConnected μ (pm15 1) → x μ = false) :
    12 ≤ ((univ.filter fun M : PerfMatch 6 =>
      Odd (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P M ∧ x P = true).card).biUnion
      PerfMatch.pairs).card := by
  -- Encode `x` on the 7 free indices into `bits : Fin 128`.
  let b (pos : Nat) : Nat :=
    match freeIdx[pos]? with
    | some k => if x (pm15 k) then 1 <<< pos else 0
    | none => 0
  let bitsNat : Nat := b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6
  have hbits_lt : bitsNat < 128 := by
    have h0 : b 0 ≤ 1  := by cases h : x (pm15 1)  <;> simp [b, freeIdx, h]
    have h1 : b 1 ≤ 2  := by cases h : x (pm15 2)  <;> simp [b, freeIdx, h]
    have h2 : b 2 ≤ 4  := by cases h : x (pm15 4)  <;> simp [b, freeIdx, h]
    have h3 : b 3 ≤ 8  := by cases h : x (pm15 5)  <;> simp [b, freeIdx, h]
    have h4 : b 4 ≤ 16 := by cases h : x (pm15 7)  <;> simp [b, freeIdx, h]
    have h5 : b 5 ≤ 32 := by cases h : x (pm15 9)  <;> simp [b, freeIdx, h]
    have h6 : b 6 ≤ 64 := by cases h : x (pm15 14) <;> simp [b, freeIdx, h]
    dsimp only [bitsNat]; omega
  let bits : Fin 128 := ⟨bitsNat, hbits_lt⟩
  have hpop : pop15 (supportMask bits) = 12 := by
    have h := (List.all_eq_true.mp all_128_support_eq_12) bits (List.mem_finRange bits)
    exact beq_iff_eq.mp h
  -- Verify `bits.1.testBit pos = x (pm15 freeIdx[pos])` for `pos < 7`.
  have hbit_eq : ∀ pos : Fin 7, bits.1.testBit pos.1 = x (pm15 (freeIdx[pos.1]'(by simp [freeIdx]))) := by
    intro pos
    have htb : ∀ (c0 c1 c2 c3 c4 c5 c6 : Bool) (p : Fin 7),
        ((if c0 then 1 <<< 0 else 0) + (if c1 then 1 <<< 1 else 0) +
         (if c2 then 1 <<< 2 else 0) + (if c3 then 1 <<< 3 else 0) +
         (if c4 then 1 <<< 4 else 0) + (if c5 then 1 <<< 5 else 0) +
         (if c6 then 1 <<< 6 else 0)).testBit p.1 =
        match p.1 with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | _ => c6 := by
      decide
    have hspec := htb (x (pm15 1)) (x (pm15 2)) (x (pm15 4)) (x (pm15 5))
      (x (pm15 7)) (x (pm15 9)) (x (pm15 14)) pos
    have heq_bits : bits.1 =
        (if x (pm15 1) then 1 <<< 0 else 0) + (if x (pm15 2) then 1 <<< 1 else 0) +
        (if x (pm15 4) then 1 <<< 2 else 0) + (if x (pm15 5) then 1 <<< 3 else 0) +
        (if x (pm15 7) then 1 <<< 4 else 0) + (if x (pm15 9) then 1 <<< 5 else 0) +
        (if x (pm15 14) then 1 <<< 6 else 0) := by
      simp [bits, bitsNat, b, freeIdx]
    rw [heq_bits, hspec]
    match pos with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => rfl
  -- Relate active list count mod 2 to `Odd (univ.filter ...).card`.
  set active : List (Fin 15) :=
    0 :: (freeIdx.zipIdx.filterMap fun (idx, pos) =>
      if bits.1.testBit pos then some idx else none)
  have hactive_nodup : active.Nodup := by
    have hnd_all : ∀ b : Fin 128,
        (0 :: (freeIdx.zipIdx.filterMap fun (idx, pos) =>
          if b.1.testBit pos then some idx else none)).Nodup := by decide
    exact hnd_all bits
  have hactive_mem : ∀ k : Fin 15, k ∈ active ↔ x (pm15 k) = true := by
    intro k
    have hmem_bit : ∀ (b : Fin 128) (k : Fin 15),
        k ∈ (0 :: (freeIdx.zipIdx.filterMap fun (idx, pos) =>
          if b.1.testBit pos then some idx else none)) ↔
        k = 0 ∨
        (k = 1 ∧ b.1.testBit 0 = true) ∨ (k = 2 ∧ b.1.testBit 1 = true) ∨
        (k = 4 ∧ b.1.testBit 2 = true) ∨ (k = 5 ∧ b.1.testBit 3 = true) ∨
        (k = 7 ∧ b.1.testBit 4 = true) ∨ (k = 9 ∧ b.1.testBit 5 = true) ∨
        (k = 14 ∧ b.1.testBit 6 = true) := by decide
    rw [hmem_bit bits k, hbit_eq ⟨0, by omega⟩, hbit_eq ⟨1, by omega⟩, hbit_eq ⟨2, by omega⟩,
      hbit_eq ⟨3, by omega⟩, hbit_eq ⟨4, by omega⟩, hbit_eq ⟨5, by omega⟩, hbit_eq ⟨6, by omega⟩]
    dsimp only [freeIdx]
    constructor
    · rintro (rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact href
      all_goals exact h
    · intro hx
      by_cases h0 : k = 0
      · exact Or.inl h0
      · by_cases hfree : disj15 k 1 = false
        · have hkF : k ∈ freeIdx := (freeIdx_spec k).mpr hfree
          simp only [freeIdx, List.mem_cons, List.not_mem_nil, or_false] at hkF
          rcases hkF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, hx⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩))))))
        · have hd1 : disj15 k 1 = true := by cases h : disj15 k 1 <;> simp_all
          have hconn1 : PerfMatch.MatchConnected (pm15 k) (pm15 1) := (disj15_eq_true_iff k 1).mp hd1
          have hne0 : pm15 k ≠ pm15 0 := fun h => h0 (pm15_injective h)
          have hfalse := hother (pm15 k) hne0 hconn1
          rw [hfalse] at hx; exact nomatch hx
  have hcount_eq : ∀ M : Fin 15,
      (active.filter fun P => disj15 P M).length =
      (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P (pm15 M) ∧ x P = true).card := by
    intro M
    have hnd : (active.filter fun P => disj15 P M).Nodup := hactive_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun P _ => pm15 P) ?_ ?_ ?_
    · intro P hP
      rw [List.mem_toFinset, List.mem_filter] at hP
      exact mem_filter.mpr ⟨mem_univ _, (disj15_eq_true_iff P M).mp hP.2, (hactive_mem P).mp hP.1⟩
    · intro a _ b _ h; exact pm15_injective h
    · intro μ hμ
      rcases (mem_filter.mp hμ).2 with ⟨hconn, hx⟩
      obtain ⟨P, rfl⟩ := pm15_surjective μ
      refine ⟨P, ?_, rfl⟩
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨(hactive_mem P).mpr hx, (disj15_eq_true_iff P M).mpr hconn⟩
  -- Map each set bit `b < 15` of `supportMask bits` to a distinct pair in the `biUnion`.
  let bitToPair : Fin 15 → Sym2 (Fin 6)
    | 0  => s(0, 1) | 1  => s(0, 2) | 2  => s(0, 3) | 3  => s(0, 4) | 4  => s(0, 5)
    | 5  => s(1, 2) | 6  => s(1, 3) | 7  => s(1, 4) | 8  => s(1, 5)
    | 9  => s(2, 3) | 10 => s(2, 4) | 11 => s(2, 5)
    | 12 => s(3, 4) | 13 => s(3, 5) | 14 => s(4, 5)
  have hbtp_inj : Function.Injective bitToPair := by decide
  have hmask_bit : ∀ (M b : Fin 15), (mask15 M).testBit b.1 = true ↔ bitToPair b ∈ (pm15 M).pairs := by
    intro M b
    have hdec : ∀ (M b : Fin 15),
        (mask15 M).testBit b.1 = true ↔
        ∃ i : Fin 6, s(i, mate15 M i) = bitToPair b := by decide
    rw [hdec M b]
    simp [PerfMatch.pairs, pm15]
  -- Every bit `b : Fin 15` set in `supportMask bits` comes from some `M` with odd count.
  have hbit_of_sup : ∀ b : Fin 15, (supportMask bits).testBit b.1 = true →
      ∃ M : Fin 15, (active.filter fun P => disj15 P M).length % 2 = 1 ∧ (mask15 M).testBit b.1 = true := by
    intro b hb
    -- Prove generally for foldl with bitwise OR:
    have hfold : ∀ (l : List (Fin 15)) (acc : Nat),
        (l.foldl (fun acc M => if (active.filter fun P => disj15 P M).length % 2 == 1 then acc ||| mask15 M else acc) acc).testBit b.1 = true →
        acc.testBit b.1 = true ∨ ∃ M ∈ l, (active.filter fun P => disj15 P M).length % 2 = 1 ∧ (mask15 M).testBit b.1 = true := by
      intro l
      induction l with
      | nil => intro acc h; exact Or.inl h
      | cons M tl ih =>
        intro acc h
        simp only [List.foldl_cons] at h
        rcases ih _ h with hacc | ⟨M', hM', hodd, htb⟩
        · split_ifs at hacc with hcond
          · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
            rcases hacc with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨M, List.mem_cons_self, beq_iff_eq.mp hcond, h2⟩
          · exact Or.inl hacc
        · exact Or.inr ⟨M', List.mem_cons_of_mem M hM', hodd, htb⟩
    rcases hfold (List.finRange 15) 0 hb with h0 | ⟨M, _, hodd, htb⟩
    · simp at h0
    · exact ⟨M, hodd, htb⟩
  -- Count of set bits in `Fin 15` equals `pop15 (supportMask bits) = 12`.
  have hcard_bits : (univ.filter fun b : Fin 15 => (supportMask bits).testBit b.1 = true).card = 12 := by
    rw [← hpop]
    have hpop_eq : ∀ m : Nat,
        (univ.filter fun b : Fin 15 => m.testBit b.1 = true).card = pop15 m := by
      intro m
      unfold pop15
      have hsum : ∀ (l : List Nat) (acc : Nat), l.Nodup →
          l.foldl (fun a b => a + ((m >>> b) &&& 1)) acc =
          acc + (l.filter fun b => m.testBit b).length := by
        intro l
        induction l with
        | nil => intro acc _; simp
        | cons x tl ih =>
          intro acc hnd
          simp only [List.foldl_cons, List.filter_cons]
          rw [ih _ (List.nodup_cons.mp hnd).2]
          have htb : ((m >>> x) &&& 1) = if m.testBit x then 1 else 0 := by
            rw [Nat.testBit, Nat.and_one_is_mod]
            cases hmod : (m >>> x) % 2 with
            | zero => simp [hmod]
            | succ k =>
              have hlt : (m >>> x) % 2 < 2 := Nat.mod_lt _ (by omega)
              have hk : k = 0 := by omega
              subst hk; simp [hmod]
          rw [htb]
          split_ifs
          · simp; omega
          · simp
      rw [hsum (List.range 15) 0 List.nodup_range, zero_add]
      have hnd_f : ((List.range 15).filter fun b => m.testBit b).Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd_f]
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        exact ⟨b.2, (mem_filter.mp hb).2⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
        exact ⟨⟨k, hk.1⟩, mem_filter.mpr ⟨mem_univ _, hk.2⟩, rfl⟩
    exact hpop_eq (supportMask bits)
  rw [← hcard_bits]
  refine Finset.card_le_card_of_injOn bitToPair ?_ (fun a _ b _ h => hbtp_inj h)
  intro b hb
  obtain ⟨M, hodd, htb⟩ := hbit_of_sup b (mem_filter.mp hb).2
  refine mem_biUnion.mpr ⟨pm15 M, mem_filter.mpr ⟨mem_univ _, ?_⟩, (hmask_bit M b).mp htb⟩
  rw [← hcount_eq M]
  exact Nat.odd_iff.mpr hodd

/-- Relabeled support lower bound: for ANY connected reference pair `(P_X, P_Y)` on `Fin 6` and
any profile `x : PerfMatch 6 → Bool` with `x P_X = true` and `x μ = false` for all other `μ`
connected to `P_Y`, at least 12 of the 15 pairs of `Fin 6` are supported. -/
theorem any_ref_support_card_ge_twelve {P_X P_Y : PerfMatch 6}
    (hconn : PerfMatch.MatchConnected P_X P_Y) (x : PerfMatch 6 → Bool)
    (href : x P_X = true)
    (hother : ∀ μ : PerfMatch 6, μ ≠ P_X → PerfMatch.MatchConnected μ P_Y → x μ = false) :
    12 ≤ ((univ.filter fun M : PerfMatch 6 =>
      Odd (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P M ∧ x P = true).card).biUnion
      PerfMatch.pairs).card := by
  obtain ⟨σ, hσA, hσB⟩ := PerfMatch.exists_perm_canonical_fin6 hconn
  have hPA : P_X.permute σ = pm15 0 := PerfMatch.ext hσA
  have hPB : P_Y.permute σ = pm15 1 := PerfMatch.ext hσB
  let x' : PerfMatch 6 → Bool := fun μ => x (μ.permute σ.symm)
  have href' : x' (pm15 0) = true := by
    simp only [x', ← hPA, PerfMatch.permute_invol_symm, href]
  have hother' : ∀ μ : PerfMatch 6, μ ≠ pm15 0 → PerfMatch.MatchConnected μ (pm15 1) → x' μ = false := by
    intro μ hne hc
    have hsymm : (μ.permute σ.symm).permute σ = μ := by
      apply PerfMatch.ext; funext i; simp [PerfMatch.permute]
    apply hother (μ.permute σ.symm)
    · intro hEq
      apply hne
      rw [← hPA, ← hEq, hsymm]
    · rw [← PerfMatch.matchConnected_permute_iff σ, hPB, hsymm]
      exact hc
  have h12 := canonical_support_card_ge_twelve x' href' hother'
  -- Transport pairs along `Sym2.map σ.symm` (bijective!).
  have hcard_eq :
      ((univ.filter fun M : PerfMatch 6 =>
        Odd (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P M ∧ x' P = true).card).biUnion
        PerfMatch.pairs).card =
      ((univ.filter fun M : PerfMatch 6 =>
        Odd (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P M ∧ x P = true).card).biUnion
        PerfMatch.pairs).card := by
    refine Finset.card_bij (fun e _ => e.map σ.symm) ?_ ?_ ?_
    · intro e he
      rcases mem_biUnion.mp he with ⟨M, hM, heM⟩
      have hodd : Odd (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P M ∧ x' P = true).card :=
        (mem_filter.mp hM).2
      have hcnt :
          (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P M ∧ x' P = true).card =
          (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P (M.permute σ.symm) ∧ x P = true).card := by
        refine Finset.card_bij (fun P _ => P.permute σ.symm) ?_ ?_ ?_
        · intro P hP
          rcases (mem_filter.mp hP).2 with ⟨hc, hx'⟩
          exact mem_filter.mpr ⟨mem_univ _, (PerfMatch.matchConnected_permute_iff σ.symm P M).mpr hc, hx'⟩
        · intro a _ b _ h
          have := congrArg (PerfMatch.permute σ) h
          have ha : (a.permute σ.symm).permute σ = a := by apply PerfMatch.ext; funext i; simp [PerfMatch.permute]
          have hb : (b.permute σ.symm).permute σ = b := by apply PerfMatch.ext; funext i; simp [PerfMatch.permute]
          rwa [ha, hb] at this
        · intro P hP
          rcases (mem_filter.mp hP).2 with ⟨hc, hx⟩
          refine ⟨P.permute σ, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, PerfMatch.permute_invol_symm σ P⟩
          · have := (PerfMatch.matchConnected_permute_iff σ P (M.permute σ.symm)).mpr hc
            have hM' : (M.permute σ.symm).permute σ = M := by
              apply PerfMatch.ext; funext i; simp [PerfMatch.permute]
            rwa [hM'] at this
          · simp only [x', PerfMatch.permute_invol_symm, hx]
      refine mem_biUnion.mpr ⟨M.permute σ.symm, mem_filter.mpr ⟨mem_univ _, hcnt ▸ hodd⟩, ?_⟩
      rcases mem_image.mp heM with ⟨i, _, rfl⟩
      change s(σ.symm i, σ.symm (M.mate i)) ∈ (M.permute σ.symm).pairs
      rw [PerfMatch.mem_pairs_iff]
      simp [PerfMatch.permute]
    · intro a _ b _ h; exact Sym2.map.injective σ.symm.injective h
    · intro e he
      rcases mem_biUnion.mp he with ⟨M, hM, heM⟩
      have hodd : Odd (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P M ∧ x P = true).card :=
        (mem_filter.mp hM).2
      have hcnt :
          (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P (M.permute σ) ∧ x' P = true).card =
          (univ.filter fun P : PerfMatch 6 => PerfMatch.MatchConnected P M ∧ x P = true).card := by
        refine Finset.card_bij (fun P _ => P.permute σ.symm) ?_ ?_ ?_
        · intro P hP
          rcases (mem_filter.mp hP).2 with ⟨hc, hx'⟩
          have hc' := (PerfMatch.matchConnected_permute_iff σ.symm P (M.permute σ)).mpr hc
          rw [PerfMatch.permute_invol_symm] at hc'
          exact mem_filter.mpr ⟨mem_univ _, hc', hx'⟩
        · intro a _ b _ h
          have := congrArg (PerfMatch.permute σ) h
          have ha : (a.permute σ.symm).permute σ = a := by apply PerfMatch.ext; funext i; simp [PerfMatch.permute]
          have hb : (b.permute σ.symm).permute σ = b := by apply PerfMatch.ext; funext i; simp [PerfMatch.permute]
          rwa [ha, hb] at this
        · intro P hP
          rcases (mem_filter.mp hP).2 with ⟨hc, hx⟩
          refine ⟨P.permute σ, mem_filter.mpr ⟨mem_univ _, (PerfMatch.matchConnected_permute_iff σ P M).mpr hc, ?_⟩,
            PerfMatch.permute_invol_symm σ P⟩
          simp only [x', PerfMatch.permute_invol_symm, hx]
      refine ⟨e.map σ, mem_biUnion.mpr ⟨M.permute σ, mem_filter.mpr ⟨mem_univ _, hcnt.symm ▸ hodd⟩, ?_⟩, ?_⟩
      · rcases mem_image.mp heM with ⟨i, _, rfl⟩
        change s(σ i, σ (M.mate i)) ∈ (M.permute σ).pairs
        rw [PerfMatch.mem_pairs_iff]
        simp [PerfMatch.permute]
      · rw [Sym2.map_map]; simp
  omega

end SixCutTable

/-! ### Unconditional Six-Cut Two-Cycle Sheehan Theorem on `SimpleGraph V` -/

section SixCutGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a 6-port side `GZ` (`3 ≤ |V_Z|`, `∀ v, GZ.deg univ v + portMult pZ v = 4`), define its
local parity bit `sideParity GZ pZ μ : Bool` as the parity of decompositions of `GZ` into a
spanning 3-path cover of matching `μ` and a complementary internal Hamilton cycle. -/
noncomputable def sideParity6 {VZ EZ : Type*} [Fintype VZ] [DecidableEq VZ]
    [Fintype EZ] [DecidableEq EZ]
    (GZ : Multigraph VZ EZ) (pZ : Fin 6 → VZ) (μ : PerfMatch 6) : Bool :=
  decide (Odd (univ.filter fun S : Finset EZ => GZ.IsPathCover (m := 3) pZ μ S ∧ GZ.IsHamiltonCycle Sᶜ).card)

/-- Key local-to-pair lemma via Thomason Corollary 5.4:
If `M : PerfMatch 6` has odd `A(M) = ∑_{μ : MatchConnected μ M} sideParity6 GZ pZ μ`, then
1. `M` is loop-free on `pZ`, and
2. For EVERY pair `s(i, M.mate i) ∈ M.pairs`, `GZ` contains a spanning 1-path cover (a Hamilton
   path on `VZ`) between `pZ i` and `pZ (M.mate i)`. -/
theorem sixCut_odd_A_implies_path_support {VZ EZ : Type*} [Fintype VZ] [DecidableEq VZ]
    [Fintype EZ] [DecidableEq EZ]
    (GZ : Multigraph VZ EZ) (hV : 3 ≤ Fintype.card VZ)
    (pZ : Fin 6 → VZ) (hdeg : ∀ v : VZ, GZ.deg univ v + Multigraph.portMult pZ v = 4)
    (M : PerfMatch 6)
    (hoddA : Odd (univ.filter fun μ : PerfMatch 6 =>
      PerfMatch.MatchConnected μ M ∧ sideParity6 GZ pZ μ = true).card) :
    ∀ i : Fin 6, ∃ S : Finset EZ,
      let ι : Fin 2 ↪ Fin 6 :=
        ⟨fun k => if k.1 = 0 then i else M.mate i, by
          intro a b h
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (ha.trans hb.symm)
          · simp only [ha, hb, ↓reduceIte] at h; exact absurd h.symm (M.ne_self i)
          · simp only [ha, hb, ↓reduceIte] at h; exact absurd h (M.ne_self i)
          · exact Fin.ext (by omega)⟩
      let μ2 : PerfMatch 2 :=
        ⟨fun k => if k.1 = 0 then 1 else 0, by decide, by decide⟩
      GZ.IsPathCover (m := 1) (pZ ∘ ι) μ2 S := by
  -- Step 1: `M` is automatically loop-free on `pZ`.
  have hlf : Multigraph.IsLoopFree pZ M := by
    intro j hpj
    have hEmpty : (univ.filter fun μ : PerfMatch 6 =>
        PerfMatch.MatchConnected μ M ∧ sideParity6 GZ pZ μ = true) = ∅ := by
      rw [filter_eq_empty_iff]
      intro μ _ ⟨hconn, hpar⟩
      have hoddS : Odd (univ.filter fun S : Finset EZ => GZ.IsPathCover (m := 3) pZ μ S ∧ GZ.IsHamiltonCycle Sᶜ).card :=
        of_decide_eq_true hpar
      have hpos : 0 < (univ.filter fun S : Finset EZ => GZ.IsPathCover (m := 3) pZ μ S ∧ GZ.IsHamiltonCycle Sᶜ).card := by
        rcases hoddS with ⟨k, hk⟩; omega
      obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
      have hP : GZ.IsPathCover (m := 3) pZ μ S := (mem_filter.mp hS).2.1
      have hmate := hP.pair_of_coincident (M.ne_self j).symm hpj
      exact (PerfMatch.matchConnected_fin6_iff μ M).mp hconn j hmate
    rw [hEmpty, card_empty] at hoddA
    rcases hoddA with ⟨k, hk⟩; omega
  -- Step 2: Form the loopless 4-regular multigraph completion `G_M = GZ.completeSide pZ M hlf`.
  let G_M := GZ.completeSide (m := 3) pZ M hlf
  have hreg_M : G_M.IsFourRegular := GZ.completeSide_isFourRegular (m := 3) pZ M hlf hdeg
  -- Step 3: Count unordered Hamilton decompositions of `G_M` with all 3 artificial edges in one cycle.
  let S_art_all : Finset (Sum EZ {e : Sym2 (Fin 6) // e ∈ M.pairs}) :=
    (univ : Finset {e : Sym2 (Fin 6) // e ∈ M.pairs}).map ⟨Sum.inr, Sum.inr_injective⟩
  let D_all3 : Finset (Sym2 (Finset (Sum EZ {e : Sym2 (Fin 6) // e ∈ M.pairs}))) :=
    univ.filter fun D => G_M.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ S_art_all ⊆ C₁
  -- Bijection between `D_all3` and `Σ μ ∈ {μ | MatchConnected μ M}, {S | IsPathCover μ S ∧ IsHamiltonCycle Sᶜ}`.
  let fiber (μ : PerfMatch 6) : Finset (Finset EZ) :=
    univ.filter fun S => GZ.IsPathCover (m := 3) pZ μ S ∧ GZ.IsHamiltonCycle Sᶜ
  have hcard_all3 : D_all3.card =
      ∑ μ ∈ (univ.filter fun μ : PerfMatch 6 => PerfMatch.MatchConnected μ M), (fiber μ).card := by
    rw [← card_sigma]
    refine Finset.card_bij
      (fun D hD =>
        let C₁ := Classical.choose (mem_filter.mp hD).2.2
        let S : Finset EZ := univ.filter fun e => Sum.inl e ∈ C₁
        let hEx : ∃ μ : PerfMatch 6, GZ.IsPathCover (m := 3) pZ μ S ∧ PerfMatch.MatchConnected μ M := by
          have hspec := Classical.choose_spec (mem_filter.mp hD).2.2
          obtain ⟨C₂, hDeq, hsubA⟩ := hspec
          have hord : G_M.IsOrderedHamDecomp C₁ C₂ := by
            have hH := (mem_filter.mp hD).2.1
            rwa [hDeq] at hH
          have hC₁_eq : C₁ = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_art_all := by
            ext g
            rcases g with e | a
            · simp [S, S_art_all]
            · simp [S_art_all]; exact hsubA (mem_map.mpr ⟨a, mem_univ a, rfl⟩)
          exact (GZ.completeSide_isHamiltonCycle_iff (m := 3) (by omega) pZ M hlf S).mp
            (hC₁_eq ▸ hord.2.2.1)
        ⟨Classical.choose hEx, S⟩)
      ?_ ?_ ?_
    · intro D hD
      dsimp only
      set C₁ := Classical.choose (mem_filter.mp hD).2.2
      have hspec := Classical.choose_spec (mem_filter.mp hD).2.2
      obtain ⟨C₂, hDeq, hsubA⟩ := hspec
      have hord : G_M.IsOrderedHamDecomp C₁ C₂ := by
        have hH := (mem_filter.mp hD).2.1; rwa [hDeq] at hH
      set S : Finset EZ := univ.filter fun e => Sum.inl e ∈ C₁
      have hC₁_eq : C₁ = S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_art_all := by
        ext g
        rcases g with e | a
        · simp [S, S_art_all]
        · simp [S_art_all]; exact hsubA (mem_map.mpr ⟨a, mem_univ a, rfl⟩)
      have hC₂_eq : C₂ = Sᶜ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext g
        rcases g with e | a
        · simp only [mem_map, mem_compl, S, mem_filter, mem_univ, true_and,
            Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
          constructor
          · intro h2 h1; exact Finset.disjoint_left.mp hord.1 h1 h2
          · intro hnot
            have hu : Sum.inl e ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ _
            exact (mem_union.mp hu).resolve_left hnot
        · simp only [mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
            iff_false]
          intro h2
          exact Finset.disjoint_left.mp hord.1 (hsubA (mem_map.mpr ⟨a, mem_univ a, rfl⟩)) h2
      have hSc_ham : GZ.IsHamiltonCycle Sᶜ := by
        have h2 := hord.2.2.2
        rw [hC₂_eq] at h2
        refine ⟨?_, fun v => ?_⟩
        · have : Nonempty VZ := h2.1.nonempty
          refine ⟨fun u v => ?_⟩
          rcases h2.1 u v with ⟨w⟩
          induction w with
          | nil => exact .refl _
          | @cons a b c hab _ ih =>
            obtain ⟨g, hg, hgend⟩ := (G_M.adj_toSimpleGraph_iff _ a b).mp hab
            rcases mem_map.mp hg with ⟨e, heSc, rfl⟩
            have hstep : (GZ.toSimpleGraph Sᶜ).Reachable a b :=
              SimpleGraph.Adj.reachable ⟨e, heSc, hgend⟩
            exact hstep.trans ih
        · rw [← GZ.deg_completeSide_internal (m := 3) pZ M hlf Sᶜ v]; exact h2.2 v
      have hEx_spec := Classical.choose_spec
        ((GZ.completeSide_isHamiltonCycle_iff (m := 3) (by omega) pZ M hlf S).mp (hC₁_eq ▸ hord.2.2.1))
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hEx_spec.2⟩,
        mem_filter.mpr ⟨mem_univ _, hEx_spec.1, hSc_ham⟩⟩
    · intro D₁ hD₁ D₂ hD₂ hEq
      have hSeq : (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD₁).2.2) =
          (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD₂).2.2) :=
        congrArg Sigma.snd hEq
      have hspec1 := Classical.choose_spec (mem_filter.mp hD₁).2.2
      have hspec2 := Classical.choose_spec (mem_filter.mp hD₂).2.2
      obtain ⟨C₂₁, hD1eq, hsub1⟩ := hspec1
      obtain ⟨C₂₂, hD2eq, hsub2⟩ := hspec2
      set C₁₁ := Classical.choose (mem_filter.mp hD₁).2.2
      set C₁₂ := Classical.choose (mem_filter.mp hD₂).2.2
      have hC1_eq : C₁₁ = C₁₂ := by
        ext g
        rcases g with e | a
        · have := Finset.ext_iff.mp hSeq e; simpa using this
        · exact ⟨fun _ => hsub2 (mem_map.mpr ⟨a, mem_univ a, rfl⟩),
            fun _ => hsub1 (mem_map.mpr ⟨a, mem_univ a, rfl⟩)⟩
      have hord1 : G_M.IsOrderedHamDecomp C₁₁ C₂₁ := by have h := (mem_filter.mp hD₁).2.1; rwa [hD1eq] at h
      have hord2 : G_M.IsOrderedHamDecomp C₁₂ C₂₂ := by have h := (mem_filter.mp hD₂).2.1; rwa [hD2eq] at h
      have hC2_eq : C₂₁ = C₂₂ := by
        ext g
        have h1 : g ∈ C₂₁ ↔ g ∉ C₁₁ :=
          ⟨fun hm h => Finset.disjoint_left.mp hord1.1 h hm,
           fun hn => (mem_union.mp (hord1.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
        have h2 : g ∈ C₂₂ ↔ g ∉ C₁₂ :=
          ⟨fun hm h => Finset.disjoint_left.mp hord2.1 h hm,
           fun hn => (mem_union.mp (hord2.2.1.symm ▸ mem_univ g)).resolve_left hn⟩
        rw [h1, h2, hC1_eq]
      rw [hD1eq, hD2eq, hC1_eq, hC2_eq]
    · intro ⟨μ, S⟩ hmem
      rcases mem_sigma.mp hmem with ⟨hμ, hS⟩
      have hconn : PerfMatch.MatchConnected μ M := (mem_filter.mp hμ).2
      rcases (mem_filter.mp hS).2 with ⟨hP, hSc⟩
      let C₁ := S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_art_all
      let C₂ : Finset (Sum EZ {e : Sym2 (Fin 6) // e ∈ M.pairs}) := Sᶜ.map ⟨Sum.inl, Sum.inl_injective⟩
      have hC₁_ham : G_M.IsHamiltonCycle C₁ :=
        (GZ.completeSide_isHamiltonCycle_iff (m := 3) (by omega) pZ M hlf S).mpr ⟨μ, hP, hconn⟩
      have hC₂_ham : G_M.IsHamiltonCycle C₂ := by
        refine ⟨?_, fun v => by rw [GZ.deg_completeSide_internal (m := 3) pZ M hlf Sᶜ v]; exact hSc.2 v⟩
        have : Nonempty VZ := hSc.1.nonempty
        refine ⟨fun u v => ?_⟩
        rcases hSc.1 u v with ⟨w⟩
        induction w with
        | nil => exact .refl _
        | @cons a b c hab _ ih =>
          obtain ⟨e, heSc, heend⟩ := (GZ.adj_toSimpleGraph_iff Sᶜ a b).mp hab
          have hstep : (G_M.toSimpleGraph C₂).Reachable a b :=
            SimpleGraph.Adj.reachable ⟨Sum.inl e, mem_map.mpr ⟨e, heSc, rfl⟩, heend⟩
          exact hstep.trans ih
      have hdisj : Disjoint C₁ C₂ := by
        rw [Finset.disjoint_left]
        intro g h1 h2
        rcases mem_map.mp h2 with ⟨e, heSc, rfl⟩
        rcases mem_union.mp h1 with h_in | h_art
        · rcases mem_map.mp h_in with ⟨e', he'S, hEq⟩
          have : e' = e := Sum.inl.inj (show Sum.inl e' = Sum.inl e from hEq)
          exact (mem_compl.mp heSc) (this ▸ he'S)
        · rcases mem_map.mp h_art with ⟨a, _, hEq⟩
          change Sum.inr a = Sum.inl e at hEq; exact nomatch hEq
      have hunion : C₁ ∪ C₂ = univ := by
        ext g
        simp only [mem_union, mem_univ, iff_true, C₁, C₂, S_art_all, mem_map,
          Function.Embedding.coeFn_mk]
        rcases g with e | a
        · by_cases he : e ∈ S
          · exact Or.inl (Or.inl ⟨e, he, rfl⟩)
          · exact Or.inr ⟨e, mem_compl.mpr he, rfl⟩
        · exact Or.inl (Or.inr ⟨a, trivial, rfl⟩)
      have hD_mem : s(C₁, C₂) ∈ D_all3 :=
        mem_filter.mpr ⟨mem_univ _, ⟨hdisj, hunion, hC₁_ham, hC₂_ham⟩, C₁, C₂, rfl, subset_union_right⟩
      refine ⟨s(C₁, C₂), hD_mem, ?_⟩
      have hchoose_eq : Classical.choose (mem_filter.mp hD_mem).2.2 = C₁ := by
        obtain ⟨C₂', hEq, hsubA⟩ := Classical.choose_spec (mem_filter.mp hD_mem).2.2
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1.symm
        · exfalso
          let a₀ : {e : Sym2 (Fin 6) // e ∈ M.pairs} :=
            ⟨s(0, M.mate 0), mem_image_of_mem _ (mem_univ 0)⟩
          have hm : Sum.inr a₀ ∈ C₂ := h2 ▸ hsubA (mem_map.mpr ⟨a₀, mem_univ a₀, rfl⟩)
          rcases mem_map.mp hm with ⟨e, _, hEq'⟩
          change Sum.inl e = Sum.inr a₀ at hEq'; exact nomatch hEq'
      have hS_rec : (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD_mem).2.2) = S := by
        rw [hchoose_eq]
        ext e; simp [C₁, S_art_all]
      have hfst : ∀ h : ∃ μ' : PerfMatch 6,
          GZ.IsPathCover (m := 3) pZ μ'
            (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD_mem).2.2) ∧
          PerfMatch.MatchConnected μ' M, Classical.choose h = μ := by
        intro h
        have hP' := (Classical.choose_spec h).1
        have hP_rec : GZ.IsPathCover (m := 3) pZ μ
            (univ.filter fun e : EZ => Sum.inl e ∈ Classical.choose (mem_filter.mp hD_mem).2.2) := by
          rw [hS_rec]; exact hP
        exact hP'.unique_matching hP_rec
      exact Sigma.ext (hfst _) (heq_of_eq hS_rec)
  -- Deduce `Odd D_all3.card` from `hoddA` (mod-2 parity of a sum equals parity of odd summands).
  have hodd_all3 : Odd D_all3.card := by
    rw [hcard_all3]
    have hsum_mod : ∀ (U : Finset (PerfMatch 6)) (f : PerfMatch 6 → ℕ),
        (∑ u ∈ U, f u) % 2 = (U.filter fun u => Odd (f u)).card % 2 := by
      intro U f
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [sum_insert ha, filter_insert]
        by_cases hodd : Odd (f a)
        · simp only [hodd, ↓reduceIte, card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)]
          rcases hodd with ⟨k, hk⟩
          omega
        · simp only [hodd, ↓reduceIte]
          have hev : f a % 2 = 0 := by
            have := Nat.mod_two_eq_zero_or_one (f a)
            rcases this with h0 | h1
            · exact h0
            · exact absurd (Nat.odd_iff.mpr h1) hodd
          omega
    have hmod := hsum_mod (univ.filter fun μ : PerfMatch 6 => PerfMatch.MatchConnected μ M)
      (fun μ => (fiber μ).card)
    have hfilt : ((univ.filter fun μ : PerfMatch 6 => PerfMatch.MatchConnected μ M).filter
        fun μ => Odd (fiber μ).card) =
        (univ.filter fun μ : PerfMatch 6 => PerfMatch.MatchConnected μ M ∧ sideParity6 GZ pZ μ = true) := by
      ext μ; simp [sideParity6, fiber]
    rw [hfilt] at hmod
    exact Nat.odd_iff.mpr (hmod.trans (Nat.odd_iff.mp hoddA))
  -- Step 4: For any `i : Fin 6`, let `e₀ = s(i, M.mate i)` and let `e₁, e₂` be the other two pairs of `M`.
  intro i
  let e₀ : {e : Sym2 (Fin 6) // e ∈ M.pairs} := ⟨s(i, M.mate i), mem_image_of_mem _ (mem_univ i)⟩
  have hcard_er : (univ.erase e₀ : Finset {e : Sym2 (Fin 6) // e ∈ M.pairs}).card = 2 := by
    have h3 : Fintype.card {e : Sym2 (Fin 6) // e ∈ M.pairs} = 3 := by
      rw [Fintype.card_coe]; exact M.card_pairs (m := 3)
    have := card_erase_add_one (mem_univ e₀)
    rw [card_univ, h3] at this; omega
  obtain ⟨e₁, e₂, h12, hpair⟩ := Finset.card_eq_two.mp hcard_er
  have he₁_ne : e₁ ≠ e₀ := (mem_erase.mp (by rw [hpair]; simp)).1
  have he₂_ne : e₂ ≠ e₀ := (mem_erase.mp (by rw [hpair]; simp)).1
  have huniv_art : (univ : Finset {e : Sym2 (Fin 6) // e ∈ M.pairs}) = {e₀, e₁, e₂} := by
    rw [← insert_erase (mem_univ e₀), hpair]
  -- Apply Thomason Corollary 5.4 (`thomason_even_same`) to `Sum.inr e₁` and `Sum.inr e₂` in `G_M`!
  have h12_sum : (Sum.inr e₁ : Sum EZ {e : Sym2 (Fin 6) // e ∈ M.pairs}) ≠ Sum.inr e₂ :=
    fun h => h12 (Sum.inr.inj h)
  have heven_same := G_M.thomason_even_same hreg_M hV h12_sum
  -- Partition `S_same` into `D_all3` (`e₀` also in `C₁`) and `D_split` (`e₀` alone in `C₂`).
  let S_same := univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 6) // e ∈ M.pairs})) =>
    G_M.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₁ ∈ C₁ ∧ Sum.inr e₂ ∈ C₁
  let D_split := univ.filter fun D : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 6) // e ∈ M.pairs})) =>
    G_M.IsHamDecomp D ∧ ∃ C₁ C₂, D = s(C₁, C₂) ∧ Sum.inr e₁ ∈ C₁ ∧ Sum.inr e₂ ∈ C₁ ∧ Sum.inr e₀ ∈ C₂
  have hdisj_ds : Disjoint D_all3 D_split := by
    rw [Finset.disjoint_left]
    intro D hA hB
    rcases (mem_filter.mp hA).2 with ⟨hHam, C₁, C₂, hDeq, hsubA⟩
    subst hDeq
    rcases (mem_filter.mp hB).2 with ⟨_, A, B, hEq, h1, _, h0B⟩
    have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hHam
    have he₀C₁ : Sum.inr e₀ ∈ C₁ := hsubA (mem_map.mpr ⟨e₀, mem_univ e₀, rfl⟩)
    have he₁C₁ : Sum.inr e₁ ∈ C₁ := hsubA (mem_map.mpr ⟨e₁, mem_univ e₁, rfl⟩)
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.mp hord.1 he₀C₁ h0B
    · exact Finset.disjoint_left.mp hord.1 he₁C₁ h1
  have hunion_same : S_same = D_all3 ∪ D_split := by
    ext D
    simp only [S_same, D_all3, D_split, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨hHam, C₁, C₂, rfl, h1, h2⟩
      have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hHam
      have h0u : Sum.inr e₀ ∈ C₁ ∪ C₂ := by rw [hord.2.1]; exact mem_univ _
      rcases mem_union.mp h0u with h0C₁ | h0C₂
      · left; refine ⟨hHam, C₁, C₂, rfl, ?_⟩
        intro g hg
        rcases mem_map.mp hg with ⟨a, _, rfl⟩
        have ha : a ∈ ({e₀, e₁, e₂} : Finset _) := by rw [← huniv_art]; exact mem_univ a
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      · right; exact ⟨hHam, C₁, C₂, rfl, h1, h2, h0C₂⟩
    · rintro (⟨hHam, C₁, C₂, rfl, hsubA⟩ | ⟨hHam, C₁, C₂, rfl, h1, h2, _⟩)
      · exact ⟨hHam, C₁, C₂, rfl, hsubA (mem_map.mpr ⟨e₁, mem_univ e₁, rfl⟩),
          hsubA (mem_map.mpr ⟨e₂, mem_univ e₂, rfl⟩)⟩
      · exact ⟨hHam, C₁, C₂, rfl, h1, h2⟩
  have hsplit_nonempty : D_split.Nonempty := by
    refine Finset.card_pos.mp ?_
    have huniv_filter_eq :
        ∀ (f₁ f₂ : Fintype (Sym2 (Finset (Sum EZ {e : Sym2 (Fin 6) // e ∈ M.pairs}))))
          {p : Sym2 (Finset (Sum EZ {e : Sym2 (Fin 6) // e ∈ M.pairs})) → Prop}
          (d₁ d₂ : DecidablePred p),
        @Finset.filter _ p d₁ (@Finset.univ _ f₁) = @Finset.filter _ p d₂ (@Finset.univ _ f₂) := by
      intro f₁ f₂ p d₁ d₂; ext a; simp [@Finset.mem_filter, @Finset.mem_univ]
    have hevS : Even S_same.card := by
      rcases heven_same with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [← hm]
      dsimp only [S_same]
      exact congrArg Finset.card (huniv_filter_eq _ _ _ _)
    rw [hunion_same, card_union_of_disjoint hdisj_ds] at hevS
    rcases hevS with ⟨m, hm⟩
    rcases hodd_all3 with ⟨k, hk⟩
    omega
  -- Extract a witness `s(C₁, C₂) ∈ D_split`: `C₂` uses ONLY the single artificial edge `e₀`!
  obtain ⟨D, hD⟩ := hsplit_nonempty
  rcases (mem_filter.mp hD).2 with ⟨hHam, C₁, C₂, hDeq, h1C₁, h2C₁, h0C₂⟩
  subst hDeq
  have hord : G_M.IsOrderedHamDecomp C₁ C₂ := hHam
  let S₂ : Finset EZ := univ.filter fun e => Sum.inl e ∈ C₂
  let ι : Fin 2 ↪ Fin 6 :=
    ⟨fun k => if k.1 = 0 then i else M.mate i, by
      intro a b h
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (ha.trans hb.symm)
      · simp only [ha, hb, ↓reduceIte] at h; exact absurd h.symm (M.ne_self i)
      · simp only [ha, hb, ↓reduceIte] at h; exact absurd h (M.ne_self i)
      · exact Fin.ext (by omega)⟩
  let μ2 : PerfMatch 2 := ⟨fun k => if k.1 = 0 then 1 else 0, by decide, by decide⟩
  have hι_match : ∀ k : Fin 2, M.mate (ι k) = ι (μ2.mate k) := by
    intro ⟨k, hk⟩
    by_cases h0 : k = 0
    · subst h0; simp [ι, μ2]
    · have h1 : k = 1 := by omega
      subst h1; simp [ι, μ2, M.invol]
  have hC₂_eq : C₂ = S₂.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      ((univ : Finset (Fin 2)).image fun k =>
        ⟨s(ι k, M.mate (ι k)), mem_image_of_mem _ (mem_univ _)⟩).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext g
    rcases g with e | a
    · simp [S₂]
    · have ha : a = e₀ ∨ a = e₁ ∨ a = e₂ := by
        have hm : a ∈ ({e₀, e₁, e₂} : Finset _) := by rw [← huniv_art]; exact mem_univ a
        simpa using hm
      have himg : ((univ : Finset (Fin 2)).image fun k =>
          (⟨s(ι k, M.mate (ι k)), mem_image_of_mem _ (mem_univ _)⟩ : {e : Sym2 (Fin 6) // e ∈ M.pairs})) =
          {e₀} := by
        ext x
        simp only [mem_image, mem_univ, true_and, mem_singleton, Subtype.ext_iff]
        constructor
        · rintro ⟨⟨k, hk⟩, hkx⟩
          rw [← hkx]
          by_cases h0 : k = 0
          · subst h0; rfl
          · have h1 : k = 1 := by omega
            subst h1; simp [ι, e₀, M.invol, Sym2.eq_swap]
        · intro hx; exact ⟨0, by simp [ι, e₀, hx]⟩
      rw [himg]
      simp only [mem_union, mem_map, Function.Embedding.coeFn_mk, mem_singleton, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_left, Sum.inr.injEq]
      rcases ha with rfl | rfl | rfl
      · simp [h0C₂]
      · simp [he₁_ne.symm, fun hm => Finset.disjoint_left.mp hord.1 h1C₁ hm]
      · simp [he₂_ne.symm, fun hm => Finset.disjoint_left.mp hord.1 h2C₁ hm]
  obtain ⟨μ', hP', _⟩ :=
    (GZ.completeSide_subset_isPathCover (m := 3) (r := 1) (by omega) pZ M hlf ι μ2 hι_match S₂).mp
      (hC₂_eq ▸ hord.2.2.2)
  have hμ'_eq : μ' = μ2 := by
    apply PerfMatch.ext; funext ⟨k, hk⟩
    have hne : (μ'.mate ⟨k, hk⟩).1 ≠ k := fun h => μ'.ne_self ⟨k, hk⟩ (Fin.ext h)
    have hlt := (μ'.mate ⟨k, hk⟩).2
    by_cases h0 : k = 0
    · subst h0
      have h1 : (μ'.mate ⟨0, hk⟩).1 = 1 := by omega
      exact Fin.ext h1
    · have hk1 : k = 1 := by omega
      subst hk1
      have h0' : (μ'.mate ⟨1, hk⟩).1 = 0 := by omega
      exact Fin.ext h0'
  rw [hμ'_eq] at hP'
  exact ⟨S₂, hP'⟩

/-- **The Six-Cut Two-Cycle Sheehan Theorem** (unconditional on `SimpleGraph V`, coincident ports
allowed): Let `G` be a finite simple 4-regular graph with Hamilton cycle `R`, and suppose `G \ R`
decomposes into two complementary cycles `B_X` on `X` and `B_Y` on `Xᶜ` joined by exactly 6 cut
edges. Then EITHER:
1. `G` has a second Hamilton cycle `R' ≠ R` using all 6 cut edges, OR
2. At least **9** distinct 2-element subsets of the 6 cut edges are each the exact cut-edge set
   of a Hamilton cycle of `G`. -/
theorem sixCut_twoCycle_second_hamilton (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (hcut6 : (cutEdges G X).card = 6) :
    (∃ R' : Finset (Sym2 V), IsHamiltonCycleEdges G R' ∧ R' ≠ R ∧
      R' ∩ cutEdges G X = cutEdges G X) ∨
    9 ≤ (univ.filter fun K : Finset (Sym2 V) =>
      K ⊆ cutEdges G X ∧ K.card = 2 ∧
      ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ∩ cutEdges G X = K).card := by
  by_cases hAll6 : ∃ R' : Finset (Sym2 V), IsHamiltonCycleEdges G R' ∧ R' ≠ R ∧
      R' ∩ cutEdges G X = cutEdges G X
  · exact Or.inl hAll6
  right
  push Not at hAll6
  -- Extract structural facts from the two-cycle decomposition.
  obtain ⟨_, hcut_subR, hdegX4, hdegY4, hsdiffX, hsdiffY⟩ :=
    twoCycle_decomp_edges G hreg hR hBX hBY hdisjX hdisjY
  obtain ⟨vX0, hvX0⟩ := hBX.1
  obtain ⟨vY0, hvY0⟩ := hBY.1
  let vX : {v : V // v ∈ X} := ⟨vX0, hvX0⟩
  let vY : {v : V // v ∈ Xᶜ} := ⟨vY0, hvY0⟩
  have hcardX3 : 3 ≤ Fintype.card {v : V // v ∈ X} := by
    rw [Fintype.card_coe]; exact hBX.card_ge_three
  have hcardY3 : 3 ≤ Fintype.card {v : V // v ∈ Xᶜ} := by
    rw [Fintype.card_coe]; exact hBY.card_ge_three
  -- Label the 6 cut edges bijectively by `Fin 6`.
  have hcut_equiv : Fintype.card {e : Sym2 V // e ∈ cutEdges G X} = 6 := by
    rw [Fintype.card_coe]; exact hcut6
  let eCut : Fin 6 ≃ {e : Sym2 V // e ∈ cutEdges G X} :=
    (Fintype.equivFinOfCardEq hcut_equiv).symm
  -- For each cut edge `k : Fin 6`, extract its unique endpoint `pX k ∈ X` and `pY k ∈ Xᶜ`.
  have hcut_ends : ∀ k : Fin 6, ∃ (x : {v : V // v ∈ X}) (y : {v : V // v ∈ Xᶜ}),
      (eCut k).1 = s(x.1, y.1) := by
    intro k
    have heK := (eCut k).2
    rcases (mem_filter.mp heK).2 with ⟨⟨x, hxX, hxe⟩, ⟨y, hyY, hye⟩⟩
    have heG : (eCut k).1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp heK).1
    have hend := (Multigraph.ofSimpleGraph G).ends_eq_mk_other ⟨(eCut k).1, heG⟩ x hxe
    change (eCut k).1 = s(x, _) at hend
    have hxy : x ≠ y := fun h => (mem_compl.mp hyY) (h ▸ hxX)
    have hother : (Multigraph.ofSimpleGraph G).other ⟨(eCut k).1, heG⟩ x hxe = y := by
      rw [hend, Sym2.mem_iff] at hye
      exact (hye.resolve_left hxy.symm).symm
    exact ⟨⟨x, hxX⟩, ⟨y, hyY⟩, by rw [hend, hother]⟩
  let pX : Fin 6 → {v : V // v ∈ X} := fun k => Classical.choose (hcut_ends k)
  let pY : Fin 6 → {v : V // v ∈ Xᶜ} := fun k => Classical.choose (Classical.choose_spec (hcut_ends k))
  have hp_eq : ∀ k : Fin 6, (eCut k).1 = s((pX k).1, (pY k).1) := fun k =>
    Classical.choose_spec (Classical.choose_spec (hcut_ends k))
  have hc_edge : ∀ k : Fin 6, s((pX k).1, (pY k).1) ∈ G.edgeSet := fun k => by
    rw [← hp_eq k]; exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp (eCut k).2).1
  have hc_inj : Function.Injective (fun k : Fin 6 => s((pX k).1, (pY k).1)) := by
    intro a b h
    exact eCut.injective (Subtype.ext ((hp_eq a).trans (h.trans (hp_eq b).symm)))
  have hcut_img : cutEdges G X = univ.image fun k : Fin 6 => s((pX k).1, (pY k).1) := by
    ext e
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro he; exact ⟨eCut.symm ⟨e, he⟩, by rw [← hp_eq, Equiv.apply_symm_apply]⟩
    · rintro ⟨k, rfl⟩; rw [← hp_eq k]; exact (eCut k).2
  have hRcut : R ∩ cutEdges G X = univ.image fun k : Fin 6 => s((pX k).1, (pY k).1) := by
    rw [← hcut_img, Finset.inter_eq_right.mpr hcut_subR]
  -- Build the two side multigraphs on `internalEdges G X` and `internalEdges G Xᶜ`.
  let E_X := internalEdges G X
  let E_Y := internalEdges G Xᶜ
  let GX := sideMultigraph G X E_X (Subset.refl _) vX
  let GY := sideMultigraph G Xᶜ E_Y (Subset.refl _) vY
  -- Verify side degree identities `GX.deg univ x + portMult pX x = 4` (and same for `Y`).
  have hGX_deg : ∀ x : {v : V // v ∈ X}, GX.deg univ x + Multigraph.portMult pX x = 4 := by
    intro x
    rw [sideMultigraph_deg]
    have hmap : (univ : Finset {e : Sym2 V // e ∈ E_X}).map ⟨Subtype.val, Subtype.val_injective⟩ = E_X := by
      ext e; simp
    have hpm : Multigraph.portMult pX x = edgeSetDeg (cutEdges G X) x.1 := by
      rw [hcut_img]
      unfold Multigraph.portMult edgeSetDeg
      refine Finset.card_bij (fun k _ => s((pX k).1, (pY k).1)) ?_ ?_ ?_
      · intro k hk
        exact mem_filter.mpr ⟨mem_image_of_mem (fun k => s((pX k).1, (pY k).1)) (mem_univ k),
          by rw [(mem_filter.mp hk).2]; simp⟩
      · intro a _ b _ h; exact hc_inj h
      · intro e he
        rcases mem_filter.mp he with ⟨hm, hxe⟩
        rcases mem_image.mp hm with ⟨k, _, rfl⟩
        rw [Sym2.mem_iff] at hxe
        rcases hxe with h1 | h2
        · exact ⟨k, mem_filter.mpr ⟨mem_univ _, Subtype.ext h1.symm⟩, rfl⟩
        · exact absurd (h2 ▸ x.2) (mem_compl.mp (pY k).2)
    rw [hmap, hpm]
    exact hdegX4 x.1 x.2
  have hGY_deg : ∀ y : {v : V // v ∈ Xᶜ}, GY.deg univ y + Multigraph.portMult pY y = 4 := by
    intro y
    rw [sideMultigraph_deg]
    have hmap : (univ : Finset {e : Sym2 V // e ∈ E_Y}).map ⟨Subtype.val, Subtype.val_injective⟩ = E_Y := by
      ext e; simp
    have hpm : Multigraph.portMult pY y = edgeSetDeg (cutEdges G X) y.1 := by
      rw [hcut_img]
      unfold Multigraph.portMult edgeSetDeg
      refine Finset.card_bij (fun k _ => s((pX k).1, (pY k).1)) ?_ ?_ ?_
      · intro k hk
        exact mem_filter.mpr ⟨mem_image_of_mem (fun k => s((pX k).1, (pY k).1)) (mem_univ k),
          by rw [(mem_filter.mp hk).2]; simp⟩
      · intro a _ b _ h; exact hc_inj h
      · intro e he
        rcases mem_filter.mp he with ⟨hm, hye⟩
        rcases mem_image.mp hm with ⟨k, _, rfl⟩
        rw [Sym2.mem_iff] at hye
        rcases hye with h1 | h2
        · exact absurd (h1 ▸ (pX k).2) (mem_compl.mp y.2)
        · exact ⟨k, mem_filter.mpr ⟨mem_univ _, Subtype.ext h2.symm⟩, rfl⟩
    rw [hmap, hpm]
    exact hdegY4 y.1 y.2
  -- Restrict `R` to obtain reference spanning 3-path covers `R_X`, `R_Y` with connected matchings `P_X`, `P_Y`.
  obtain ⟨P_X, P_Y, hRX_cov, hRY_cov, hPconn⟩ :=
    restrict_isHamiltonCycleEdges (r := 3) (by omega) G X E_X E_Y (Subset.refl _) (Subset.refl _)
      vX vY pX pY hc_inj hR hRcut inter_subset_right inter_subset_right
  set R_X : Finset {e : Sym2 V // e ∈ E_X} := univ.filter fun e => e.1 ∈ R
  set R_Y : Finset {e : Sym2 V // e ∈ E_Y} := univ.filter fun e => e.1 ∈ R
  -- Show `R_Xᶜ` is `B_X` (hence a Hamilton cycle of `GX`) and `R_Yᶜ` is `B_Y` (hence a Hamilton cycle of `GY`).
  have hRXc_eq : R_Xᶜ = univ.filter fun e : {e : Sym2 V // e ∈ E_X} => e.1 ∈ B_X := by
    ext e
    simp only [R_X, mem_compl, mem_filter, mem_univ, true_and]
    constructor
    · intro hnotR
      by_contra hnotB
      have hm : e.1 ∈ E_X \ B_X := mem_sdiff.mpr ⟨e.2, hnotB⟩
      rw [hsdiffX] at hm
      exact hnotR (mem_inter.mp hm).1
    · intro hB hR'; exact Finset.disjoint_left.mp hdisjX hR' hB
  have hRYc_eq : R_Yᶜ = univ.filter fun e : {e : Sym2 V // e ∈ E_Y} => e.1 ∈ B_Y := by
    ext e
    simp only [R_Y, mem_compl, mem_filter, mem_univ, true_and]
    constructor
    · intro hnotR
      by_contra hnotB
      have hm : e.1 ∈ E_Y \ B_Y := mem_sdiff.mpr ⟨e.2, hnotB⟩
      rw [hsdiffY] at hm
      exact hnotR (mem_inter.mp hm).1
    · intro hB hR'; exact Finset.disjoint_left.mp hdisjY hR' hB
  have hRXc_ham : GX.IsHamiltonCycle R_Xᶜ := hRXc_eq ▸ hBX.isHamiltonCycle_side vX hBX.2.1
  have hRYc_ham : GY.IsHamiltonCycle R_Yᶜ := hRYc_eq ▸ hBY.isHamiltonCycle_side vY hBY.2.1
  -- Show `R = R_X ∪ R_Y ∪ cutEdges G X` for uniqueness arguments.
  have hR_recon : R_X.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      R_Y.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ cutEdges G X = R := by
    ext e
    simp only [mem_union, mem_map, R_X, R_Y, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ((⟨x, hxR, rfl⟩ | ⟨y, hyR, rfl⟩) | hK)
      · exact hxR
      · exact hyR
      · exact hcut_subR hK
    · intro heR
      have heG := hR.1 e heR
      have heF : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr heG
      rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e, heG⟩ with ⟨a, b, _, hend⟩
      change e = s(a, b) at hend
      by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
      · have heI : e ∈ E_X := mem_filter.mpr ⟨heF, fun z hz => by
          rw [hend, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩
        exact Or.inl (Or.inl ⟨⟨e, heI⟩, heR, rfl⟩)
      · exact Or.inr (mem_filter.mpr ⟨heF, ⟨a, ha, by simp [hend]⟩, ⟨b, mem_compl.mpr hb, by simp [hend]⟩⟩)
      · exact Or.inr (mem_filter.mpr ⟨heF, ⟨b, hb, by simp [hend]⟩, ⟨a, mem_compl.mpr ha, by simp [hend]⟩⟩)
      · have heI : e ∈ E_Y := mem_filter.mpr ⟨heF, fun z hz => by
          rw [hend, Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> exact mem_compl.mpr ‹_›⟩
        exact Or.inl (Or.inr ⟨⟨e, heI⟩, heR, rfl⟩)
  -- Deduce forced parity profiles on X and Y from uniqueness of all-6 Hamilton cycle `R`.
  have hX_unique : ∀ (μ : PerfMatch 6) (S : Finset {e : Sym2 V // e ∈ E_X}),
      PerfMatch.MatchConnected μ P_Y → GX.IsPathCover (m := 3) pX μ S → S = R_X := by
    intro μ S hmc hP
    obtain ⟨hSpl, hSplCut⟩ := splice_pathCovers (r := 3) (by omega) G X E_X E_Y
      (Subset.refl _) (Subset.refl _) vX vY pX pY hc_edge hc_inj hP hRY_cov hmc
    rw [← hcut_img] at hSpl hSplCut
    have hEqR : S.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        R_Y.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ cutEdges G X = R := by
      by_contra hne
      exact hAll6 _ hSpl hne hSplCut
    ext e
    have hm := Finset.ext_iff.mp hEqR e.1
    have heNotY : e.1 ∉ R_Y.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro hmy
      rcases mem_map.mp hmy with ⟨y, _, hy⟩
      change y.1 = e.1 at hy
      have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp e.2).1
      rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨a, _, _, hend⟩
      change e.1 = s(a, _) at hend
      have haX := (mem_filter.mp e.2).2 a (by simp [hend])
      have haY := (mem_filter.mp y.2).2 a (by rw [hy]; simp [hend])
      exact (mem_compl.mp haY) haX
    have heNotCut : e.1 ∉ cutEdges G X := by
      intro hmk
      rcases (mem_filter.mp hmk).2.2 with ⟨y, hyY, hye⟩
      exact (mem_compl.mp hyY) ((mem_filter.mp e.2).2 y hye)
    simp only [mem_union, heNotY, heNotCut, or_false, mem_map, Function.Embedding.coeFn_mk] at hm
    simp only [R_X, mem_filter, mem_univ, true_and]
    rw [← hm]
    exact ⟨fun heS => ⟨e, heS, rfl⟩, fun ⟨x, hxS, hxe⟩ => (Subtype.ext hxe : x = e) ▸ hxS⟩
  have hY_unique : ∀ (μ : PerfMatch 6) (S : Finset {e : Sym2 V // e ∈ E_Y}),
      PerfMatch.MatchConnected μ P_X → GY.IsPathCover (m := 3) pY μ S → S = R_Y := by
    intro μ S hmc hP
    obtain ⟨hSpl, hSplCut⟩ := splice_pathCovers (r := 3) (by omega) G X E_X E_Y
      (Subset.refl _) (Subset.refl _) vX vY pX pY hc_edge hc_inj hRX_cov hP
      (PerfMatch.matchConnected_symm hmc)
    rw [← hcut_img] at hSpl hSplCut
    have hEqR : R_X.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        S.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ cutEdges G X = R := by
      by_contra hne
      exact hAll6 _ hSpl hne hSplCut
    ext e
    have hm := Finset.ext_iff.mp hEqR e.1
    have heNotX : e.1 ∉ R_X.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro hmx
      rcases mem_map.mp hmx with ⟨x, _, hx⟩
      change x.1 = e.1 at hx
      have heG : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp e.2).1
      rcases (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩ with ⟨a, _, _, hend⟩
      change e.1 = s(a, _) at hend
      have haY := (mem_filter.mp e.2).2 a (by simp [hend])
      have haX := (mem_filter.mp x.2).2 a (by rw [hx]; simp [hend])
      exact (mem_compl.mp haY) haX
    have heNotCut : e.1 ∉ cutEdges G X := by
      intro hmk
      rcases (mem_filter.mp hmk).2.1 with ⟨x, hxX, hxe⟩
      exact (mem_compl.mp ((mem_filter.mp e.2).2 x hxe)) hxX
    simp only [mem_union, heNotX, heNotCut, false_or, or_false, mem_map,
      Function.Embedding.coeFn_mk] at hm
    simp only [R_Y, mem_filter, mem_univ, true_and]
    rw [← hm]
    exact ⟨fun heS => ⟨e, heS, rfl⟩, fun ⟨x, hxS, hxe⟩ => (Subtype.ext hxe : x = e) ▸ hxS⟩
  have hxX_ref : sideParity6 GX pX P_X = true := by
    unfold sideParity6
    rw [decide_eq_true_eq]
    have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_X} =>
        GX.IsPathCover (m := 3) pX P_X S ∧ GX.IsHamiltonCycle Sᶜ) = {R_X} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hP, _⟩ => hX_unique P_X S hPconn hP, fun h => h ▸ ⟨hRX_cov, hRXc_ham⟩⟩
    rw [hset, card_singleton]; exact odd_one
  have hxX_other : ∀ μ : PerfMatch 6, μ ≠ P_X → PerfMatch.MatchConnected μ P_Y →
      sideParity6 GX pX μ = false := by
    intro μ hne hmc
    unfold sideParity6
    rw [decide_eq_false_iff_not]
    have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_X} =>
        GX.IsPathCover (m := 3) pX μ S ∧ GX.IsHamiltonCycle Sᶜ) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _ ⟨hP, _⟩
      have hSR := hX_unique μ S hmc hP
      exact hne ((hSR ▸ hP).unique_matching hRX_cov)
    rw [hset, card_empty]; simp
  have hxY_ref : sideParity6 GY pY P_Y = true := by
    unfold sideParity6
    rw [decide_eq_true_eq]
    have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_Y} =>
        GY.IsPathCover (m := 3) pY P_Y S ∧ GY.IsHamiltonCycle Sᶜ) = {R_Y} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨hP, _⟩ => hY_unique P_Y S (PerfMatch.matchConnected_symm hPconn) hP,
        fun h => h ▸ ⟨hRY_cov, hRYc_ham⟩⟩
    rw [hset, card_singleton]; exact odd_one
  have hxY_other : ∀ μ : PerfMatch 6, μ ≠ P_Y → PerfMatch.MatchConnected μ P_X →
      sideParity6 GY pY μ = false := by
    intro μ hne hmc
    unfold sideParity6
    rw [decide_eq_false_iff_not]
    have hset : (univ.filter fun S : Finset {e : Sym2 V // e ∈ E_Y} =>
        GY.IsPathCover (m := 3) pY μ S ∧ GY.IsHamiltonCycle Sᶜ) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S _ ⟨hP, _⟩
      have hSR := hY_unique μ S hmc hP
      exact hne ((hSR ▸ hP).unique_matching hRY_cov)
    rw [hset, card_empty]; simp
  -- Apply the kernel-checked table to BOTH sides: `|SupX| ≥ 12`, `|SupY| ≥ 12`, `|SupX ∩ SupY| ≥ 9`!
  let SupX : Finset (Sym2 (Fin 6)) :=
    (univ.filter fun M : PerfMatch 6 =>
      Odd (univ.filter fun P : PerfMatch 6 =>
        PerfMatch.MatchConnected P M ∧ sideParity6 GX pX P = true).card).biUnion PerfMatch.pairs
  let SupY : Finset (Sym2 (Fin 6)) :=
    (univ.filter fun M : PerfMatch 6 =>
      Odd (univ.filter fun P : PerfMatch 6 =>
        PerfMatch.MatchConnected P M ∧ sideParity6 GY pY P = true).card).biUnion PerfMatch.pairs
  have h12X : 12 ≤ SupX.card := SixCutTable.any_ref_support_card_ge_twelve hPconn _ hxX_ref hxX_other
  have h12Y : 12 ≤ SupY.card :=
    SixCutTable.any_ref_support_card_ge_twelve (PerfMatch.matchConnected_symm hPconn) _ hxY_ref hxY_other
  let allPairs6 : Finset (Sym2 (Fin 6)) := univ.filter fun e => ¬ e.IsDiag
  have hallPairs6_card : allPairs6.card = 15 := by decide
  have hSupX_sub : SupX ⊆ allPairs6 := by
    intro e he
    rcases mem_biUnion.mp he with ⟨M, _, heM⟩
    rcases mem_image.mp heM with ⟨i, _, rfl⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Sym2.mk_isDiag_iff]; exact (M.ne_self i).symm
  have hSupY_sub : SupY ⊆ allPairs6 := by
    intro e he
    rcases mem_biUnion.mp he with ⟨M, _, heM⟩
    rcases mem_image.mp heM with ⟨i, _, rfl⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Sym2.mk_isDiag_iff]; exact (M.ne_self i).symm
  have h9 : 9 ≤ (SupX ∩ SupY).card := by
    have hu := card_union_add_card_inter SupX SupY
    have hle := card_le_card (Finset.union_subset hSupX_sub hSupY_sub)
    rw [hallPairs6_card] at hle
    omega
  -- Map each pair `e = s(i, j) ∈ SupX ∩ SupY` injectively to `{c i, c j} ⊆ cutEdges G X`!
  let pairToCut (e : Sym2 (Fin 6)) : Finset (Sym2 V) :=
    (univ.filter fun k : Fin 6 => k ∈ e).image fun k => s((pX k).1, (pY k).1)
  have hptc_spec : ∀ e ∈ SupX ∩ SupY,
      pairToCut e ⊆ cutEdges G X ∧ (pairToCut e).card = 2 ∧
      ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ∩ cutEdges G X = pairToCut e := by
    intro e he
    rcases mem_inter.mp he with ⟨heX, heY⟩
    rcases mem_biUnion.mp heX with ⟨MX, hMX, heMX⟩
    rcases mem_biUnion.mp heY with ⟨MY, hMY, heMY⟩
    rcases mem_image.mp heMX with ⟨i, _, rfl⟩
    have hij : i ≠ MX.mate i := (MX.ne_self i).symm
    have hMY_mate : MY.mate i = MX.mate i := (PerfMatch.mem_pairs_iff MY i (MX.mate i)).mp heMY
    -- Obtain spanning 1-path covers on X and Y between `i` and `MX.mate i` via `sixCut_odd_A_implies_path_support`!
    obtain ⟨SX, hSX⟩ := sixCut_odd_A_implies_path_support GX hcardX3 pX hGX_deg MX (mem_filter.mp hMX).2 i
    obtain ⟨SY, hSY⟩ := sixCut_odd_A_implies_path_support GY hcardY3 pY hGY_deg MY (mem_filter.mp hMY).2 i
    let ι : Fin 2 ↪ Fin 6 :=
      ⟨fun k => if k.1 = 0 then i else MX.mate i, by
        intro a b h
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (ha.trans hb.symm)
        · simp only [ha, hb, ↓reduceIte] at h; exact absurd h.symm (MX.ne_self i)
        · simp only [ha, hb, ↓reduceIte] at h; exact absurd h (MX.ne_self i)
        · exact Fin.ext (by omega)⟩
    let μ2 : PerfMatch 2 := ⟨fun k => if k.1 = 0 then 1 else 0, by decide, by decide⟩
    have hSY' : GY.IsPathCover (m := 1) (pY ∘ ι) μ2 SY := by
      have hfun : (fun k : Fin 2 => if k.1 = 0 then i else MY.mate i) = (fun k : Fin 2 => if k.1 = 0 then i else MX.mate i) := by
        funext k; simp [hMY_mate]
      convert hSY using 2
      funext k; simp [ι, hMY_mate]
    -- Splice `SX` and `SY` through `{c i, c (MX.mate i)}`!
    obtain ⟨hHam, hCutH⟩ := splice_pathCovers (r := 1) (by omega) G X E_X E_Y
      (Subset.refl _) (Subset.refl _) vX vY (pX ∘ ι) (pY ∘ ι)
      (fun k => hc_edge (ι k)) (fun a b h => ι.injective (hc_inj h))
      hSX hSY' (PerfMatch.matchConnected_fin2 μ2 μ2)
    have hptc_eq : pairToCut s(i, MX.mate i) =
        univ.image fun k : Fin 2 => s(((pX ∘ ι) k).1, ((pY ∘ ι) k).1) := by
      ext c
      simp only [pairToCut, mem_image, mem_filter, mem_univ, true_and, Sym2.mem_iff]
      constructor
      · rintro ⟨k, rfl | rfl, rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩
        by_cases h0 : k = 0
        · subst h0; exact ⟨i, Or.inl rfl, rfl⟩
        · have h1 : k = 1 := by omega
          subst h1; exact ⟨MX.mate i, Or.inr rfl, rfl⟩
    have hptc_pair : pairToCut s(i, MX.mate i) =
        {s((pX i).1, (pY i).1), s((pX (MX.mate i)).1, (pY (MX.mate i)).1)} := by
      ext c
      simp only [pairToCut, mem_image, mem_filter, mem_univ, true_and, Sym2.mem_iff,
        mem_insert, mem_singleton]
      constructor
      · rintro ⟨k, rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨MX.mate i, Or.inr rfl, rfl⟩
    refine ⟨?_, ?_, _, hHam, hptc_eq ▸ hCutH⟩
    · rw [hptc_pair, hcut_img]
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)
    · rw [hptc_pair, card_pair (fun h => hij (hc_inj h))]
  have hptc_inj : Set.InjOn pairToCut ↑(SupX ∩ SupY) := by
    intro e₁ he₁ e₂ he₂ hEq
    have hnd1 : ¬ e₁.IsDiag := (mem_filter.mp (hSupX_sub (mem_inter.mp (Finset.mem_coe.mp he₁)).1)).2
    have hnd2 : ¬ e₂.IsDiag := (mem_filter.mp (hSupX_sub (mem_inter.mp (Finset.mem_coe.mp he₂)).1)).2
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have hmem_iff : ∀ k : Fin 6, k ∈ s(a, b) ↔ k ∈ s(c, d) := fun k => by
          have := Finset.ext_iff.mp hEq (s((pX k).1, (pY k).1))
          simp only [pairToCut, mem_image, mem_filter, mem_univ, true_and] at this
          constructor
          · intro hk
            rcases this.mp ⟨k, hk, rfl⟩ with ⟨l, hl, hlk⟩
            exact (hc_inj hlk) ▸ hl
          · intro hk
            rcases this.mpr ⟨k, hk, rfl⟩ with ⟨l, hl, hlk⟩
            exact (hc_inj hlk) ▸ hl
        have ha : a = c ∨ a = d := by simpa [Sym2.mem_iff] using (hmem_iff a).mp (by simp)
        have hb : b = c ∨ b = d := by simpa [Sym2.mem_iff] using (hmem_iff b).mp (by simp)
        have hab : a ≠ b := fun h => hnd1 (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hcd : c ≠ d := fun h => hnd2 (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
  refine le_trans h9 ?_
  refine Finset.card_le_card_of_injOn pairToCut ?_ hptc_inj
  intro e he
  exact mem_filter.mpr ⟨mem_univ _, hptc_spec e he⟩

/-- Immediate Sheehan corollary: every finite simple 4-regular graph with a Hamilton cycle `R`
whose complementary 2-factor consists of two cycles joined by 6 cut edges has a second Hamilton
cycle `H ≠ R`. -/
theorem sixCut_twoCycle_exists_second (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (hcut6 : (cutEdges G X).card = 6) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R := by
  rcases sixCut_twoCycle_second_hamilton G hreg R B_X B_Y X hR hBX hBY hdisjX hdisjY hcut6 with
    ⟨R', hR', hne, _⟩ | h9
  · exact ⟨R', hR', hne⟩
  · obtain ⟨K, hK⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 9) h9)
    rcases (mem_filter.mp hK).2 with ⟨_, hK2, H, hH, hHK⟩
    refine ⟨H, hH, ?_⟩
    intro hEq
    subst hEq
    obtain ⟨_, hcut_subR, _, _, _, _⟩ := twoCycle_decomp_edges G hreg hR hBX hBY hdisjX hdisjY
    have h6 : (H ∩ cutEdges G X).card = 6 := by
      rw [Finset.inter_eq_right.mpr hcut_subR, hcut6]
    rw [hHK] at h6
    omega

end SixCutGraph

end Sheehan
