import MathProofs.ErdosGyarfas.DiameterFour.TreeChart
import MathProofs.ErdosGyarfas.DiameterFour.TwoHubs
import MathProofs.ErdosGyarfas.DiameterFour.Completion

/-!
# Two degree-four hubs at order 42: hypotheses and shared geometry

The hypotheses `TwoDegreeFour42.Hyp`, deficit identity at W-roots, existence of a W-root with
two W-neighbours (`exists_far_two_nbrs`), and the chart-refutation interface
(`false_of_chart_labels_init0`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42

open SimpleGraph Finset RootedTree TreeChart

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The hypotheses of two degree-four hubs at order `42` with the negation of `C₄` and `C₈`
(adjacent or nonadjacent). -/
structure Hyp (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V) : Prop where
  diam : DiamLE G 4
  ne : h ≠ k
  dh : G.degree h = 4
  dk : G.degree k = 4
  cubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8
  card : Fintype.card V = 42

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

theorem symm : Hyp G k h :=
  ⟨H.diam, H.ne.symm, H.dk, H.dh, fun v hv hv' => H.cubic v hv' hv, H.no4, H.no8, H.card⟩

theorem conn : G.Connected := H.diam.1

theorem excess_le (w : V) : ∑ u ∈ layer G w 3, (G.degree u - 3) ≤ 2 := by
  have hx := sum_excess_two H.ne H.cubic
  have tx := (sum_excess_le (G := G) (layer G w 3)).trans (le_of_eq hx)
  rw [H.dh, H.dk] at tx
  omega

/-- At a W-root the deficits add up to four plus the degree excess at distance three. -/
theorem identity {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    7 * horiz G w 1 + 3 * horiz G w 2 + horiz G w 3 + 10 * surplus G w 2 +
        4 * surplus G w 3 + surplus G w 4 = 4 + ∑ u ∈ layer G w 3, (G.degree u - 3) := by
  have hmin := min_degree_of_two_hubs (by rw [H.dh]; omega) (by rw [H.dk]; omega) H.cubic
  have := wroot_identity H.diam hmin H.cubic hw hw'
  have := H.card
  omega

theorem excess_le_one {w : V} (hw : G.dist w h ≠ 3) : ∑ u ∈ layer G w 3, (G.degree u - 3) ≤ 1 := by
  have := sum_excess_le_of_notMem H.ne H.cubic (S := layer G w 3) (fun hm => hw (mem_layer.mp hm))
  rw [H.dk] at this
  omega

theorem both_of_excess {w : V} (ht : 2 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3)) :
    G.dist w h = 3 ∧ G.dist w k = 3 := by
  constructor
  · by_contra hne; have := H.excess_le_one hne; omega
  · by_contra hne; have := H.symm.excess_le_one hne; omega

theorem excess_eq_zero {w : V} (hw : G.dist w h = 4) (hw' : G.dist w k = 4) :
    ∑ u ∈ layer G w 3, (G.degree u - 3) = 0 :=
  sum_excess_eq_zero_of_notMem H.cubic (S := layer G w 3)
    (fun hm => by rw [mem_layer] at hm; omega) (fun hm => by rw [mem_layer] at hm; omega)

theorem one_le_excess {w : V} (hw : G.dist w h = 3) :
    1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3) :=
  calc 1 = G.degree h - 3 := by rw [H.dh]
    _ ≤ _ := single_le_sum (f := fun u => G.degree u - 3) (fun _ _ => Nat.zero_le _)
      (mem_layer.mpr hw)

/-- **Two far neighbours at order 42.** When `h` and `k` are nonadjacent, the two hub radius-two
balls each have at most `13` vertices and intersect, so `|W| ≥ 17` and `|S| ≤ 16`. When `h` and `k`
are adjacent, the two balls have at most `14` vertices each and intersect in at least `5` vertices
(`{h} ∪ N(h)`), so `|W| ≥ 19`, while the boundary `S'` at distance `≥ 2` from both hubs has at most
`12` vertices. In both cases the cut leaving `W` has fewer than `2|W|` edges, so some `x ∈ W` has
two `W`-neighbours. -/
theorem exists_far_two_nbrs : ∃ x y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧
    3 ≤ G.dist h x ∧ 3 ≤ G.dist k x ∧ 3 ≤ G.dist h y ∧ 3 ≤ G.dist k y ∧
    3 ≤ G.dist h z ∧ 3 ≤ G.dist k z := by
  classical
  have hc := H.conn
  let W : Finset V := univ.filter fun w => 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w
  have mW : ∀ {w}, w ∈ W ↔ 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w := fun {w} => by simp [W]
  by_cases hadj : G.Adj h k
  · -- Adjacent hubs: `|W| ≥ 19` and boundary `|S'| ≤ 12`.
    let S : Finset V := (layer G h 2 ∪ layer G k 2).filter fun s =>
      2 ≤ G.dist h s ∧ 2 ≤ G.dist k s
    have sph_adj : ∀ {v v'}, (v = h ∧ v' = k ∨ v = k ∧ v' = h) →
        #(layer G v 2) ≤ 9 := by
      intro v v' hvv
      have dv : G.degree v = 4 := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact H.dh; exact H.dk
      have dv' : G.degree v' = 4 := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact H.dk; exact H.dh
      have hav : G.Adj v v' := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj; exact hadj.symm
      have h2 := card_layer_succ_le hc v (i := 1) le_rfl
      rw [layer_one] at h2
      have hmem : v' ∈ G.neighborFinset v := (mem_neighborFinset G v v').mpr hav
      have hsum : ∑ u ∈ G.neighborFinset v, (G.degree u - 1) =
          (G.degree v' - 1) + ∑ u ∈ (G.neighborFinset v).erase v', (G.degree u - 1) :=
        (add_sum_erase _ _ hmem).symm
      have her : ∑ u ∈ (G.neighborFinset v).erase v', (G.degree u - 1) =
          ∑ _u ∈ (G.neighborFinset v).erase v', 2 :=
        sum_congr rfl fun u hu => by
          rw [mem_erase, mem_neighborFinset] at hu
          have hcub : G.degree u = 3 := by
            rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact H.cubic u hu.2.ne.symm hu.1
            · exact H.cubic u hu.1 hu.2.ne.symm
          rw [hcub]
      rw [hsum, her, sum_const, card_erase_of_mem hmem, card_neighborFinset_eq_degree, dv, dv',
        smul_eq_mul] at h2
      omega
    have bl_adj : ∀ {v v'}, (v = h ∧ v' = k ∨ v = k ∧ v' = h) → #(ball G v 2) ≤ 14 := by
      intro v v' hvv
      have dv : G.degree v = 4 := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact H.dh; exact H.dk
      have hb := card_le_card (ball_two_subset (G := G) v)
      have u1 := card_union_le (layer G v 0 ∪ layer G v 1) (layer G v 2)
      have u2 := card_union_le (layer G v 0) (layer G v 1)
      have l0 : #(layer G v 0) = 1 := by rw [layer_zero hc, card_singleton]
      have l1 : #(layer G v 1) = 4 := by rw [layer_one, card_neighborFinset_eq_degree, dv]
      have := sph_adj hvv
      omega
    have hinter : 5 ≤ #(ball G h 2 ∩ ball G k 2) := by
      have hsub : insert h (G.neighborFinset h) ⊆ ball G h 2 ∩ ball G k 2 := by
        intro u hu
        rw [mem_insert, mem_neighborFinset] at hu
        rw [mem_inter, mem_ball, mem_ball]
        rcases hu with rfl | hau
        · exact ⟨by simp, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm]; omega⟩
        · have t := dist_le_dist_add hc k h u
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm,
            SimpleGraph.dist_eq_one_iff_adj.mpr hau] at t
          exact ⟨by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hau]; omega, by omega⟩
      have c := card_le_card hsub
      rw [card_insert_of_notMem (by simp [mem_neighborFinset]), card_neighborFinset_eq_degree,
        H.dh] at c
      omega
    have hW : 19 ≤ #W := by
      have hsub : (univ : Finset V) ⊆ W ∪ (ball G h 2 ∪ ball G k 2) := by
        intro w _; rw [mem_union, mem_union, mem_ball, mem_ball, mW]; omega
      have c := card_le_card hsub
      rw [card_univ, H.card] at c
      have uW := card_union_le W (ball G h 2 ∪ ball G k 2)
      have uB := card_union_add_card_inter (ball G h 2) (ball G k 2)
      have := bl_adj (v := h) (v' := k) (Or.inl ⟨rfl, rfl⟩)
      have := bl_adj (v := k) (v' := h) (Or.inr ⟨rfl, rfl⟩)
      omega
    have hhalf : ∀ {v v'}, (v = h ∧ v' = k ∨ v = k ∧ v' = h) →
        #((layer G v 2).filter fun s => 2 ≤ G.dist v' s) ≤ 6 := by
      intro v v' hvv
      have dv : G.degree v = 4 := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact H.dh; exact H.dk
      have hav : G.Adj v v' := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hadj; exact hadj.symm
      let P : Finset V := (G.neighborFinset v).erase v'
      have hsub : ((layer G v 2).filter fun s => 2 ≤ G.dist v' s) ⊆
          P.biUnion fun p => (G.neighborFinset p).erase v := by
        intro s hs
        rw [mem_filter, mem_layer] at hs
        obtain ⟨p, hps, hp⟩ := exists_parent hc v (v := s) (by omega)
        have hvp : G.Adj v p := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
        have hpv' : p ≠ v' := by
          rintro rfl
          have := SimpleGraph.dist_eq_one_iff_adj.mpr hps
          omega
        refine mem_biUnion.mpr ⟨p, mem_erase.mpr ⟨hpv', (mem_neighborFinset G v p).mpr hvp⟩,
          mem_erase.mpr ⟨by rintro rfl; simp at hs, (mem_neighborFinset G p s).mpr hps⟩⟩
      have c1 := (card_le_card hsub).trans card_biUnion_le
      have hsum : ∑ p ∈ P, #((G.neighborFinset p).erase v) = ∑ _p ∈ P, 2 :=
        sum_congr rfl fun p hp => by
          rw [mem_erase, mem_neighborFinset] at hp
          have hcub : G.degree p = 3 := by
            rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact H.cubic p hp.2.ne.symm hp.1
            · exact H.cubic p hp.1 hp.2.ne.symm
          rw [card_erase_of_mem ((mem_neighborFinset G p v).mpr hp.2.symm),
            card_neighborFinset_eq_degree, hcub]
      rw [hsum, sum_const, smul_eq_mul, card_erase_of_mem ((mem_neighborFinset G v v').mpr hav),
        card_neighborFinset_eq_degree, dv] at c1
      omega
    have hS : #S ≤ 12 := by
      have hsub : S ⊆ ((layer G h 2).filter fun s => 2 ≤ G.dist k s) ∪
          ((layer G k 2).filter fun s => 2 ≤ G.dist h s) := by
        intro s hs
        simp only [S, mem_filter, mem_union] at hs ⊢
        rcases hs.1 with hs1 | hs1
        · exact Or.inl ⟨hs1, hs.2.2⟩
        · exact Or.inr ⟨hs1, hs.2.1⟩
      have c := (card_le_card hsub).trans (card_union_le _ _)
      have := hhalf (v := h) (v' := k) (Or.inl ⟨rfl, rfl⟩)
      have := hhalf (v := k) (v' := h) (Or.inr ⟨rfl, rfl⟩)
      omega
    have out : ∀ s ∈ S, #(W.filter (G.Adj s)) ≤ 2 := by
      intro s hs
      simp only [S, mem_filter, mem_union] at hs
      have hsh : s ≠ h ∧ s ≠ k := ⟨by rintro rfl; simp at hs, by rintro rfl; simp at hs⟩
      obtain ⟨v, hv, hvs⟩ : ∃ v, (v = h ∨ v = k) ∧ G.dist v s = 2 := by
        rcases hs.1 with hs1 | hs1
        · exact ⟨h, Or.inl rfl, mem_layer.mp hs1⟩
        · exact ⟨k, Or.inr rfl, mem_layer.mp hs1⟩
      obtain ⟨p, hps, hp⟩ := exists_parent hc v (v := s) (by omega)
      have hsub : W.filter (G.Adj s) ⊆ (G.neighborFinset s).erase p := by
        intro w hw
        rw [mem_filter, mW] at hw
        obtain ⟨⟨w1, w2⟩, hsw⟩ := hw
        rw [mem_erase, mem_neighborFinset]
        refine ⟨?_, hsw⟩
        rintro rfl
        rcases hv with rfl | rfl <;> omega
      have c := card_le_card hsub
      rw [card_erase_of_mem (by rw [mem_neighborFinset]; exact hps.symm),
        card_neighborFinset_eq_degree, H.cubic s hsh.1 hsh.2] at c
      exact c
    by_contra hno
    have inn : ∀ w ∈ W, 2 ≤ #(S.filter (G.Adj w)) := by
      intro w hw
      rw [mW] at hw
      have hwd : G.degree w = 3 :=
        H.cubic w (by rintro rfl; simp at hw) (by rintro rfl; simp at hw)
      have one : #(W.filter (G.Adj w)) ≤ 1 := by
        by_contra h2
        obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (by omega : 1 < #(W.filter (G.Adj w)))
        rw [mem_filter, mW] at hy hz
        exact hno ⟨w, y, z, hyz, hy.2, hz.2, hw.1, hw.2, hy.1.1, hy.1.2, hz.1.1, hz.1.2⟩
      have hsub : G.neighborFinset w ⊆ W.filter (G.Adj w) ∪ S.filter (G.Adj w) := by
        intro v hv
        rw [mem_neighborFinset] at hv
        have t1 := dist_adj_le hc h hv
        have t2 := dist_adj_le hc k hv
        by_cases hf : 3 ≤ G.dist h v ∧ 3 ≤ G.dist k v
        · exact mem_union_left _ (mem_filter.mpr ⟨mW.mpr hf, hv⟩)
        · refine mem_union_right _ (mem_filter.mpr ⟨?_, hv⟩)
          simp only [S, mem_filter, mem_union, mem_layer]; omega
      have c := card_le_card hsub
      rw [card_neighborFinset_eq_degree, hwd] at c
      have := card_union_le (W.filter (G.Adj w)) (S.filter (G.Adj w))
      omega
    have e := sum_card_filter_adj_comm (G := G) W S
    have lo : #W * 2 ≤ ∑ w ∈ W, #(S.filter (G.Adj w)) := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum inn
    have hi : ∑ s ∈ S, #(W.filter (G.Adj s)) ≤ #S * 2 := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum out
    omega
  · -- Nonadjacent hubs: `|W| ≥ 17` and `|S| ≤ 16`.
    let S : Finset V := layer G h 2 ∪ layer G k 2
    have hub : ∀ {v}, v = h ∨ v = k → G.degree v = 4 ∧ ∀ w, G.Adj v w → G.degree w = 3 := by
      rintro v (rfl | rfl)
      · exact ⟨H.dh, fun w hw => H.cubic w hw.ne.symm fun e => hadj (e ▸ hw)⟩
      · exact ⟨H.dk, fun w hw => H.cubic w (fun e => hadj (e ▸ hw).symm) hw.ne.symm⟩
    have sph : ∀ {v}, v = h ∨ v = k → #(layer G v 2) ≤ 8 := by
      intro v hv
      obtain ⟨dv, nb⟩ := hub hv
      have h2 := card_layer_succ_le hc v (i := 1) le_rfl
      rw [layer_one] at h2
      have e : ∑ u ∈ G.neighborFinset v, (G.degree u - 1) = ∑ _u ∈ G.neighborFinset v, 2 :=
        sum_congr rfl fun u hu => by rw [mem_neighborFinset] at hu; rw [nb u hu]
      rw [e, sum_const, card_neighborFinset_eq_degree, dv, smul_eq_mul] at h2
      exact h2
    have bl : ∀ {v}, v = h ∨ v = k → #(ball G v 2) ≤ 13 := by
      intro v hv
      have hb := card_le_card (ball_two_subset (G := G) v)
      have u1 := card_union_le (layer G v 0 ∪ layer G v 1) (layer G v 2)
      have u2 := card_union_le (layer G v 0) (layer G v 1)
      have l0 : #(layer G v 0) = 1 := by rw [layer_zero hc, card_singleton]
      have l1 : #(layer G v 1) = 4 := by
        rw [layer_one, card_neighborFinset_eq_degree, (hub hv).1]
      have := sph hv
      omega
    have hinter : 1 ≤ #(ball G h 2 ∩ ball G k 2) := by
      have hd : G.dist h k ≤ 4 := H.diam.2 h k
      have hex : ∃ m, m ∈ ball G h 2 ∩ ball G k 2 := by
        by_cases h2 : G.dist h k ≤ 2
        · exact ⟨k, mem_inter.mpr ⟨mem_ball.mpr h2, mem_ball.mpr (by simp)⟩⟩
        · by_cases h3 : G.dist h k = 3
          · obtain ⟨p, hpk, hp⟩ := exists_parent hc h (v := k) (by omega)
            have dkp : G.dist k p = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hpk.symm
            exact ⟨p, mem_inter.mpr ⟨mem_ball.mpr (by omega), mem_ball.mpr (by omega)⟩⟩
          · have h4 : G.dist h k = 4 := by omega
            obtain ⟨p, hpk, hp⟩ := exists_parent hc h (v := k) (by omega)
            obtain ⟨m, hmp, hm⟩ := exists_parent hc h (v := p) (by omega)
            have dkm : G.dist k m ≤ 2 := by
              have t := dist_le_dist_add hc k p m
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hpk.symm,
                SimpleGraph.dist_eq_one_iff_adj.mpr hmp.symm] at t
              omega
            exact ⟨m, mem_inter.mpr ⟨mem_ball.mpr (by omega), mem_ball.mpr dkm⟩⟩
      obtain ⟨m, hm⟩ := hex
      exact Finset.card_pos.mpr ⟨m, hm⟩
    have hW : 17 ≤ #W := by
      have hsub : (univ : Finset V) ⊆ W ∪ (ball G h 2 ∪ ball G k 2) := by
        intro w _; rw [mem_union, mem_union, mem_ball, mem_ball, mW]; omega
      have c := card_le_card hsub
      rw [card_univ, H.card] at c
      have uW := card_union_le W (ball G h 2 ∪ ball G k 2)
      have uB := card_union_add_card_inter (ball G h 2) (ball G k 2)
      have := bl (v := h) (Or.inl rfl)
      have := bl (v := k) (Or.inr rfl)
      omega
    have out : ∀ s ∈ S, #(W.filter (G.Adj s)) ≤ 2 := by
      intro s hs
      by_cases hsh : s = h ∨ s = k
      · have e : W.filter (G.Adj s) = ∅ := by
          refine filter_eq_empty_iff.mpr fun w hw hsw => ?_
          rw [mW] at hw
          have := SimpleGraph.dist_eq_one_iff_adj.mpr hsw
          rcases hsh with rfl | rfl <;> omega
        rw [e, card_empty]; omega
      · rw [not_or] at hsh
        obtain ⟨v, hv, hvs⟩ : ∃ v, (v = h ∨ v = k) ∧ G.dist v s = 2 := by
          rcases mem_union.mp hs with hs | hs
          · exact ⟨h, Or.inl rfl, mem_layer.mp hs⟩
          · exact ⟨k, Or.inr rfl, mem_layer.mp hs⟩
        obtain ⟨p, hps, hp⟩ := exists_parent hc v (v := s) (by omega)
        have hsub : W.filter (G.Adj s) ⊆ (G.neighborFinset s).erase p := by
          intro w hw
          rw [mem_filter, mW] at hw
          obtain ⟨⟨w1, w2⟩, hsw⟩ := hw
          rw [mem_erase, mem_neighborFinset]
          refine ⟨?_, hsw⟩
          rintro rfl
          rcases hv with rfl | rfl <;> omega
        have c := card_le_card hsub
        rw [card_erase_of_mem (by rw [mem_neighborFinset]; exact hps.symm),
          card_neighborFinset_eq_degree, H.cubic s hsh.1 hsh.2] at c
        exact c
    by_contra hno
    have inn : ∀ w ∈ W, 2 ≤ #(S.filter (G.Adj w)) := by
      intro w hw
      rw [mW] at hw
      have hwd : G.degree w = 3 :=
        H.cubic w (by rintro rfl; simp at hw) (by rintro rfl; simp at hw)
      have one : #(W.filter (G.Adj w)) ≤ 1 := by
        by_contra h2
        obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (by omega : 1 < #(W.filter (G.Adj w)))
        rw [mem_filter, mW] at hy hz
        exact hno ⟨w, y, z, hyz, hy.2, hz.2, hw.1, hw.2, hy.1.1, hy.1.2, hz.1.1, hz.1.2⟩
      have hsub : G.neighborFinset w ⊆ W.filter (G.Adj w) ∪ S.filter (G.Adj w) := by
        intro v hv
        rw [mem_neighborFinset] at hv
        have t1 := dist_adj_le hc h hv
        have t2 := dist_adj_le hc k hv
        by_cases hf : 3 ≤ G.dist h v ∧ 3 ≤ G.dist k v
        · exact mem_union_left _ (mem_filter.mpr ⟨mW.mpr hf, hv⟩)
        · refine mem_union_right _ (mem_filter.mpr ⟨?_, hv⟩)
          rw [mem_union, mem_layer, mem_layer]; omega
      have c := card_le_card hsub
      rw [card_neighborFinset_eq_degree, hwd] at c
      have := card_union_le (W.filter (G.Adj w)) (S.filter (G.Adj w))
      omega
    have e := sum_card_filter_adj_comm (G := G) W S
    have lo : #W * 2 ≤ ∑ w ∈ W, #(S.filter (G.Adj w)) := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum inn
    have hi : ∑ s ∈ S, #(W.filter (G.Adj s)) ≤ #S * 2 := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum out
    have hS : #S ≤ 16 := by
      have h1 : #S ≤ #(layer G h 2) + #(layer G k 2) := card_union_le _ _
      have := sph (v := h) (Or.inl rfl)
      have := sph (v := k) (Or.inr rfl)
      omega
    omega

/-- **Refuting a chart using `init 42 E cl 0 0`.** -/
theorem false_of_chart_labels_init0 (g : ℕ → V) {E : List (ℕ × ℕ)} {cl : List ℕ}
    (hErange : ∀ e ∈ E, e.1 < 42 ∧ e.2 < 42) (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < 42, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p q : ℕ} (hp : p < 42) (hq : q < 42)
    (hgp : g p = h) (hgq : g q = k)
    (href : Completion.Refuted 42 [(p, 4), (q, 4)] (Completion.init 42 E cl 0 0)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 42 → j < 42 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) H.card
    (by omega : 0 < 42) (by omega : 0 < 42) G.irrefl (fun i hi => ?_) H.no4 H.no8
    H.diam href
  rw [Completion.degOf_two]
  split_ifs with hiq
  · rcases hiq with rfl | rfl
    · rw [hgp, H.dh]
    · rw [hgq, H.dk]
  · rw [not_or] at hiq
    exact H.cubic _ (fun e => hiq.1 (inj hi hp (e.trans hgp.symm)))
      (fun e => hiq.2 (inj hi hq (e.trans hgq.symm)))

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42
