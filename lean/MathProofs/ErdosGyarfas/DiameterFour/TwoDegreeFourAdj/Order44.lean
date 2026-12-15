import MathProofs.ErdosGyarfas.DiameterFour.TreeChart
import MathProofs.ErdosGyarfas.DiameterFour.TwoHubs
import MathProofs.ErdosGyarfas.DiameterFour.Completion
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CaseT0
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj.Certs44

/-!
# Adjacent degree-four hubs at order `44`

No finite simple graph of diameter at most four on `44` vertices with two adjacent degree-four
hubs `h ≠ k` and all remaining vertices cubic can avoid both `C₄` and `C₈` (`false_of_44`).

Proof structure:
1. `Hyp44.false_of_t0`: no W-root can be at distance four from both hubs. At such a root `x`,
   `h₃ + b₄ = 2` and all other deficits vanish; `(h₃, b₄) = (0, 2)` is impossible by the cone
   surplus count (`false_of_a1`), and `(h₃, b₄) = (2, 0)` has one cross-branch edge inside layer
   three, refuted universally for all rim hub placements by `Certs44.ref_44_t0`.
2. `Hyp44.exists_far_two_nbrs`: `|W| ≥ 21` and the boundary `S` at distance `≥ 2` from both hubs
   has `|S| ≤ 12`, so `2|S| ≤ 24 < 42 ≤ 2|W|` gives a W-root `x` with two W-neighbours `y ≠ z`.
3. `Hyp44.false_of_44`: by `false_of_t0`, each of `x, y, z` sees a hub at distance three.
   - If `x` sees both hubs (`t = 2`), `h k` is already a horizontal edge inside branch `3`, forcing
     `h₁ = h₂ = b₂ = b₃ = 0` and `h₃ ≤ 4`; yet `y` and `z` each contribute a cross-branch
     horizontal edge from branches `1` and `2`, giving `h₃ ≥ 6`, contradiction.
   - If `x` sees one hub `h` (`t = 1`), `h₁ = h₂ = b₂ = b₃ = 0` and `h₃ ≤ 3`; neither `y` nor `z`
     can see `k` at distance three (else `h k` closes a `C₈` through `x`), so both see `h`, giving
     two cross-branch horizontal edges and `h₃ ≥ 4`, contradiction.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj

open SimpleGraph Finset RootedTree TreeChart TwoDegreeFour42

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Hypotheses of two adjacent degree-four hubs at order `44` with no `C₄` and no `C₈`. -/
structure Hyp44 (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V) : Prop where
  diam : DiamLE G 4
  ne : h ≠ k
  dh : G.degree h = 4
  dk : G.degree k = 4
  cubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3
  adj : G.Adj h k
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8
  card : Fintype.card V = 44

variable {h k : V}

namespace Hyp44

variable (H : Hyp44 G h k)
include H

theorem symm : Hyp44 G k h :=
  ⟨H.diam, H.ne.symm, H.dk, H.dh, fun v hv hv' => H.cubic v hv' hv, H.adj.symm,
    H.no4, H.no8, H.card⟩

theorem conn : G.Connected := H.diam.1

theorem excess_le (w : V) : ∑ u ∈ layer G w 3, (G.degree u - 3) ≤ 2 := by
  have hx := sum_excess_two H.ne H.cubic
  have tx := (sum_excess_le (G := G) (layer G w 3)).trans (le_of_eq hx)
  rw [H.dh, H.dk] at tx
  omega

/-- At a W-root at order `44`, the deficits sum to `2 + t(w)`. -/
theorem identity {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    7 * horiz G w 1 + 3 * horiz G w 2 + horiz G w 3 + 10 * surplus G w 2 +
        4 * surplus G w 3 + surplus G w 4 = 2 + ∑ u ∈ layer G w 3, (G.degree u - 3) := by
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

/-- **Order 44, `t = 0`, two rim folds.** Counting contradiction via `fold` and `eq_of_cone`. -/
theorem false_of_a1 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0) (b4 : surplus G x 4 = 2) : False := by
  have hc := H.conn
  have wr : ∀ {y}, G.Adj x y → 3 ≤ G.dist h y ∧ 3 ≤ G.dist k y := fun {y} hy => by
    have t1 := dist_le_dist_add hc x y h
    have t2 := dist_le_dist_add hc x y k
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hy] at t1 t2
    rw [SimpleGraph.dist_comm (u := h), SimpleGraph.dist_comm (u := k)]
    omega
  have s1 : ∀ {y}, G.Adj x y → surplus G y 3 ≤ 1 := fun {y} hy => by
    have := H.identity (wr hy).1 (wr hy).2
    have := H.excess_le y
    omega
  have two : ∀ {y}, G.Adj x y → 1 ≤ surplus G y 3 → G.dist y h = 3 := fun {y} hy hs => by
    have := H.identity (wr hy).1 (wr hy).2
    exact (H.both_of_excess (by omega)).1
  have d1 : ∀ {y}, G.Adj x y → G.dist x y = 1 := fun hy => SimpleGraph.dist_eq_one_iff_adj.mpr hy
  obtain ⟨r₁, hr₁, n₁⟩ := exists_two_le_nbrAt (rfl : 4 = 3 + 1) (by omega : 1 ≤ surplus G x 4)
  by_cases n3 : 3 ≤ nbrAt G x r₁ 3
  · obtain ⟨p₁, p₂, p₃, h12, h13, h23, d₁, d₂, d₃, a₁, a₂, a₃⟩ := exists_three_nbrAt n3
    obtain ⟨y, hy, hyr, e₁, e₂⟩ := fold hc b2 H.no8 hr₁ d₁ d₂ h12 a₁.symm a₂.symm
    obtain ⟨y', hy', hyr', -, e₃⟩ := fold hc b2 H.no8 hr₁ d₁ d₃ h13 a₁.symm a₃.symm
    obtain rfl := eq_of_cone hc b2 b3 H.no8 (d1 hy) (d1 hy') hr₁ hyr hyr'
    have := three_le_nbrAt e₁ e₂ e₃ a₁ a₂ a₃ h12 h13 h23
    have := sub_one_le_surplus (rfl : 3 = 2 + 1) hyr
    have := s1 hy
    omega
  · obtain ⟨r₂, hne, hr₂, n₂⟩ := exists_second (rfl : 4 = 3 + 1) hr₁ (by omega) (by omega)
    obtain ⟨p₁, p₂, h12, d₁, d₂, a₁, a₂⟩ := exists_two_nbrAt n₁
    obtain ⟨p₃, p₄, h34, d₃, d₄, a₃, a₄⟩ := exists_two_nbrAt n₂
    obtain ⟨y, hy, hyr, e₁, e₂⟩ := fold hc b2 H.no8 hr₁ d₁ d₂ h12 a₁.symm a₂.symm
    obtain ⟨y', hy', hyr', e₃, e₄⟩ := fold hc b2 H.no8 hr₂ d₃ d₄ h34 a₃.symm a₄.symm
    have m₁ := two_le_nbrAt e₁ e₂ a₁ a₂ h12
    have m₂ := two_le_nbrAt e₃ e₄ a₃ a₄ h34
    have yh := two hy (by have := sub_one_le_surplus (rfl : 3 = 2 + 1) hyr; omega)
    have yh' := two hy' (by have := sub_one_le_surplus (rfl : 3 = 2 + 1) hyr'; omega)
    obtain rfl := eq_of_cone hc b2 b3 H.no8 (d1 hy) (d1 hy') hxh yh yh'
    have := two_le_surplus (rfl : 3 = 2 + 1) (Ne.symm hne) hyr hyr' m₁ m₂
    have := s1 hy
    omega

/-- **Order 44, `t = 0`, one edge inside layer three.** Normalized to `(10, 14)` and refuted by
the universal hub-independent certificate `Certs44.ref_44_t0`. -/
theorem false_of_a2 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (h3 : horiz G x 3 = 2)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0) (b4 : surplus G x 4 = 0) : False := by
  have hc := H.conn
  have cub : ∀ {w}, G.dist x w ≤ 3 → G.degree w = 3 := fun hw =>
    H.cubic _ (by rintro rfl; omega) (by rintro rfl; omega)
  obtain ⟨u, v, du, dv, huv⟩ := exists_adj_of_horiz_pos (G := G) (y := x) (i := 3) (by omega)
  obtain ⟨pu, hpuu, epu⟩ := exists_parent hc x (by omega : 0 < G.dist x u)
  obtain ⟨a, hapu, ea⟩ := exists_parent hc x (by omega : 0 < G.dist x pu)
  obtain ⟨pv, hpvv, epv⟩ := exists_parent hc x (by omega : 0 < G.dist x v)
  obtain ⟨b, hbpv, eb⟩ := exists_parent hc x (by omega : 0 < G.dist x pv)
  have hxa : G.Adj x a := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have hxb : G.Adj x b := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  -- `u` and `v` lie in different branches of `x`.
  have hab : a ≠ b := by
    rintro rfl
    have ah : 3 ≤ G.dist h a := by
      have := dist_le_dist_add hc x a h; rw [SimpleGraph.dist_comm]; omega
    have ak : 3 ≤ G.dist k a := by
      have := dist_le_dist_add hc x a k; rw [SimpleGraph.dist_comm]; omega
    have au : ∀ {p w}, G.Adj a p → G.Adj p w → G.dist x w = 3 → G.dist a w = 2 := by
      intro p w hap hpw hw
      have t1 := dist_le_dist_add hc a p w
      have t2 := dist_le_dist_add hc x a w
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hap, SimpleGraph.dist_eq_one_iff_adj.mpr hpw] at t1
      omega
    have := two_le_horiz (au hapu hpuu du) (au hbpv hpvv dv) huv
    have := H.identity ah ak
    have := H.excess_le a
    omega
  obtain ⟨c, hxc, hca, hcb, -⟩ := exists_third_nbr (cub (by simp)) hxa hxb hab
  obtain ⟨f₀, hT₀, hf1, hf2, -⟩ :=
    exists_isTree hc (fun hw => cub (by omega)) h1 h2 b2 b3 hxa hxb hxc hab hca.symm hcb.symm
  obtain ⟨lu, hlu, hlu', hflu⟩ := hT₀.cover₃ hc du
  obtain ⟨lv, hlv, hlv', hflv⟩ := hT₀.cover₃ hc dv
  have hanc_u : anc lu = 1 := by
    have hp := hT₀.up lu hlu hlu' pu (hflu ▸ hpuu.symm) (by omega)
    have hpu_adj : G.Adj (f₀ (par lu)) (f₀ 1) := by rw [← hp, hf1]; exact hapu.symm
    have hpar_lt : par lu < 10 := par_lt_ten lu hlu'
    have hpar4 : 4 ≤ par lu := (anc_of_three lu hlu' hlu).2.2.2.1
    obtain ⟨j, hj, hmj, hj1⟩ := hT₀.nbr (par lu) hpar_lt (f₀ 1) hpu_adj
    have hjeq : j = 1 := hT₀.inj j hj 1 (by decide) hj1.symm
    rw [hjeq] at hmj
    have hpp : 1 = par (par lu) := by
      rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · have := lay_par 1 (by decide) (by decide); rw [h] at this
        have := lay_two_three (par lu) (by omega) hpar4
        have : chartLayer 1 = 1 := rfl
        omega
    rw [par_par_eq_anc lu hlu' hlu] at hpp; exact hpp.symm
  have hanc_v : anc lv = 2 := by
    have hp := hT₀.up lv hlv hlv' pv (hflv ▸ hpvv.symm) (by omega)
    have hpv_adj : G.Adj (f₀ (par lv)) (f₀ 2) := by rw [← hp, hf2]; exact hbpv.symm
    have hpar_lt : par lv < 10 := par_lt_ten lv hlv'
    have hpar4 : 4 ≤ par lv := (anc_of_three lv hlv' hlv).2.2.2.1
    obtain ⟨j, hj, hmj, hj2⟩ := hT₀.nbr (par lv) hpar_lt (f₀ 2) hpv_adj
    have hjeq : j = 2 := hT₀.inj j hj 2 (by decide) hj2.symm
    rw [hjeq] at hmj
    have hpp : 2 = par (par lv) := by
      rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · have := lay_par 2 (by decide) (by decide); rw [h] at this
        have := lay_two_three (par lv) (by omega) hpar4
        have : chartLayer 2 = 1 := rfl
        omega
    rw [par_par_eq_anc lv hlv' hlv] at hpp; exact hpp.symm
  have hlu_lt14 : lu < 14 := by unfold anc at hanc_u; split_ifs at hanc_u <;> omega
  have hlv_ge14 : 14 ≤ lv ∧ lv < 18 := by unfold anc at hanc_v; split_ifs at hanc_v <;> omega
  let f := f₀ ∘ toLeaf lu ∘ toLeaf lv
  have hT : IsTree G x f := (hT₀.comp (isAut_toLeaf lu hlu' hlu)).comp (isAut_toLeaf lv hlv' hlv)
  have hf10 : f 10 = u := by
    change f₀ (toLeaf lu (toLeaf lv 10)) = u
    rw [toLeaf_of_anc_ne lv hlv' hlv 10 (by decide) (by rw [hanc_v]; decide)]
    have h10 := toLeaf_first lu hlu' hlu
    have hdiv : (lu - 10) / 4 = 0 := by omega
    rw [hdiv] at h10; simpa using congrArg f₀ h10 |>.trans hflu
  have hf14 : f 14 = v := by
    change f₀ (toLeaf lu (toLeaf lv 14)) = v
    have h14 := toLeaf_first lv hlv' hlv
    have hdiv : (lv - 10) / 4 = 1 := by omega
    rw [hdiv] at h14; simp only [Nat.mul_one] at h14
    rw [h14, toLeaf_of_anc_ne lu hlu' hlu lv hlv' (by omega), hflv]
  have ha10_14 : G.Adj (f 10) (f 14) := by rw [hf10, hf14]; exact huv
  have hh_all := all_horiz_of_eq hc hT (es := [(10, 14)]) (by decide)
    (by intro e he; simp at he; subst he; exact ⟨by decide, by decide, by decide, ha10_14⟩)
    (by simp [h3])
  obtain ⟨-, g, hgt, hErange, hE, hCl, hfar, hrim⟩ :=
    TreeChart.exists_labels hc hT (n := 44) (near := []) (hor := [(10, 14)]) (rlist := [])
      (fun l hl hl' => by simp [excessOf]; exact cub (by rw [(hT.dists_three hl hl').1]))
      (by decide) (by decide)
      (by intro e he; simp at he; subst he; exact ha10_14)
      hh_all (by simp) (fun _ hm => by cases hm)
      (fun r dr => nbrAt_le_two_of_tree hc hT H.no4 H.no8 dr)
      (fun r dr nr => by
        have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr; omega)
      (by simp; decide)
  obtain ⟨p, hp22, hp44, hgp, -⟩ := hrim h hxh
  obtain ⟨q, hq22, hq44, hgq, -⟩ := hrim k hxk
  have hp_mem : p ∈ allRim 44 := by
    simp only [allRim, List.mem_map, List.mem_range]
    exact ⟨p - 22, by omega, by omega⟩
  have hq_mem : q ∈ allRim 44 := by
    simp only [allRim, List.mem_map, List.mem_range]
    exact ⟨q - 22, by omega, by omega⟩
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 44 → j < 44 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) H.card
    (by omega : 0 < 44) (by omega : 0 < 44) G.irrefl (fun i hi => ?_) H.no4 H.no8 H.diam
    (Certs44.ref_44_t0 p q hp_mem hq_mem)
  rw [Completion.degOf_two]
  split_ifs with hiq
  · rcases hiq with rfl | rfl
    · rw [hgp, H.dh]
    · rw [hgq, H.dk]
  · rw [not_or] at hiq
    exact H.cubic _ (fun e => hiq.1 (inj hi hp44 (e.trans hgp.symm)))
      (fun e => hiq.2 (inj hi hq44 (e.trans hgq.symm)))

/-- **No W-root sees neither hub at distance three.** -/
theorem false_of_t0 {x : V} (hxh : G.dist x h = 4) (hxk : G.dist x k = 4) : False := by
  have hw1 : 3 ≤ G.dist h x := by rw [SimpleGraph.dist_comm]; omega
  have hw2 : 3 ≤ G.dist k x := by rw [SimpleGraph.dist_comm]; omega
  have hi := H.identity hw1 hw2
  have h0 := H.excess_eq_zero hxh hxk
  have n1 := horiz_ne_one (G := G) x 1
  have n2 := horiz_ne_one (G := G) x 2
  have n3 := horiz_ne_one (G := G) x 3
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  by_cases h3 : horiz G x 3 = 0
  · exact H.false_of_a1 hxh hxk b2 b3 (by omega)
  · exact H.false_of_a2 hxh hxk (by omega) (by omega) (by omega) b2 b3 (by omega)

/-- **Two far neighbours at order `44` with adjacent hubs.** `|W| ≥ 21` and the boundary `S` at
distance `≥ 2` from both hubs has `|S| ≤ 12`, so `2|S| ≤ 24 < 42 ≤ 2|W|`. -/
theorem exists_far_two_nbrs : ∃ x y z, y ≠ z ∧ G.Adj x y ∧ G.Adj x z ∧
    3 ≤ G.dist h x ∧ 3 ≤ G.dist k x ∧ 3 ≤ G.dist h y ∧ 3 ≤ G.dist k y ∧
    3 ≤ G.dist h z ∧ 3 ≤ G.dist k z := by
  classical
  have hc := H.conn
  let W : Finset V := univ.filter fun w => 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w
  let S : Finset V := (layer G h 2 ∪ layer G k 2).filter fun s =>
    2 ≤ G.dist h s ∧ 2 ≤ G.dist k s
  have mW : ∀ {w}, w ∈ W ↔ 3 ≤ G.dist h w ∧ 3 ≤ G.dist k w := fun {w} => by simp [W]
  have sph_adj : ∀ {v v'}, (v = h ∧ v' = k ∨ v = k ∧ v' = h) → #(layer G v 2) ≤ 9 := by
    intro v v' hvv
    have dv : G.degree v = 4 := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact H.dh; exact H.dk
    have dv' : G.degree v' = 4 := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact H.dk; exact H.dh
    have hav : G.Adj v v' := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact H.adj; exact H.adj.symm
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
      · exact ⟨by simp, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr H.adj.symm]; omega⟩
      · have t := dist_le_dist_add hc k h u
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr H.adj.symm,
          SimpleGraph.dist_eq_one_iff_adj.mpr hau] at t
        exact ⟨by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hau]; omega, by omega⟩
    have c := card_le_card hsub
    rw [card_insert_of_notMem (by simp [mem_neighborFinset]), card_neighborFinset_eq_degree,
      H.dh] at c
    omega
  have hW : 21 ≤ #W := by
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
    have hav : G.Adj v v' := by rcases hvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact H.adj; exact H.adj.symm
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

/-- **Order `44` with adjacent degree-four hubs is impossible.** -/
theorem false_of_44 : False := by
  have hc := H.conn
  have ht : ∀ w, 3 ≤ G.dist h w → 3 ≤ G.dist k w → G.dist w h = 3 ∨ G.dist w k = 3 := by
    intro w hwh hwk
    by_contra hnot
    rw [not_or] at hnot
    have dh4 : G.dist w h = 4 := by
      have := H.diam.2 w h; rw [SimpleGraph.dist_comm] at hwh; omega
    have dk4 : G.dist w k = 4 := by
      have := H.diam.2 w k; rw [SimpleGraph.dist_comm] at hwk; omega
    exact H.false_of_t0 dh4 dk4
  obtain ⟨x, y, z, hyz, hxy, hxz, hxh, hxk, hyh, hyk, hzh, hzk⟩ := H.exists_far_two_nbrs
  have solve_from_h : ∀ (h' k' : V) (H' : Hyp44 G h' k'),
      3 ≤ G.dist h' x → 3 ≤ G.dist k' x → 3 ≤ G.dist h' y → 3 ≤ G.dist k' y →
      3 ≤ G.dist h' z → 3 ≤ G.dist k' z → G.dist x h' = 3 → False := by
    intro h' k' H' hxh' hxk' hyh' hyk' hzh' hzk' dxh
    have ht' : ∀ w, 3 ≤ G.dist h' w → 3 ≤ G.dist k' w → G.dist w h' = 3 ∨ G.dist w k' = 3 := by
      intro w hwh hwk
      by_contra hnot
      rw [not_or] at hnot
      have dh4 : G.dist w h' = 4 := by
        have := H'.diam.2 w h'; rw [SimpleGraph.dist_comm] at hwh; omega
      have dk4 : G.dist w k' = 4 := by
        have := H'.diam.2 w k'; rw [SimpleGraph.dist_comm] at hwk; omega
      exact H'.false_of_t0 dh4 dk4
    have hcub2 : ∀ {w}, G.dist x w ≤ 2 → G.degree w = 3 := fun hw =>
      H'.cubic _ (by rintro rfl; rw [SimpleGraph.dist_comm] at hxh'; omega)
        (by rintro rfl; rw [SimpleGraph.dist_comm] at hxk'; omega)
    obtain ⟨c, hxc, hcy, hcz, -⟩ := exists_third_nbr (hcub2 (by simp)) hxy hxz hyz
    have hi := H'.identity hxh' hxk'
    have hex := H'.excess_le x
    by_cases dxk : G.dist x k' = 3
    · -- `t(x) = 2`: `h' k'` is already a horizontal edge in layer `3`, forcing `h₃ ≥ 2` and
      -- `h₁ = h₂ = b₂ = b₃ = 0`, `h₃ ≤ 4`. Yet `y` and `z` each contribute a cross-branch
      -- horizontal edge from branches `1` and `2`, giving `h₃ ≥ 6`, contradiction.
      have hhk2 : 2 ≤ horiz G x 3 := two_le_horiz dxh dxk H'.adj
      have h1 : horiz G x 1 = 0 := by omega
      have h2 : horiz G x 2 = 0 := by omega
      have b2 : surplus G x 2 = 0 := by omega
      have b3 : surplus G x 3 = 0 := by omega
      obtain ⟨f, hT, hf1, hf2, -⟩ :=
        exists_isTree hc hcub2 h1 h2 b2 b3 hxy hxz hxc hyz hcy.symm hcz.symm
      obtain ⟨lh, hlh, hlh', hflh⟩ := hT.cover₃ hc dxh
      obtain ⟨lk, hlk, hlk', hflk⟩ := hT.cover₃ hc dxk
      have hne_lk : lh ≠ lk := fun e => H'.ne (hflh.symm.trans ((congrArg f e).trans hflk))
      have anc3 : ∀ {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22),
          3 ≤ G.dist (f l) y → 3 ≤ G.dist (f l) z → anc l = 3 := by
        intro l hl hl' dly dlz
        obtain ⟨ha0, ha4, -, -, -, -, -⟩ := anc_of_three l hl' hl
        have da := hT.dist_anc hc hl hl'
        have hne1 : anc l ≠ 1 := fun e => by rw [e, hf1, SimpleGraph.dist_comm] at da; omega
        have hne2 : anc l ≠ 2 := fun e => by rw [e, hf2, SimpleGraph.dist_comm] at da; omega
        omega
      have halh : anc lh = 3 := anc3 hlh hlh' (hflh ▸ hyh') (hflh ▸ hzh')
      have halk : anc lk = 3 := anc3 hlk hlk' (hflk ▸ hyk') (hflk ▸ hzk')
      have hlh18 : 18 ≤ lh := by unfold anc at halh; split_ifs at halh <;> omega
      have hlk18 : 18 ≤ lk := by unfold anc at halk; split_ifs at halk <;> omega
      -- `y` sees `h'` or `k'` at distance three → horizontal edge `(u₁, v₁)` with `anc u₁ = 1`.
      obtain ⟨u₁, v₁, hu1, hu1', hv1, hv1', hau1, hav1, ha1⟩ :
          ∃ u₁ v₁, 10 ≤ u₁ ∧ u₁ < 22 ∧ 18 ≤ v₁ ∧ v₁ < 22 ∧ anc u₁ = 1 ∧ anc v₁ = 3 ∧
            G.Adj (f u₁) (f v₁) := by
        rcases ht' y hyh' hyk' with dyh | dyk
        · obtain ⟨u₁, hu1, hu1', hau1, ha1⟩ :=
            exists_horiz_of_dist_three hc hT h1 h2 (b := 1) (c := lh) (by decide) (by decide)
              hlh hlh' (by rw [hf1, hflh]; exact dyh)
          exact ⟨u₁, lh, hu1, hu1', hlh18, hlh', hau1, halh, ha1⟩
        · obtain ⟨u₁, hu1, hu1', hau1, ha1⟩ :=
            exists_horiz_of_dist_three hc hT h1 h2 (b := 1) (c := lk) (by decide) (by decide)
              hlk hlk' (by rw [hf1, hflk]; exact dyk)
          exact ⟨u₁, lk, hu1, hu1', hlk18, hlk', hau1, halk, ha1⟩
      -- `z` sees `h'` or `k'` at distance three → horizontal edge `(u₂, v₂)` with `anc u₂ = 2`.
      obtain ⟨u₂, v₂, hu2, hu2', hv2, hv2', hau2, hav2, ha2⟩ :
          ∃ u₂ v₂, 10 ≤ u₂ ∧ u₂ < 22 ∧ 18 ≤ v₂ ∧ v₂ < 22 ∧ anc u₂ = 2 ∧ anc v₂ = 3 ∧
            G.Adj (f u₂) (f v₂) := by
        rcases ht' z hzh' hzk' with dzh | dzk
        · obtain ⟨u₂, hu2, hu2', hau2, ha2⟩ :=
            exists_horiz_of_dist_three hc hT h1 h2 (b := 2) (c := lh) (by decide) (by decide)
              hlh hlh' (by rw [hf2, hflh]; exact dzh)
          exact ⟨u₂, lh, hu2, hu2', hlh18, hlh', hau2, halh, ha2⟩
        · obtain ⟨u₂, hu2, hu2', hau2, ha2⟩ :=
            exists_horiz_of_dist_three hc hT h1 h2 (b := 2) (c := lk) (by decide) (by decide)
              hlk hlk' (by rw [hf2, hflk]; exact dzk)
          exact ⟨u₂, lk, hu2, hu2', hlk18, hlk', hau2, halk, ha2⟩
      have hu1_lt14 : u₁ < 14 := by unfold anc at hau1; split_ifs at hau1 <;> omega
      have hu2_range : 14 ≤ u₂ ∧ u₂ < 18 := by unfold anc at hau2; split_ifs at hau2 <;> omega
      let a3 := min lh lk
      let b3' := max lh lk
      have ha3b3 : a3 < b3' ∧ 18 ≤ a3 ∧ b3' < 22 ∧ G.Adj (f a3) (f b3') := by
        rcases lt_or_gt_of_ne hne_lk with hlt | hlt
        · exact ⟨by omega, by omega, by omega, by
            simp only [a3, b3', min_eq_left hlt.le, max_eq_right hlt.le, hflh, hflk]; exact H'.adj⟩
        · exact ⟨by omega, by omega, by omega, by
            simp only [a3, b3', min_eq_right hlt.le, max_eq_left hlt.le, hflh, hflk]; exact H'.adj.symm⟩
      have h6 := two_mul_le_horiz_of_tree hc hT (es := [(u₁, v₁), (u₂, v₂), (a3, b3')])
        (by
          simp [show u₁ ≠ u₂ by omega, show u₁ ≠ a3 by omega, show u₂ ≠ a3 by omega])
        (by
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨hu1, by omega, hv1', ha1⟩
          · exact ⟨hu2, by omega, hv2', ha2⟩
          · exact ⟨by omega, ha3b3.1, ha3b3.2.2.1, ha3b3.2.2.2⟩)
      simp only [List.length_cons, List.length_nil] at h6
      omega
    · -- `t(x) = 1`: `h₁ = h₂ = b₂ = b₃ = 0` and `h₃ ≤ 3`. Neither `y` nor `z` can see `k'` at
      -- distance three (else `h' k'` closes a `C₈`), so both see `h'`, giving `h₃ ≥ 4`.
      have hdk4 : G.dist x k' = 4 := by
        have := H'.diam.2 x k'; rw [SimpleGraph.dist_comm] at hxk'; omega
      have hex1 : ∑ u ∈ layer G x 3, (G.degree u - 3) ≤ 1 := H'.symm.excess_le_one dxk
      have hn2 := horiz_ne_one (G := G) x 2
      have h1 : horiz G x 1 = 0 := by omega
      have h2 : horiz G x 2 = 0 := by omega
      have b2 : surplus G x 2 = 0 := by omega
      have b3 : surplus G x 3 = 0 := by omega
      obtain ⟨f, hT, hf1, hf2, -⟩ :=
        exists_isTree hc hcub2 h1 h2 b2 b3 hxy hxz hxc hyz hcy.symm hcz.symm
      obtain ⟨lh, hlh, hlh', hflh⟩ := hT.cover₃ hc dxh
      have halh : anc lh = 3 := by
        obtain ⟨ha0, ha4, -, -, -, -, -⟩ := anc_of_three lh hlh' hlh
        have da := hT.dist_anc hc hlh hlh'
        have hne1 : anc lh ≠ 1 := fun e => by rw [e, hf1, hflh, SimpleGraph.dist_comm] at da; omega
        have hne2 : anc lh ≠ 2 := fun e => by rw [e, hf2, hflh, SimpleGraph.dist_comm] at da; omega
        omega
      have hlh18 : 18 ≤ lh := by unfold anc at halh; split_ifs at halh <;> omega
      -- Neither `f 1 = y` nor `f 2 = z` can be at distance three from `k'`.
      have not_k3 : ∀ b : ℕ, b = 1 ∨ b = 2 → G.dist (f b) k' ≠ 3 := by
        intro b hb dbk
        have db1 : G.dist x (f b) = 1 := by
          rcases hb with rfl | rfl <;> rw [hT.dist _ (by decide)] <;> decide
        have hfb_adj : G.Adj x (f b) := SimpleGraph.dist_eq_one_iff_adj.mp db1
        obtain ⟨p, q, hbp, hpq, hqk, dxp, dxq⟩ := dist_three_step_layer4 hc db1 hdk4 dbk
        obtain ⟨hxc3, hc3p, hph⟩ := hT.path_three hlh hlh'
        obtain ⟨dh3, dph2, dc31⟩ := hT.dists_three hlh hlh'
        rw [halh] at hxc3 hc3p dc31
        rw [hflh] at hph dh3
        have hfb_ne : f b ≠ f 3 := fun e => by
          have := hT.inj b (by omega) 3 (by decide) e; omega
        have hp_ne : p ≠ f (par lh) :=
          ne_of_parent_ne rfl b2 dxp db1 dc31 hbp hc3p hfb_ne
        have hq_ne : q ≠ h' :=
          ne_of_parent_ne rfl b3 dxq dxp dph2 hpq hph hp_ne
        have dx0 : G.dist x x = 0 := SimpleGraph.dist_self
        exact H'.no8 (hasCycleOfLength_eight hfb_adj hbp hpq hqk H'.adj.symm hph.symm hc3p.symm
          hxc3.symm (by nodup_by neq_at (G.dist x)))
      have dyh : G.dist y h' = 3 := (ht' y hyh' hyk').resolve_right (hf1 ▸ not_k3 1 (Or.inl rfl))
      have dzh : G.dist z h' = 3 := (ht' z hzh' hzk').resolve_right (hf2 ▸ not_k3 2 (Or.inr rfl))
      obtain ⟨u₁, hu1, hu1', hau1, ha1⟩ :=
        exists_horiz_of_dist_three hc hT h1 h2 (b := 1) (c := lh) (by decide) (by decide) hlh hlh'
          (by rw [hf1, hflh]; exact dyh)
      obtain ⟨u₂, hu2, hu2', hau2, ha2⟩ :=
        exists_horiz_of_dist_three hc hT h1 h2 (b := 2) (c := lh) (by decide) (by decide) hlh hlh'
          (by rw [hf2, hflh]; exact dzh)
      have hu1_lt14 : u₁ < 14 := by unfold anc at hau1; split_ifs at hau1 <;> omega
      have hu2_range : 14 ≤ u₂ ∧ u₂ < 18 := by unfold anc at hau2; split_ifs at hau2 <;> omega
      have h4 := two_mul_le_horiz_of_tree hc hT (es := [(u₁, lh), (u₂, lh)])
        (by simp [show u₁ ≠ u₂ by omega])
        (by
          intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨hu1, by omega, hlh', ha1⟩
          · exact ⟨hu2, by omega, hlh', ha2⟩)
      simp only [List.length_cons, List.length_nil] at h4
      omega
  rcases ht x hxh hxk with dxh | dxk
  · exact solve_from_h h k H hxh hxk hyh hyk hzh hzk dxh
  · exact solve_from_h k h H.symm hxk hxh hyk hyh hzk hzh dxk

end Hyp44

/-- **Order `44` with two adjacent degree-four hubs has a `C₄` or a `C₈`.** -/
theorem false_of_44 {h k : V} (hdiam : DiamLE G 4) (hne : h ≠ k) (dh : G.degree h = 4)
    (dk : G.degree k = 4) (hcubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    (hadj : G.Adj h k) (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8)
    (hcard : Fintype.card V = 44) : False :=
  (Hyp44.mk hdiam hne dh dk hcubic hadj no4 no8 hcard).false_of_44

end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFourAdj
