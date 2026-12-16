import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.Basic
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub41.NormalizeA2

/-!
# Mixed hubs at order 41: Step 3 (`a₂ = 1`)

Assuming `no_t0`, no W-root `x` can have a layer-two horizontal edge (`Hyp.no_a2`):
* At `a₂ = 1`, the deficit identity gives `a₁ = b₂ = b₃ = 0`, `t ∈ {1, 2, 3}`, and `2 a₃ + b₄ = t - 1`.
* `L2Chart.exists_l2tree` builds the layer-2-edge chart `IsL2Tree m G x f₀` (`m = false` for
  sibling edge `(4, 5)`, `m = true` for cross-branch edge `(4, 6)`).
* For `t = 1` (`0h0f`) and `t = 2` (`0h1f`), every branch outside `l2BaseMask m` forces an L3
  neighbour of the rim hub; by `l2_fold_labels` at most one branch can be uncovered, ruling out
  `m = false` analytically and fixing `lh = 10` / `lk = 10` in `m = true` (`ref_a2_t1`,
  `refuted_a2_t2`).
* For `t = 3` (`1h0f` or `0h2f`), `no_t0` forces `l2BranchCov m lh lk hor₀ = 7`, normalizing via
  `NormalizeA2.lookupA2_1h` / `lookupA2_2f` to the `96` orbits of `CertsA2.refuted_a2_t3`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub41

open SimpleGraph Finset L2Chart TreeChart MixedHub43.Defs MixedHub41.Defs CertsA2 NormalizeA2

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem or_mod2_a2 (a b : ℕ) : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := by
  have h0 : ∀ n : ℕ, n % 2 = 1 ↔ n.testBit 0 = true := fun n => by rw [Nat.testBit_zero]; simp
  rw [h0, h0, h0, Nat.testBit_or, Bool.or_eq_true]

private theorem l2BaseMask_two_uncovered (m : Bool) :
    ∀ u ∈ l2parents, (m = false ∨ (u ≠ 10 ∧ u ≠ 13)) →
      ∃ b₁ ∈ [1, 2, 3], ∃ b₂ ∈ [1, 2, 3], b₁ ≠ b₂ ∧
        (l2BaseMask m u >>> (b₁ - 1)) % 2 = 0 ∧ (l2BaseMask m u >>> (b₂ - 1)) % 2 = 0 := by
  cases m <;> decide +kernel

private theorem l2_anc_ne_of_baseMask_zero (m : Bool) :
    ∀ u ∈ l2parents, ∀ b ∈ [1, 2, 3],
      (l2BaseMask m u >>> (b - 1)) % 2 = 0 → l2anc m u ≠ b := by
  cases m <;> decide +kernel

private def normBr3Code (lc : ℕ) : ℕ :=
  match lc with | 16 => 0 | 17 => 16 | 18 => 8 | _ => 40

private theorem normBr3Code_ok : ∀ lc ∈ [16, 17, 18, 19],
    l2Aut true (normBr3Code lc) 10 = 10 ∧ l2Aut true (normBr3Code lc) 16 = lc := by decide +kernel

private theorem l2_t1_children16 : ∀ q ∈ List.range 41, 20 ≤ q →
    (16, q) ∈ L2Chart.E true [(10, 1)] [] [] → q ∈ [33, 34] := by decide +kernel

private theorem orbitsA2T2_spec : ∀ fd ∈ orbitsA2T2,
    10 ≤ fd.1 ∧ fd.1 < fd.2 ∧ fd.2 < 20 ∧ l2anc true fd.1 = l2anc true fd.2 ∧
    20 + 1 + (L2Chart.freshSlots [(10, 2)] [] [fd]).length = 41 := by decide +kernel

private theorem orbitsA2T3_spec : ∀ s ∈ orbitsA2T3,
    10 ≤ s.2.1 ∧ s.2.1 < 20 ∧ 10 ≤ s.2.2.1 ∧ s.2.2.1 < 20 ∧ s.2.1 ≠ s.2.2.1 ∧
    s.2.2.2.1.Nodup ∧ (∀ e ∈ s.2.2.2.1, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20) ∧
    s.2.2.2.2.Nodup ∧ (∀ e ∈ s.2.2.2.2, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 20 ∧ l2anc s.1 e.1 = l2anc s.1 e.2) ∧
    20 + s.2.2.2.2.length + (L2Chart.freshSlots [(s.2.1, 1), (s.2.2.1, 2)] s.2.2.2.1 s.2.2.2.2).length = 41 := by
  decide +kernel

private theorem sublist_idx_lt_a2 {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {a b : α} (hsub : [a, b].Sublist xs) : xs.idxOf a < xs.idxOf b := by
  induction xs with
  | nil => cases hsub
  | cons z zs ih =>
    have ⟨hz, hnd'⟩ := List.nodup_cons.mp hnd
    cases hsub with
    | cons _ h =>
      have ha : a ∈ zs := h.subset (by simp); have hb : b ∈ zs := h.subset (by simp)
      have haz : z ≠ a := fun e => hz (e ▸ ha); have hbz : z ≠ b := fun e => hz (e ▸ hb)
      simp only [List.idxOf_cons_ne _ haz, List.idxOf_cons_ne _ hbz]
      exact Nat.succ_lt_succ (ih hnd' h)
    | cons_cons _ h =>
      have hb : b ∈ zs := h.subset (by simp); have hab : a ≠ b := fun e => hz (e ▸ hb)
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hab]
      exact Nat.zero_lt_succ _

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- **Step 3 (`a₂ = 0`).** Assuming `no_t0`, every W-root `x` has `horiz G x 2 = 0`. -/
theorem no_a2
    (no_t0 : ∀ w : V, H.IsW w → 1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    {x : V} (hx : H.IsW x) : horiz G x 2 = 0 := by
  by_contra hne
  have hc := H.conn
  have hid := H.identity hx.1 hx.2
  have hle := H.excess_le x
  obtain ⟨m2, hm2⟩ := even_horiz (G := G) x 2
  have h2 : horiz G x 2 = 2 := by omega
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have b3 : surplus G x 3 = 0 := by omega
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; have := hx.1; rw [SimpleGraph.dist_comm] at this; omega)
      (fun e => by subst e; have := hx.2; rw [SimpleGraph.dist_comm] at this; omega)
  obtain ⟨m, f₀, hL₀⟩ := exists_l2tree hc cub2 h1 h2 b2 b3
  obtain ⟨hor₀, -, hhor_nd, hhor_len, hhor_v, hhor_all⟩ := horiz_extract_l2tree hc hL₀
  obtain ⟨rlist₀, hr_sub, hr_nd, hr_len, hr_v, hr_all⟩ := fold_extract_l2tree hc hL₀ H.no4 H.no8
  -- Helper: when `horiz₃ = 0` and only one hub `u = f₀ lu` sits at dist `3` while the other hub
  -- `w` sits at dist `4`, every branch uncovered by `l2BaseMask m lu` forces an L3 neighbour of `w`.
  have no_two_uncovered : ∀ (lu : ℕ) (hlu1 : 10 ≤ lu) (hlu2 : lu < 20) (u w : V)
      (huw : (u = h ∧ w = k) ∨ (u = k ∧ w = h)) (hfu : f₀ lu = u) (dw : G.dist x w = 4)
      (h3z : horiz G x 3 = 0),
      m = true ∧ (lu = 10 ∨ lu = 13) := by
    intro lu hlu1 hlu2 u w huw hfu dw h3z
    by_contra hbad
    have hcond : m = false ∨ (lu ≠ 10 ∧ lu ≠ 13) := by cases m <;> simp at hbad ⊢; tauto
    obtain ⟨b₁, hb₁, b₂, hb₂, hbb, hz1, hz2⟩ :=
      l2BaseMask_two_uncovered m lu (mem_l2parents_iff.mpr ⟨hlu1, hlu2⟩) hcond
    have getNbr : ∀ b, b ∈ [1, 2, 3] → (l2BaseMask m lu >>> (b - 1)) % 2 = 0 →
        ∃ l, 10 ≤ l ∧ l < 20 ∧ l2anc m l = b ∧ G.Adj (f₀ l) w := by
      intro b hb hz
      have hb_r : 0 < b ∧ b < 4 := by simp at hb; omega
      have db : G.dist x (f₀ b) = 1 := hL₀.dist_one hb_r.1 hb_r.2
      have hne_anc := l2_anc_ne_of_baseMask_zero m lu (mem_l2parents_iff.mpr ⟨hlu1, hlu2⟩) b hb hz
      have wu : 3 ≤ G.dist u (f₀ b) := hfu ▸ l2_dist_ge_three_of_anc_ne hc hL₀ h1 hb_r.1 hb_r.2 hlu1 hlu2 hne_anc
      have ww : 3 ≤ G.dist w (f₀ b) := by
        have t := dist_le_dist_add hc x (f₀ b) w; rw [db] at t; rw [SimpleGraph.dist_comm (u := w)]; omega
      have hwb : H.IsW (f₀ b) := by rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨wu, ww⟩; exact ⟨ww, wu⟩
      have ht := no_t0 (f₀ b) hwb
      rw [H.excess_eq] at ht
      have hnu3 : G.dist (f₀ b) u ≠ 3 := fun d3 => by
        rcases l2_dist_three_l3 hc hL₀ h1 hb_r.1 hb_r.2 hlu1 hlu2 (hfu.symm ▸ d3) with hm1 | ⟨l, hl1, hl2, _, hadj⟩
        · omega
        · exact not_adj_of_horiz_eq_zero h3z (hL₀.dist_three hl1 hl2) (hL₀.dist_three hlu1 hlu2) hadj
      have hdw3 : G.dist (f₀ b) w = 3 := by
        rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (by_contra hw'; simp [hnu3, hw'] at ht)
      exact l2_dist_three_rim hc hL₀ hb_r.1 hb_r.2 dw hdw3
    obtain ⟨l₁, hl1a, hl1b, ha1, adj1⟩ := getNbr b₁ hb₁ hz1
    obtain ⟨l₂, hl2a, hl2b, ha2, adj2⟩ := getNbr b₂ hb₂ hz2
    have hl12 : l₁ ≠ l₂ := fun e => hbb (ha1.symm.trans (e ▸ ha2))
    have hfl := l2_fold_labels H.no4 H.no8 hL₀ dw hl1a hl1b hl2a hl2b hl12 adj1.symm adj2.symm
    exact hbb (ha1.symm.trans (hfl.1.trans ha2))
  -- Split on `t ∈ {1, 2, 3}` (since `t ≥ 1` by `hid` and `h2 = 2`)!
  set t := ∑ u ∈ layer G x 3, (G.degree u - 3)
  have ht_rng : t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht_rng with ht1 | ht2 | ht3
  · -- ==================== Subcase `t = 1` (`0h0f`, `m = true`, `h = 10`) ====================
    have h3z : horiz G x 3 = 0 := by omega
    have hb4 : surplus G x 4 = 0 := by omega
    have ht1' : (if G.dist x h = 3 then 1 else 0) + (if G.dist x k = 3 then 2 else 0) = 1 := by
      rw [← H.excess_eq x]; exact ht1
    have dxh : G.dist x h = 3 := by by_contra hh; by_cases hk : G.dist x k = 3 <;> simp [hh, hk] at ht1'
    have dxk : G.dist x k = 4 := by
      have le4 := H.diam.2 x k; have ne3 : G.dist x k ≠ 3 := by intro hk; simp [dxh, hk] at ht1'
      have := hx.2; rw [SimpleGraph.dist_comm] at this; omega
    obtain ⟨lh, hlh1, hlh2, hfh⟩ := hL₀.cover₃ hc dxh
    obtain ⟨hm, hlh10⟩ := no_two_uncovered lh hlh1 hlh2 h k (Or.inl ⟨rfl, rfl⟩) hfh dxk h3z
    subst hm
    set c₀ : ℕ := if lh = 10 then 0 else 1
    have hσ₀ := isL2Aut_l2Aut true c₀
    have hL₁ := hL₀.comp hσ₀
    have hfh₁ : (f₀ ∘ l2Aut true c₀) 10 = h := by
      change f₀ (l2Aut true c₀ 10) = h
      rcases hlh10 with rfl | rfl
      · rw [show l2Aut true c₀ 10 = 10 by decide, hfh]
      · rw [show l2Aut true c₀ 10 = 13 by decide, hfh]
    -- Branch `3` is uncovered (`l2BaseMask true 10 = 3`), so `k` has an L3 neighbour `lc ∈ [16..19]`!
    have dk3 : G.dist ((f₀ ∘ l2Aut true c₀) 3) k = 3 := by
      have d3 : G.dist x ((f₀ ∘ l2Aut true c₀) 3) = 1 := hL₁.dist_one (by decide) (by decide)
      have wh : 3 ≤ G.dist h ((f₀ ∘ l2Aut true c₀) 3) :=
        hfh₁ ▸ l2_dist_ge_three_of_anc_ne hc hL₁ h1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have wk : 3 ≤ G.dist k ((f₀ ∘ l2Aut true c₀) 3) := by
        have := dist_le_dist_add hc x ((f₀ ∘ l2Aut true c₀) 3) k; rw [d3] at this; rw [SimpleGraph.dist_comm (u := k)]; omega
      have ht := no_t0 _ ⟨wh, wk⟩; rw [H.excess_eq] at ht
      have hnh3 : G.dist ((f₀ ∘ l2Aut true c₀) 3) h ≠ 3 := fun d3' => by
        rcases l2_dist_three_l3 hc hL₁ h1 (by decide) (by decide) (by decide) (by decide) (hfh₁.symm ▸ d3') with hm1 | ⟨l, hl1, hl2, _, hadj⟩
        · revert hm1; decide
        · exact not_adj_of_horiz_eq_zero h3z (hL₁.dist_three hl1 hl2) (hL₁.dist_three (by decide) (by decide)) hadj
      by_contra hk'; simp only [Function.comp_apply] at hnh3 hk'; simp [hnh3, hk'] at ht
    obtain ⟨lc, hlc1, hlc2, hanc_c, hadj_c⟩ := l2_dist_three_rim hc hL₁ (by decide) (by decide) dxk dk3
    have hlc_mem : lc ∈ [16, 17, 18, 19] := by
      have : ∀ u ∈ l2parents, l2anc true u = 3 → u ∈ [16, 17, 18, 19] := by decide
      exact this lc (mem_l2parents_iff.mpr ⟨hlc1, hlc2⟩) hanc_c
    -- Normalize `lc` to `16` fixing `10`!
    set c₁ := normBr3Code lc
    have hσ₁ := isL2Aut_l2Aut true c₁
    have hL₂ := hL₁.comp hσ₁
    have hok1 := normBr3Code_ok lc hlc_mem
    have hfh₂ : ((f₀ ∘ l2Aut true c₀) ∘ l2Aut true c₁) 10 = h := by
      change (f₀ ∘ l2Aut true c₀) (l2Aut true c₁ 10) = h; rw [hok1.1, hfh₁]
    have ha16k : G.Adj (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true c₁) 16) k := by
      change G.Adj ((f₀ ∘ l2Aut true c₀) (l2Aut true c₁ 16)) k; rw [hok1.2]; exact hadj_c
    have hdeg₂ : ∀ l, 10 ≤ l → l < 20 → G.degree (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true c₁) l) = 3 + excessOf [(10, 1)] l := by
      intro l hl1 hl2
      by_cases e10 : l = 10
      · subst e10; rw [hfh₂, H.dh]; decide
      · have nh : ((f₀ ∘ l2Aut true c₀) ∘ l2Aut true c₁) l ≠ h := fun e => e10 (hL₂.inj l hl2 10 (by decide) (e.trans hfh₂.symm))
        have nk : ((f₀ ∘ l2Aut true c₀) ∘ l2Aut true c₁) l ≠ k := fun e => by have := hL₂.dist_three hl1 hl2; rw [e] at this; omega
        rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e10]
    have hno_hor : ∀ a b, 10 ≤ a → a < b → b < 20 →
        G.Adj (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true c₁) a) (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true c₁) b) →
        (a, b) ∈ ([] : List (ℕ × ℕ)) := fun a b ha hab hb hadj =>
      absurd hadj (not_adj_of_horiz_eq_zero h3z (hL₂.dist_three ha (by omega)) (hL₂.dist_three (by omega) hb))
    have hno_fold : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ (([] : List (V × ℕ × ℕ)).map Prod.fst) := by
      intro r dr h2'
      have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr; omega
    obtain ⟨g, hgt, hEr, hE, hCl, hfar, _, hfresh⟩ := L2Chart.exists_labels hc hL₂
      (n := 41) (near := [(10, 1)]) (hor := []) (rlist := [])
      hdeg₂ List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm) hno_hor
      List.nodup_nil (fun _ hm => by cases hm) (fun r' dr' => nbrAt_le_two_of_l2tree hc hL₂ H.no4 H.no8 dr')
      hno_fold (by simp; decide)
    obtain ⟨qk, hqk1, hqk2, hgqk, hqk_e⟩ := hfresh k dxk 16 (by decide) (by decide) ha16k rfl
    have hqk_mem : qk ∈ [33, 34] := l2_t1_children16 qk (List.mem_range.mpr hqk2) hqk1 hqk_e
    exact H.false_of_chart_labels_init0 g hEr hE hCl hfar (by decide) hqk2
      ((hgt 10 (by decide)).trans hfh₂) hgqk (ref_a2_t1 qk hqk_mem)
  · -- ==================== Subcase `t = 2` (`0h1f`, `m = true`, `k = 10`) ====================
    have h3z : horiz G x 3 = 0 := by omega
    have hb4 : surplus G x 4 = 1 := by omega
    have ht2' : (if G.dist x h = 3 then 1 else 0) + (if G.dist x k = 3 then 2 else 0) = 2 := by
      rw [← H.excess_eq x]; exact ht2
    have dxk : G.dist x k = 3 := by by_contra hk; by_cases hh : G.dist x h = 3 <;> simp [hh, hk] at ht2'
    have dxh : G.dist x h = 4 := by
      have le4 := H.diam.2 x h; have ne3 : G.dist x h ≠ 3 := by intro hh; simp [hh, dxk] at ht2'
      have := hx.1; rw [SimpleGraph.dist_comm] at this; omega
    obtain ⟨lk, hlk1, hlk2, hfk⟩ := hL₀.cover₃ hc dxk
    obtain ⟨hm, hlk10⟩ := no_two_uncovered lk hlk1 hlk2 k h (Or.inr ⟨rfl, rfl⟩) hfk dxh h3z
    subst hm
    set c₀ : ℕ := if lk = 10 then 0 else 1
    have hσ₀ := isL2Aut_l2Aut true c₀
    have hL₁ := hL₀.comp hσ₀
    have hfk₁ : (f₀ ∘ l2Aut true c₀) 10 = k := by
      change f₀ (l2Aut true c₀ 10) = k
      rcases hlk10 with rfl | rfl
      · rw [show l2Aut true c₀ 10 = 10 by decide, hfk]
      · rw [show l2Aut true c₀ 10 = 13 by decide, hfk]
    obtain ⟨rlist₁, hr1_sub, hr1_nd, hr1_len, hr1_v, hr1_all⟩ := fold_extract_l2tree hc hL₁ H.no4 H.no8
    have hr1 : rlist₁.length = 1 := by omega
    match hrl1 : rlist₁, hr1 with
    | [t₁], _ =>
      have hv1 := hr1_v t₁ (by simp)
      have hok := lookupA2_t2_ok t₁.2 hv1.2.1
      set r := lookupA2_t2 t₁.2.1 t₁.2.2
      obtain ⟨hfix10, hfd_mem, hmap_fd⟩ := hok
      obtain ⟨hfd1, hfd2, hfd3, hfd_anc, hfd_n⟩ := orbitsA2T2_spec r.2 hfd_mem
      have hσ₁ := isL2Aut_l2Aut true r.1
      have hL₂ := hL₁.comp hσ₁
      have hfk₂ : ((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) 10 = k := by
        change (f₀ ∘ l2Aut true c₀) (l2Aut true r.1 10) = k; rw [hfix10, hfk₁]
      obtain ⟨rlist₂, hsnd₂, hnd₂, hv₂, hall₂⟩ := l2fold_transfer hL₁ hσ₁
        (fun e he => by simp at he; subst he; exact ⟨hfd1, hfd2, hfd3, hfd_anc⟩)
        hr1_nd (fun t ht => let hv := hr1_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩)
        hr1_all (by simp [mapsEdgeSet, hmap_fd]) (List.nodup_singleton _) H.no4
      have hdeg₂ : ∀ l, 10 ≤ l → l < 20 → G.degree (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) l) = 3 + excessOf [(10, 2)] l := by
        intro l hl1 hl2
        by_cases e10 : l = 10
        · subst e10; rw [hfk₂, H.dk]; decide
        · have nk : ((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) l ≠ k := fun e => e10 (hL₂.inj l hl2 10 (by decide) (e.trans hfk₂.symm))
          have nh : ((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) l ≠ h := fun e => by have := hL₂.dist_three hl1 hl2; rw [e] at this; omega
          rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e10]
      have hno_hor : ∀ a b, 10 ≤ a → a < b → b < 20 →
          G.Adj (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) a) (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) b) →
          (a, b) ∈ ([] : List (ℕ × ℕ)) := fun a b ha hab hb hadj =>
        absurd hadj (not_adj_of_horiz_eq_zero h3z (hL₂.dist_three ha (by omega)) (hL₂.dist_three (by omega) hb))
      obtain ⟨g, hgt, hEr, hE, hCl, hfar, hsurj, _⟩ := L2Chart.exists_labels hc hL₂
        (n := 41) (near := [(10, 2)]) (hor := []) (rlist := rlist₂)
        hdeg₂ List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm) hno_hor
        hnd₂ hv₂ (fun r' dr' => nbrAt_le_two_of_l2tree hc hL₂ H.no4 H.no8 dr') hall₂
        (by rw [show rlist₂.length = 1 by rw [← List.length_map Prod.snd, hsnd₂]; rfl, hsnd₂]; exact hfd_n)
      rw [hsnd₂] at hEr hE hCl hsurj
      -- Branch `3` forces `h` into `L2Chart.branchRim true 41 [(10, 2)] [] [r.2] 3`!
      have dh3 : G.dist (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) 3) h = 3 := by
        have d3 : G.dist x (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) 3) = 1 := hL₂.dist_one (by decide) (by decide)
        have wk : 3 ≤ G.dist k (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) 3) :=
          hfk₂ ▸ l2_dist_ge_three_of_anc_ne hc hL₂ h1 (by decide) (by decide) (by decide) (by decide) (by decide)
        have wh : 3 ≤ G.dist h (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) 3) := by
          have := dist_le_dist_add hc x (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) 3) h
          rw [d3] at this; rw [SimpleGraph.dist_comm (u := h)]; omega
        have ht := no_t0 _ ⟨wh, wk⟩; rw [H.excess_eq] at ht
        have hnk3 : G.dist (((f₀ ∘ l2Aut true c₀) ∘ l2Aut true r.1) 3) k ≠ 3 := fun d3' => by
          rcases l2_dist_three_l3 hc hL₂ h1 (by decide) (by decide) (by decide) (by decide) (hfk₂.symm ▸ d3') with hm1 | ⟨l, hl1, hl2, _, hadj⟩
          · revert hm1; decide
          · exact not_adj_of_horiz_eq_zero h3z (hL₂.dist_three hl1 hl2) (hL₂.dist_three (by decide) (by decide)) hadj
        by_contra hh'; simp only [Function.comp_apply] at hh' hnk3; simp [hh', hnk3] at ht
      obtain ⟨lc, hlc1, hlc2, hanc_c, hadj_c⟩ := l2_dist_three_rim hc hL₂ (by decide) (by decide) dxh dh3
      obtain ⟨ph, hph1, hph2, hgph, hbr⟩ := hsurj h dxh
      have hph_br : L2Chart.rimBranch true [(10, 2)] [] [r.2] ph = 3 := (hbr lc hlc1 hlc2 hadj_c).trans hanc_c
      have hph_mem : ph ∈ L2Chart.branchRim true 41 [(10, 2)] [] [r.2] 3 :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ph - 20, List.mem_range.mpr (by omega), by omega⟩, decide_eq_true hph_br⟩
      exact H.false_of_chart_labels_init0_swap g hEr hE hCl hfar hph2 (by decide) hgph
        ((hgt 10 (by decide)).trans hfk₂) (refuted_a2_t2 r.2 hfd_mem ph hph_mem)
  · -- ==================== Subcase `t = 3` (`1h0f` or `0h2f`) ====================
    have ht3' : (if G.dist x h = 3 then 1 else 0) + (if G.dist x k = 3 then 2 else 0) = 3 := by
      rw [← H.excess_eq x]; exact ht3
    have dxh : G.dist x h = 3 := by by_contra hh; by_cases hk : G.dist x k = 3 <;> simp [hh, hk] at ht3'
    have dxk : G.dist x k = 3 := by by_contra hk; by_cases hh : G.dist x h = 3 <;> simp [hh, hk] at ht3'
    obtain ⟨lh, hlh1, hlh2, hfh⟩ := hL₀.cover₃ hc dxh
    obtain ⟨lk, hlk1, hlk2, hfk⟩ := hL₀.cover₃ hc dxk
    have hlhk : lh ≠ lk := fun e => H.ne (by rw [← hfh, ← hfk, e])
    -- Prove `l2BranchCov m lh lk hor₀ = 7` from `no_t0`!
    have hcov7 : l2BranchCov m lh lk hor₀ = 7 := by
      have hbit_cov : ∀ b, 0 < b → b < 4 → (l2BranchCov m lh lk hor₀ >>> (b - 1)) % 2 = 1 := by
        intro b hb hb'
        have hbit_or : ∀ a c : ℕ, (a >>> (b - 1)) % 2 = 1 → ((a ||| c) >>> (b - 1)) % 2 = 1 := fun a c ha => by
          rw [Nat.shiftRight_or_distrib, or_mod2_a2]; exact Or.inl ha
        have hfold_mono : ∀ (es : List (ℕ × ℕ)) (acc : ℕ), (acc >>> (b - 1)) % 2 = 1 →
            ((es.foldl (fun acc e =>
              let a1 := if e.1 = lh || e.1 = lk then acc ||| (1 <<< (l2anc m e.2 - 1)) else acc
              if e.2 = lh || e.2 = lk then a1 ||| (1 <<< (l2anc m e.1 - 1)) else a1) acc) >>> (b - 1)) % 2 = 1 := by
          intro es; induction es with
          | nil => intro acc hacc; exact hacc
          | cons e rest ih =>
            intro acc hacc; apply ih; dsimp only; split_ifs
            · exact hbit_or _ _ (hbit_or _ _ hacc)
            · exact hbit_or _ _ hacc
            · exact hbit_or _ _ hacc
            · exact hacc
        have hfold_hit : ∀ (es : List (ℕ × ℕ)) (acc : ℕ) (e : ℕ × ℕ), e ∈ es →
            ((e.1 = lh ∨ e.1 = lk) ∧ l2anc m e.2 = b ∨ (e.2 = lh ∨ e.2 = lk) ∧ l2anc m e.1 = b) →
            ((es.foldl (fun acc e =>
              let a1 := if e.1 = lh || e.1 = lk then acc ||| (1 <<< (l2anc m e.2 - 1)) else acc
              if e.2 = lh || e.2 = lk then a1 ||| (1 <<< (l2anc m e.1 - 1)) else a1) acc) >>> (b - 1)) % 2 = 1 := by
          intro es; induction es with
          | nil => intro _ _ hm; cases hm
          | cons hd tl ih =>
            intro acc e hm hcond
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hm with rfl | htl
            · apply hfold_mono
              have hself : ((1 <<< (b - 1)) >>> (b - 1)) % 2 = 1 := by interval_cases b <;> decide
              rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hc1 : (e.1 = lh || e.1 = lk) = true := by simp [h1]
                simp only [hc1, ↓reduceIte]
                have hbit1 : ((acc ||| (1 <<< (l2anc m e.2 - 1))) >>> (b - 1)) % 2 = 1 := by
                  rw [h2, Nat.shiftRight_or_distrib, or_mod2_a2]; exact Or.inr hself
                split_ifs; exact hbit_or _ _ hbit1; exact hbit1
              · have hc2 : (e.2 = lh || e.2 = lk) = true := by simp [h1]
                simp only [hc2, ↓reduceIte]
                rw [h2, Nat.shiftRight_or_distrib, or_mod2_a2]; exact Or.inr hself
            · exact ih _ e htl hcond
        by_cases hbase : ((l2BaseMask m lh ||| l2BaseMask m lk) >>> (b - 1)) % 2 = 1
        · exact hfold_mono hor₀ _ hbase
        · have hz_h : (l2BaseMask m lh >>> (b - 1)) % 2 = 0 := by
            rw [Nat.shiftRight_or_distrib, or_mod2_a2] at hbase; omega
          have hz_k : (l2BaseMask m lk >>> (b - 1)) % 2 = 0 := by
            rw [Nat.shiftRight_or_distrib, or_mod2_a2] at hbase; omega
          have hne_h := l2_anc_ne_of_baseMask_zero m lh (mem_l2parents_iff.mpr ⟨hlh1, hlh2⟩) b (by simp; omega) hz_h
          have hne_k := l2_anc_ne_of_baseMask_zero m lk (mem_l2parents_iff.mpr ⟨hlk1, hlk2⟩) b (by simp; omega) hz_k
          have wh : 3 ≤ G.dist h (f₀ b) := hfh ▸ l2_dist_ge_three_of_anc_ne hc hL₀ h1 hb hb' hlh1 hlh2 hne_h
          have wk : 3 ≤ G.dist k (f₀ b) := hfk ▸ l2_dist_ge_three_of_anc_ne hc hL₀ h1 hb hb' hlk1 hlk2 hne_k
          have ht := no_t0 (f₀ b) ⟨wh, wk⟩; rw [H.excess_eq] at ht
          have hex_adj : ∃ w, 10 ≤ w ∧ w < 20 ∧ l2anc m w = b ∧ (G.Adj (f₀ w) (f₀ lh) ∨ G.Adj (f₀ w) (f₀ lk)) := by
            by_cases d3h : G.dist (f₀ b) h = 3
            · rcases l2_dist_three_l3 hc hL₀ h1 hb hb' hlh1 hlh2 (hfh.symm ▸ d3h) with h1' | ⟨w, hw1, hw2, haw, hadj⟩
              · omega
              · exact ⟨w, hw1, hw2, haw, Or.inl hadj⟩
            · have d3k : G.dist (f₀ b) k = 3 := by by_contra hk'; simp [d3h, hk'] at ht
              rcases l2_dist_three_l3 hc hL₀ h1 hb hb' hlk1 hlk2 (hfk.symm ▸ d3k) with h1' | ⟨w, hw1, hw2, haw, hadj⟩
              · omega
              · exact ⟨w, hw1, hw2, haw, Or.inr hadj⟩
          obtain ⟨w, hw1, hw2, haw, hadj⟩ := hex_adj
          rcases hadj with ha | ha
          · have hne_wl : w ≠ lh := fun e => G.irrefl (e ▸ ha)
            rcases lt_or_gt_of_ne hne_wl with hlt | hgt
            · exact hfold_hit hor₀ _ (w, lh) (hhor_all w lh hw1 hlt hlh2 ha) (Or.inr ⟨Or.inl rfl, haw⟩)
            · exact hfold_hit hor₀ _ (lh, w) (hhor_all lh w hlh1 hgt hw2 ha.symm) (Or.inl ⟨Or.inl rfl, haw⟩)
          · have hne_wl : w ≠ lk := fun e => G.irrefl (e ▸ ha)
            rcases lt_or_gt_of_ne hne_wl with hlt | hgt
            · exact hfold_hit hor₀ _ (w, lk) (hhor_all w lk hw1 hlt hlk2 ha) (Or.inr ⟨Or.inr rfl, haw⟩)
            · exact hfold_hit hor₀ _ (lk, w) (hhor_all lk w hlk1 hgt hw2 ha.symm) (Or.inl ⟨Or.inr rfl, haw⟩)
      have hlt8 : l2BranchCov m lh lk hor₀ < 8 := by
        have hor_lt : ∀ a c, a < 8 → c < 8 → (a ||| c) < 8 := fun a c ha hc' => by
          have : ∀ x ∈ List.range 8, ∀ y ∈ List.range 8, (x ||| y) < 8 := by decide
          exact this a (List.mem_range.mpr ha) c (List.mem_range.mpr hc')
        have hbase_lt : (l2BaseMask m lh ||| l2BaseMask m lk) < 8 := by
          have : ∀ u ∈ l2parents, l2BaseMask m u < 8 := by cases m <;> decide
          exact hor_lt _ _ (this lh (mem_l2parents_iff.mpr ⟨hlh1, hlh2⟩)) (this lk (mem_l2parents_iff.mpr ⟨hlk1, hlk2⟩))
        have hstep_lt : ∀ u, 10 ≤ u → u < 20 → (1 <<< (l2anc m u - 1)) < 8 := fun u hu1 hu2 => by
          have : ∀ v ∈ l2parents, (1 <<< (l2anc m v - 1)) < 8 := by cases m <;> decide
          exact this u (mem_l2parents_iff.mpr ⟨hu1, hu2⟩)
        have hfold_lt : ∀ (es : List (ℕ × ℕ)) (acc : ℕ), acc < 8 →
            (∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < 20 ∧ 10 ≤ e.2 ∧ e.2 < 20) →
            es.foldl (fun acc e =>
              let a1 := if e.1 = lh || e.1 = lk then acc ||| (1 <<< (l2anc m e.2 - 1)) else acc
              if e.2 = lh || e.2 = lk then a1 ||| (1 <<< (l2anc m e.1 - 1)) else a1) acc < 8 := by
          intro es; induction es with
          | nil => intro acc h _; exact h
          | cons e rest ih =>
            intro acc hacc hve
            have he := hve e List.mem_cons_self
            apply ih _ _ (fun e' he' => hve e' (List.mem_cons_of_mem e he'))
            have s1 := hstep_lt e.2 he.2.2.1 he.2.2.2; have s2 := hstep_lt e.1 he.1 he.2.1
            dsimp only; split_ifs
            · exact hor_lt _ _ (hor_lt _ _ hacc s1) s2
            · exact hor_lt _ _ hacc s2
            · exact hor_lt _ _ hacc s1
            · exact hacc
        exact hfold_lt hor₀ _ hbase_lt fun e he => let v := hhor_v e he; ⟨v.1, by omega, by omega, v.2.2.1⟩
      have b0 := hbit_cov 1 (by decide) (by decide)
      have b1 := hbit_cov 2 (by decide) (by decide)
      have b2' := hbit_cov 3 (by decide) (by decide)
      have h7 : ∀ n < 8, n % 2 = 1 → (n >>> 1) % 2 = 1 → (n >>> 2) % 2 = 1 → n = 7 := by decide
      exact h7 _ hlt8 b0 b1 b2'
    have hdeg₀ : ∀ l, 10 ≤ l → l < 20 → G.degree (f₀ l) = 3 + excessOf [(lh, 1), (lk, 2)] l := by
      intro l hl1 hl2
      by_cases e1 : l = lh
      · subst e1; rw [hfh, H.dh]; simp [excessOf, Ne.symm hlhk]
      · by_cases e2 : l = lk
        · subst e2; rw [hfk, H.dk]; simp [excessOf, hlhk]
        · have nh : f₀ l ≠ h := fun e => e1 (hL₀.inj l hl2 lh hlh2 (e.trans hfh.symm))
          have nk : f₀ l ≠ k := fun e => e2 (hL₀.inj l hl2 lk hlk2 (e.trans hfk.symm))
          rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e1, Ne.symm e2]
    have hfeas₀ : l2IsFeas [(lh, 1), (lk, 2)] hor₀ (rlist₀.map Prod.snd) = true :=
      l2IsFeas_of_l2tree hL₀ hdeg₀ hhor_nd hhor_v hr_nd
        (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩)
    -- Shared dispatcher once `(code, s ∈ orbitsA2T3)` is obtained!
    have dispatch : ∀ (code : ℕ) (s : A2Spec),
        s.1 = m → s ∈ orbitsA2T3 →
        l2Aut m code s.2.1 = lh → l2Aut m code s.2.2.1 = lk →
        mapsEdgeSet (l2Aut m code) s.2.2.2.1 hor₀ = true →
        mapsEdgeSet (l2Aut m code) s.2.2.2.2 (rlist₀.map Prod.snd) = true → False := by
      intro code s hsm hs_mem hm_h hm_k hs_hm hs_fm
      obtain ⟨h1a, h1b, h2a, h2b, hne12, hsh_nd, hsh_v, hsf_nd, hsf_v, hsn⟩ := orbitsA2T3_spec s hs_mem
      rw [hsm] at hsf_v
      have hσ := isL2Aut_l2Aut m code
      have hL₁ := hL₀.comp hσ
      have hfh₁ : (f₀ ∘ l2Aut m code) s.2.1 = h := by change f₀ (l2Aut m code s.2.1) = h; rw [hm_h, hfh]
      have hfk₁ : (f₀ ∘ l2Aut m code) s.2.2.1 = k := by change f₀ (l2Aut m code s.2.2.1) = k; rw [hm_k, hfk]
      obtain ⟨hhor1_adj, hhor1_all⟩ := l2horiz_transfer hL₀ hσ hs_hm hsh_v
        (fun d hd => (hhor_v d hd).2.2.2) hhor_all
      obtain ⟨rlist₁, hsnd₁, hnd₁, hv₁, hall₁⟩ := l2fold_transfer hL₀ hσ hsf_v hr_nd
        (fun t ht => let hv := hr_v t ht; ⟨hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2⟩)
        hr_all hs_fm hsf_nd H.no4
      have hdeg₁ : ∀ l, 10 ≤ l → l < 20 → G.degree ((f₀ ∘ l2Aut m code) l) = 3 + excessOf [(s.2.1, 1), (s.2.2.1, 2)] l := by
        intro l hl1 hl2
        by_cases e1 : l = s.2.1
        · subst e1; rw [hfh₁, H.dh]; simp [excessOf, Ne.symm hne12]
        · by_cases e2 : l = s.2.2.1
          · subst e2; rw [hfk₁, H.dk]; simp [excessOf, hne12]
          · have nh : (f₀ ∘ l2Aut m code) l ≠ h := fun e => e1 (hL₁.inj l hl2 s.2.1 h1b (e.trans hfh₁.symm))
            have nk : (f₀ ∘ l2Aut m code) l ≠ k := fun e => e2 (hL₁.inj l hl2 s.2.2.1 h2b (e.trans hfk₁.symm))
            rw [H.cubic _ nh nk]; simp [excessOf, Ne.symm e1, Ne.symm e2]
      obtain ⟨g, hgt, hEr, hE, hCl, hfar, _, _⟩ := L2Chart.exists_labels hc hL₁
        (n := 41) (near := [(s.2.1, 1), (s.2.2.1, 2)]) (hor := s.2.2.2.1) (rlist := rlist₁)
        hdeg₁ hsh_nd hsh_v hhor1_adj hhor1_all hnd₁ hv₁
        (fun r' dr' => nbrAt_le_two_of_l2tree hc hL₁ H.no4 H.no8 dr') hall₁
        (by rw [show rlist₁.length = s.2.2.2.2.length by rw [← List.length_map Prod.snd, hsnd₁], hsnd₁]; exact hsn)
      rw [hsnd₁] at hEr hE hCl
      have href := refuted_a2_t3 s hs_mem
      rw [hsm] at href
      exact H.false_of_chart_labels_init0 g hEr hE hCl hfar (by omega) (by omega)
        ((hgt s.2.1 h1b).trans hfh₁) ((hgt s.2.2.1 h2b).trans hfk₁) href
    have hsum2 : 2 * hor₀.length + rlist₀.length = 2 := by omega
    by_cases h1h : hor₀.length = 1
    · -- `1h0f`
      have hr0 : rlist₀.length = 0 := by omega
      have hr_nil : rlist₀ = [] := List.eq_nil_of_length_eq_zero hr0
      match hhl : hor₀, h1h with
      | [e], _ =>
        have he := hhor_v e (by simp)
        have he_mem : e ∈ l2AllHor := mem_l2AllHor_iff.mpr ⟨he.1, he.2.1, he.2.2.1⟩
        rw [hr_nil] at hfeas₀
        cases m
        · have hok := lookupA2_1h_ok_false lh (mem_l2parents_iff.mpr ⟨hlh1, hlh2⟩)
            lk (mem_l2parents_iff.mpr ⟨hlk1, hlk2⟩) hlhk e he_mem hcov7 (by simpa using hfeas₀)
          set r := lookupA2_1h false lh lk e.1 e.2
          exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1 (by simp [hr_nil, hok.2.2.2.2.2, mapsEdgeSet])
        · have hok := lookupA2_1h_ok_true lh (mem_l2parents_iff.mpr ⟨hlh1, hlh2⟩)
            lk (mem_l2parents_iff.mpr ⟨hlk1, hlk2⟩) hlhk e he_mem hcov7 (by simpa using hfeas₀)
          set r := lookupA2_1h true lh lk e.1 e.2
          exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1 (by simp [hr_nil, hok.2.2.2.2.2, mapsEdgeSet])
    · -- `0h2f`
      have h0h : hor₀.length = 0 := by omega
      have hh_nil : hor₀ = [] := List.eq_nil_of_length_eq_zero h0h
      have hr2 : rlist₀.length = 2 := by omega
      match hrl : rlist₀, hr2 with
      | [t₁, t₂], _ =>
        rw [hh_nil] at hcov7 hfeas₀
        have hsub2 : [t₁.2, t₂.2].Sublist (l2ValidFolds m) := by simpa using hr_sub
        have m1 : t₁.2 ∈ l2ValidFolds m := hsub2.subset (by simp)
        have m2 : t₂.2 ∈ l2ValidFolds m := hsub2.subset (by simp)
        have hij := sublist_idx_lt_a2 (l2ValidFolds_nodup m) hsub2
        have hj_lt : (l2ValidFolds m).idxOf t₂.2 < (l2ValidFolds m).length := List.idxOf_lt_length_of_mem m2
        set i := (l2ValidFolds m).idxOf t₁.2; set j := (l2ValidFolds m).idxOf t₂.2
        have hget : ∀ e ∈ l2ValidFolds m, (l2ValidFolds m).getD ((l2ValidFolds m).idxOf e) (10, 11) = e := fun e he => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf he]; rfl
        have hgi := hget t₁.2 m1; have hgj := hget t₂.2 m2
        cases m
        · have hlen_f : (l2ValidFolds false).length = 9 := by decide
          rw [hlen_f] at hj_lt
          have hok := lookupA2_2f_ok_false lh (mem_l2parents_iff.mpr ⟨hlh1, hlh2⟩)
            lk (mem_l2parents_iff.mpr ⟨hlk1, hlk2⟩) hlhk hcov7 i (List.mem_range.mpr (by omega))
            j (List.mem_range.mpr hj_lt) hij (by rw [hgi, hgj]; simpa using hfeas₀)
          rw [hgi, hgj] at hok
          set r := lookupA2_2f false lh lk i j
          exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 (by simp [hh_nil, hok.2.2.2.2.1, mapsEdgeSet]) (by simpa using hok.2.2.2.2.2)
        · have hlen_t : (l2ValidFolds true).length = 8 := by decide
          rw [hlen_t] at hj_lt
          have hok := lookupA2_2f_ok_true lh (mem_l2parents_iff.mpr ⟨hlh1, hlh2⟩)
            lk (mem_l2parents_iff.mpr ⟨hlk1, hlk2⟩) hlhk hcov7 i (List.mem_range.mpr (by omega))
            j (List.mem_range.mpr hj_lt) hij (by rw [hgi, hgj]; simpa using hfeas₀)
          rw [hgi, hgj] at hok
          set r := lookupA2_2f true lh lk i j
          exact dispatch r.1 r.2 hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 (by simp [hh_nil, hok.2.2.2.2.1, mapsEdgeSet]) (by simpa using hok.2.2.2.2.2)

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub41
