import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.Basic
import MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42.CertsMixed
import MathProofs.ErdosGyarfas.DiameterFour.MergedChart
import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Labelling

/-!
# Two degree-four hubs at order 42: `t > 0`, ruling out `a₂ = 1` and `b₃ = 1`

When every W-root sees at least one hub at distance three (`ht`), at a W-root `x` with two
W-neighbours `y ≠ z`:

* `Hyp.horiz_two_eq_zero`: `horiz G x 2 = 0` (otherwise `t(x) = 2`, `horiz₃ = 0`, and `y, z`
  require two distinct layer-two horizontal edges, contradicting `horiz₂ = 2`).
* `Hyp.surplus_three_eq_zero`: `surplus G x 3 = 0`:
  * if `t(x) = 1`, `h₃ = 0, b₄ = 1`; both `y` and `z` must see the rim hub `k` through the unique
    double-parent vertex `D₀ = 10` (else `C₈`), placing `h` in branch `C` (`17`), `k` at `22`,
    and the fold in `{(11, 12), (17, 19), (18, 19)}` (`CertsMixed.refuted_m1_*`);
  * if `t(x) = 2`, `h₃ = 2, b₄ = 0`; both `y` and `z` must use the unique layer-three horizontal
    edge `(10, 17)` to a C-hub, with the other C-hub at `18` or `19` (`CertsMixed.refuted_m2_*`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42

open SimpleGraph Finset TreeChart CertsMixed

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `6`-bit merged-tree automorphism group fixing `0`, `10`, branch `3`, and preserving `{1, 2}`
as a set. -/
private def mSwap7 (i : ℕ) : ℕ := if i = 15 then 16 else if i = 16 then 15 else i
private def mSwapC (i : ℕ) : ℕ :=
  match i with
  | 8 => 9 | 9 => 8 | 17 => 19 | 19 => 17 | 18 => 20 | 20 => 18 | _ => i

private theorem isMAut_mSwap7 : SingleHubHex41.IsMAut mSwap7 := by decide +kernel
private theorem isMAut_mSwapC : SingleHubHex41.IsMAut mSwapC := by decide +kernel

private theorem isMAut_opt {code k : ℕ} {f : ℕ → ℕ} (hf : SingleHubHex41.IsMAut f) :
    SingleHubHex41.IsMAut (optAut code k f) := by
  unfold optAut; split_ifs; exact hf; exact SingleHubHex41.isMAut_id

private def mAut (code : ℕ) : ℕ → ℕ :=
  optAut code 5 SingleHubHex41.mswap9 ∘
  optAut code 4 SingleHubHex41.mswap8 ∘
  optAut code 3 mSwapC ∘
  optAut code 2 mSwap7 ∘
  optAut code 1 SingleHubHex41.mswap5 ∘
  optAut code 0 SingleHubHex41.mswap12

private theorem isMAut_mAut (code : ℕ) : SingleHubHex41.IsMAut (mAut code) :=
  SingleHubHex41.isMAut_comp (isMAut_opt SingleHubHex41.isMAut_mswap9) <|
  SingleHubHex41.isMAut_comp (isMAut_opt SingleHubHex41.isMAut_mswap8) <|
  SingleHubHex41.isMAut_comp (isMAut_opt isMAut_mSwapC) <|
  SingleHubHex41.isMAut_comp (isMAut_opt isMAut_mSwap7) <|
  SingleHubHex41.isMAut_comp (isMAut_opt SingleHubHex41.isMAut_mswap5) <|
  isMAut_opt SingleHubHex41.isMAut_mswap12

private theorem mAut_fix10 (code : ℕ) : mAut code 10 = 10 := (isMAut_mAut code).2.1

private def validMFolds : List (ℕ × ℕ) :=
  [(11, 12), (11, 13), (14, 15), (14, 16), (17, 19), (17, 20), (18, 19), (18, 20)]

private theorem mem_validMFolds : ∀ u ∈ List.range 21, ∀ v ∈ List.range 21,
    11 ≤ u → u < v → MergedTree.manc u = MergedTree.manc v →
    MergedTree.mpar u ≠ MergedTree.mpar v → (u, v) ∈ validMFolds := by decide

private def mCBase (lh : ℕ) : ℕ :=
  match lh with | 17 => 0 | 18 => 16 | 19 => 8 | _ => 40

private def m1Norm (lh : ℕ) (fp : ℕ × ℕ) : ℕ × (ℕ × ℕ) :=
  let c0 := mCBase lh
  if fp.1 = 11 then (c0 ||| (if fp.2 = 13 then 2 else 0), (11, 12))
  else if fp.1 = 14 then (c0 ||| 1 ||| (if fp.2 = 16 then 4 else 0), (11, 12))
  else
    let c1 := if lh < 19 then c0 ||| 32 else c0 ||| 16
    let hits := fun c r => (mAut c r.1 == fp.1 && mAut c r.2 == fp.2) ||
      (mAut c r.1 == fp.2 && mAut c r.2 == fp.1)
    if hits c0 (17, 19) then (c0, (17, 19))
    else if hits c1 (17, 19) then (c1, (17, 19))
    else if hits c0 (18, 19) then (c0, (18, 19))
    else (c1, (18, 19))

private theorem norm_m1_ok : ∀ lh ∈ [17, 18, 19, 20], ∀ fp ∈ validMFolds,
    let r := m1Norm lh fp
    mAut r.1 17 = lh ∧ r.2 ∈ [(11, 12), (17, 19), (18, 19)] ∧
      ((mAut r.1 r.2.1 = fp.1 ∧ mAut r.1 r.2.2 = fp.2) ∨
       (mAut r.1 r.2.1 = fp.2 ∧ mAut r.1 r.2.2 = fp.1)) := by decide +kernel

private def m2Norm (lh lk : ℕ) : ℕ :=
  let c0 := mCBase lh
  if mAut c0 18 == lk || mAut c0 19 == lk then c0
  else if lh < 19 then c0 ||| 32 else c0 ||| 16

private theorem norm_m2_ok : ∀ lh ∈ [17, 18, 19, 20], ∀ lk ∈ [17, 18, 19, 20], lh ≠ lk →
    mAut (m2Norm lh lk) 17 = lh ∧
      (mAut (m2Norm lh lk) 18 = lk ∨ mAut (m2Norm lh lk) 19 = lk) := by decide +kernel

omit [Fintype V] [DecidableRel G.Adj] in
/-- Merged-tree version of `fold_ne_ten`: no rim fold can use `10` as a parent (`C₈`). -/
private theorem mfold_ne_ten {x : V} {f : ℕ → V} (no8 : ¬HasCycleOfLength G 8)
    (hM : MergedTree.IsMTree G x f) {r : V} (dr : G.dist x r = 4) {j : ℕ}
    (hj : 11 ≤ j) (hj' : j < 21) (a10 : G.Adj r (f 10)) (aj : G.Adj r (f j)) : False := by
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have d1 : G.dist x (f 1) = 1 := hM.dist 1 (by decide)
  have d2 : G.dist x (f 2) = 1 := hM.dist 2 (by decide)
  have d4 : G.dist x (f 4) = 2 := hM.dist 4 (by decide)
  have d6 : G.dist x (f 6) = 2 := hM.dist 6 (by decide)
  have d10 : G.dist x (f 10) = 3 := hM.dist 10 (by decide)
  have dj : G.dist x (f j) = 3 := hM.dist_three (by omega) hj'
  have mprop : ∀ k < 21, 11 ≤ k → 0 < MergedTree.manc k ∧ MergedTree.manc k < 4 ∧
      MergedTree.mpar (MergedTree.manc k) = 0 ∧ 4 ≤ MergedTree.mpar k ∧
      MergedTree.mpar k < 10 ∧ MergedTree.mpar (MergedTree.mpar k) = MergedTree.manc k := by
    decide
  obtain ⟨ha0, ha4, hpa, hp4, hp10, hpp⟩ := mprop j hj' hj
  have daj : G.dist x (f (MergedTree.manc j)) = 1 := by
    rw [hM.dist _ (by omega)]; have : ∀ k < 4, 0 < k → MergedTree.mlayer k = 1 := by decide
    exact this _ ha4 ha0
  have dpj : G.dist x (f (MergedTree.mpar j)) = 2 := by
    rw [hM.dist _ (by omega)]; have : ∀ k < 10, 4 ≤ k → MergedTree.mlayer k = 2 := by decide
    exact this _ hp10 hp4
  have ax1 : G.Adj x (f 1) := by
    have h1 := hM.adj 1 (by decide) (by decide); change G.Adj (f 0) (f 1) at h1; rwa [hM.root] at h1
  have ax2 : G.Adj x (f 2) := by
    have h2 := hM.adj 2 (by decide) (by decide); change G.Adj (f 0) (f 2) at h2; rwa [hM.root] at h2
  have a14 : G.Adj (f 1) (f 4) := hM.adj 4 (by decide) (by decide)
  have a26 : G.Adj (f 2) (f 6) := hM.adj 6 (by decide) (by decide)
  have a410 : G.Adj (f 4) (f 10) := hM.adj 10 (by decide) (by decide)
  have a610 : G.Adj (f 6) (f 10) := hM.adj₂
  have axa : G.Adj x (f (MergedTree.manc j)) := by
    have := hM.adj (MergedTree.manc j) ha0 (by omega); rwa [hpa, hM.root] at this
  have aap : G.Adj (f (MergedTree.manc j)) (f (MergedTree.mpar j)) := by
    have := hM.adj (MergedTree.mpar j) (by omega) (by omega); rwa [hpp] at this
  have apj : G.Adj (f (MergedTree.mpar j)) (f j) := hM.adj j (by omega) hj'
  have nj10 : f 10 ≠ f j := fun e => by have := hM.inj 10 (by decide) j hj' e; omega
  by_cases ha1 : MergedTree.manc j = 1
  · have np : f 6 ≠ f (MergedTree.mpar j) := fun e => by
      have := hM.inj 6 (by decide) _ (by omega) e; rw [← this] at hpp; simp [MergedTree.mpar] at hpp; omega
    have na : f 2 ≠ f (MergedTree.manc j) := fun e => by have := hM.inj 2 (by decide) _ (by omega) e; omega
    exact no8 (hasCycleOfLength_eight ax2 a26 a610 a10.symm aj apj.symm aap.symm axa.symm
      (by nodup_by neq_at (G.dist x)))
  · have np : f 4 ≠ f (MergedTree.mpar j) := fun e => by
      have := hM.inj 4 (by decide) _ (by omega) e; rw [← this] at hpp; simp [MergedTree.mpar] at hpp; omega
    have na : f 1 ≠ f (MergedTree.manc j) := fun e => by have := hM.inj 1 (by decide) _ (by omega) e; omega
    exact no8 (hasCycleOfLength_eight ax1 a14 a410 a10.symm aj apj.symm aap.symm axa.symm
      (by nodup_by neq_at (G.dist x)))

omit [Fintype V] [DecidableRel G.Adj] in
/-- Any two distinct layer-three parents of a rim fold in `IsMTree` are ordinary (`11 ≤ i, j < 21`),
lie in one branch, and have different layer-two parents. -/
private theorem mfold_labels {x : V} {f : ℕ → V} (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) (hM : MergedTree.IsMTree G x f) {r : V} (dr : G.dist x r = 4)
    {i j : ℕ} (hi : 10 ≤ i) (hi' : i < 21) (hj : 10 ≤ j) (hj' : j < 21) (hij : i ≠ j)
    (ai : G.Adj r (f i)) (aj : G.Adj r (f j)) :
    11 ≤ i ∧ 11 ≤ j ∧ MergedTree.manc i = MergedTree.manc j ∧
      MergedTree.mpar i ≠ MergedTree.mpar j := by
  have hi11 : 11 ≤ i := by
    by_contra hlt; have hi10 : i = 10 := by omega
    subst hi10; exact mfold_ne_ten no8 hM dr (by omega) hj' ai aj
  have hj11 : 11 ≤ j := by
    by_contra hlt; have hj10 : j = 10 := by omega
    subst hj10; exact mfold_ne_ten no8 hM dr hi11 hi' aj ai
  have mprop : ∀ k < 21, 11 ≤ k → 0 < MergedTree.manc k ∧ MergedTree.manc k < 4 ∧
      MergedTree.mpar (MergedTree.manc k) = 0 ∧ 4 ≤ MergedTree.mpar k ∧
      MergedTree.mpar k < 10 ∧ MergedTree.mpar (MergedTree.mpar k) = MergedTree.manc k := by
    decide
  obtain ⟨hi0, hi4, hpai, hpi4, hpi10, hppi⟩ := mprop i hi' hi11
  obtain ⟨hj0, hj4, hpaj, hpj4, hpj10, hppj⟩ := mprop j hj' hj11
  have di : G.dist x (f i) = 3 := hM.dist_three hi hi'
  have dj : G.dist x (f j) = 3 := hM.dist_three hj hj'
  have dpi : G.dist x (f (MergedTree.mpar i)) = 2 := by
    rw [hM.dist _ (by omega)]; have : ∀ k < 10, 4 ≤ k → MergedTree.mlayer k = 2 := by decide
    exact this _ hpi10 hpi4
  have dpj : G.dist x (f (MergedTree.mpar j)) = 2 := by
    rw [hM.dist _ (by omega)]; have : ∀ k < 10, 4 ≤ k → MergedTree.mlayer k = 2 := by decide
    exact this _ hpj10 hpj4
  have dai : G.dist x (f (MergedTree.manc i)) = 1 := by
    rw [hM.dist _ (by omega)]; have : ∀ k < 4, 0 < k → MergedTree.mlayer k = 1 := by decide
    exact this _ hi4 hi0
  have daj : G.dist x (f (MergedTree.manc j)) = 1 := by
    rw [hM.dist _ (by omega)]; have : ∀ k < 4, 0 < k → MergedTree.mlayer k = 1 := by decide
    exact this _ hj4 hj0
  have api : G.Adj (f (MergedTree.mpar i)) (f i) := hM.adj i (by omega) hi'
  have apj : G.Adj (f (MergedTree.mpar j)) (f j) := hM.adj j (by omega) hj'
  have nij : f i ≠ f j := fun e => hij (hM.inj i hi' j hj' e)
  have hpne : MergedTree.mpar i ≠ MergedTree.mpar j := by
    intro hp; rw [← hp] at apj
    exact no4 (hasCycleOfLength_four ai api.symm apj aj.symm
      (ne_of_apply_ne (G.dist x) (by omega)) nij)
  have hanc : MergedTree.manc i = MergedTree.manc j := by
    by_contra ha
    have axai : G.Adj x (f (MergedTree.manc i)) := by
      have := hM.adj (MergedTree.manc i) hi0 (by omega); rwa [hpai, hM.root] at this
    have axaj : G.Adj x (f (MergedTree.manc j)) := by
      have := hM.adj (MergedTree.manc j) hj0 (by omega); rwa [hpaj, hM.root] at this
    have aapi : G.Adj (f (MergedTree.manc i)) (f (MergedTree.mpar i)) := by
      have := hM.adj (MergedTree.mpar i) (by omega) (by omega); rwa [hppi] at this
    have aapj : G.Adj (f (MergedTree.manc j)) (f (MergedTree.mpar j)) := by
      have := hM.adj (MergedTree.mpar j) (by omega) (by omega); rwa [hppj] at this
    have npp : f (MergedTree.mpar i) ≠ f (MergedTree.mpar j) :=
      fun e => hpne (hM.inj _ (by omega) _ (by omega) e)
    have naa : f (MergedTree.manc i) ≠ f (MergedTree.manc j) :=
      fun e => ha (hM.inj _ (by omega) _ (by omega) e)
    have dx : G.dist x x = 0 := SimpleGraph.dist_self
    exact no8 (hasCycleOfLength_eight axai aapi api ai.symm aj apj.symm aapj.symm axaj.symm
      (by nodup_by neq_at (G.dist x)))
  exact ⟨hi11, hj11, hanc, hpne⟩

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

/-- At a W-root `x` with two W-neighbours `y ≠ z`, if every W-root sees a hub at distance three,
then `horiz G x 2 = 0`. -/
theorem horiz_two_eq_zero (ht : ∀ w, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
    G.dist w h = 3 ∨ G.dist w k = 3) {x y z : V} (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hxh : 3 ≤ G.dist h x) (hxk : 3 ≤ G.dist k x) (hyh : 3 ≤ G.dist h y) (hyk : 3 ≤ G.dist k y)
    (hzh : 3 ≤ G.dist h z) (hzk : 3 ≤ G.dist k z) : horiz G x 2 = 0 := by
  by_contra h2ne
  have hc := H.conn
  obtain ⟨m, hm⟩ := even_horiz (G := G) x 2
  have h2ge : 2 ≤ horiz G x 2 := by omega
  have hid := H.identity hxh hxk
  have hex := H.excess_le x
  have h1 : horiz G x 1 = 0 := by omega
  have h2 : horiz G x 2 = 2 := by omega
  have h3 : horiz G x 3 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  obtain ⟨hx3, hk3⟩ := H.both_of_excess (w := x) (by omega)
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
  have step : ∀ {w : V}, G.dist x w = 1 → (G.dist w h = 3 ∨ G.dist w k = 3) →
      ∃ p q u, (u = h ∨ u = k) ∧ G.Adj w p ∧ G.Adj p q ∧ G.Adj q u ∧
        G.dist x p = 2 ∧ G.dist x q = 2 := by
    intro w dw hw
    rcases hw with e | e
    · obtain ⟨p, q, hwp, hpq, hqh, dp, dq⟩ := dist_three_step_layer3 hc h1 dw hx3 e
      exact ⟨p, q, h, Or.inl rfl, hwp, hpq, hqh, dp, dq.resolve_right (fun dq3 =>
        not_adj_of_horiz_eq_zero h3 dq3 hx3 hqh)⟩
    · obtain ⟨p, q, hwp, hpq, hqk, dp, dq⟩ := dist_three_step_layer3 hc h1 dw hk3 e
      exact ⟨p, q, k, Or.inr rfl, hwp, hpq, hqk, dp, dq.resolve_right (fun dq3 =>
        not_adj_of_horiz_eq_zero h3 dq3 hk3 hqk)⟩
  obtain ⟨p₁, q₁, u₁, hu₁, hyp₁, hpq₁, hqu₁, dp₁, dq₁⟩ := step dy (ht y hyh hyk)
  obtain ⟨p₂, q₂, u₂, hu₂, hzp₂, hpq₂, hqu₂, dp₂, dq₂⟩ := step dz (ht z hzh hzk)
  have hp12 : p₁ ≠ p₂ := ne_of_parent_ne rfl b2 dp₁ dy dz hyp₁ hzp₂ hyz
  have hp1q2 : p₁ ≠ q₂ := by
    rintro rfl
    have t := dist_le_dist_add hc y p₁ u₂
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hyp₁, SimpleGraph.dist_eq_one_iff_adj.mpr hqu₂,
      SimpleGraph.dist_comm (u := y)] at t
    rcases hu₂ with rfl | rfl <;> omega
  rcases eq_or_eq_of_horiz_le_two (by omega : horiz G x 2 ≤ 2) dp₂ dq₂ dp₁ dq₁ hpq₂ hpq₁ with h | h
  · exact hp12 h
  · exact hp1q2 h

/-- At a W-root `x` with two W-neighbours `y ≠ z`, if every W-root sees a hub at distance three,
then `surplus G x 3 = 0`. -/
theorem surplus_three_eq_zero (ht : ∀ w, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
    G.dist w h = 3 ∨ G.dist w k = 3) {x y z : V} (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hxh : 3 ≤ G.dist h x) (hxk : 3 ≤ G.dist k x) (hyh : 3 ≤ G.dist h y) (hyk : 3 ≤ G.dist k y)
    (hzh : 3 ≤ G.dist h z) (hzk : 3 ≤ G.dist k z) : surplus G x 3 = 0 := by
  by_contra hb3ne
  have : DecidableEq V := Classical.decEq V
  have hc := H.conn
  have h2 := H.horiz_two_eq_zero ht hyz hxy hxz hxh hxk hyh hyk hzh hzk
  have hid := H.identity hxh hxk
  have hex := H.excess_le x
  have h1 : horiz G x 1 = 0 := by omega
  have b2 : surplus G x 2 = 0 := by omega
  have hb3 : surplus G x 3 = 1 := by omega
  have dy : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxz
  have cub2 : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun hv =>
    H.cubic _ (by rintro rfl; rw [SimpleGraph.dist_comm] at hv; omega)
      (by rintro rfl; rw [SimpleGraph.dist_comm] at hv; omega)
  obtain ⟨f₀, hM₀⟩ := MergedTree.exists_mtree hc cub2 h1 h2 b2 H.no4 hb3
  -- Helper: if `x` has `b₃ = 1` and a vertex `q` of layer 3 has two parents `p₁` (under `y`) and
  -- `p₂` (under `z`), then `q = f₀ 10`, `{f₀ 1, f₀ 2} = {y, z}`, and any hub at dist 3 from `x`
  -- lies in `17..20`.
  have identify_branches : ∀ {q p₁ p₂ : V}, G.dist x q = 3 → G.dist x p₁ = 2 → G.dist x p₂ = 2 →
      G.Adj y p₁ → G.Adj p₁ q → G.Adj z p₂ → G.Adj p₂ q →
      q = f₀ 10 ∧ ∀ u, G.dist x u = 3 → 3 ≤ G.dist u y → 3 ≤ G.dist u z →
        ∃ l ∈ [17, 18, 19, 20], f₀ l = u := by
    intro q p₁ p₂ dq dp₁ dp₂ hyp₁ hp₁q hzp₂ hp₂q
    have hp12 : p₁ ≠ p₂ := ne_of_parent_ne rfl b2 dp₁ dy dz hyp₁ hzp₂ hyz
    obtain ⟨lq, hlq, hlq', rfl⟩ := hM₀.cover₃ hc dq
    have hlq10 : lq = 10 := by
      by_contra hne
      have e1 := hM₀.up lq (by omega) hlq' p₁ hp₁q.symm dp₁
      have e2 := hM₀.up lq (by omega) hlq' p₂ hp₂q.symm dp₂
      exact hp12 (e1.trans e2.symm)
    subst hlq10
    have hp1_46 : p₁ = f₀ 4 ∨ p₁ = f₀ 6 := hM₀.two p₁ hp₁q.symm dp₁
    have hp2_46 : p₂ = f₀ 4 ∨ p₂ = f₀ 6 := hM₀.two p₂ hp₂q.symm dp₂
    have hy12 : y = f₀ 1 ∨ y = f₀ 2 := by
      rcases hp1_46 with rfl | rfl
      · left; exact eq_of_surplus_eq_zero rfl b2 (hM₀.dist 4 (by decide)) dy (hM₀.dist 1 (by decide))
          hyp₁ (hM₀.adj 4 (by decide) (by decide))
      · right; exact eq_of_surplus_eq_zero rfl b2 (hM₀.dist 6 (by decide)) dy (hM₀.dist 2 (by decide))
          hyp₁ (hM₀.adj 6 (by decide) (by decide))
    have hz12 : z = f₀ 1 ∨ z = f₀ 2 := by
      rcases hp2_46 with rfl | rfl
      · left; exact eq_of_surplus_eq_zero rfl b2 (hM₀.dist 4 (by decide)) dz (hM₀.dist 1 (by decide))
          hzp₂ (hM₀.adj 4 (by decide) (by decide))
      · right; exact eq_of_surplus_eq_zero rfl b2 (hM₀.dist 6 (by decide)) dz (hM₀.dist 2 (by decide))
          hzp₂ (hM₀.adj 6 (by decide) (by decide))
    have hyz12 : (y = f₀ 1 ∧ z = f₀ 2) ∨ (y = f₀ 2 ∧ z = f₀ 1) := by
      rcases hy12 with rfl | rfl <;> rcases hz12 with e | e
      · exact (hyz e.symm).elim
      · exact Or.inl ⟨rfl, e⟩
      · exact Or.inr ⟨rfl, e⟩
      · exact (hyz e.symm).elim
    refine ⟨rfl, fun u du duy duz => ?_⟩
    obtain ⟨l, hl, hl', rfl⟩ := hM₀.cover₃ hc du
    have hdu1 : 3 ≤ G.dist (f₀ l) (f₀ 1) := by rcases hyz12 with ⟨rfl, -⟩ | ⟨-, rfl⟩ <;> assumption
    have hdu2 : 3 ≤ G.dist (f₀ l) (f₀ 2) := by rcases hyz12 with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> assumption
    have h17 : 17 ≤ l := by
      by_contra hlt
      have hle2 : G.dist (f₀ l) (f₀ 1) ≤ 2 ∨ G.dist (f₀ l) (f₀ 2) ≤ 2 := by
        have hstep : ∀ m < 17, 10 ≤ m →
            ((MergedTree.mpar m = 4 ∨ MergedTree.mpar m = 5) ∧ MergedTree.mpar (MergedTree.mpar m) = 1) ∨
            ((MergedTree.mpar m = 6 ∨ MergedTree.mpar m = 7) ∧ MergedTree.mpar (MergedTree.mpar m) = 2) := by
          decide
        rcases hstep l (by omega) hl with ⟨hp, hpp⟩ | ⟨hp, hpp⟩
        · left
          have a1 : G.Adj (f₀ (MergedTree.mpar l)) (f₀ l) := hM₀.adj l (by omega) hl'
          have a2 : G.Adj (f₀ 1) (f₀ (MergedTree.mpar l)) := by
            have := hM₀.adj (MergedTree.mpar l) (by omega) (by omega); rwa [hpp] at this
          have t := dist_le_dist_add hc (f₀ l) (f₀ (MergedTree.mpar l)) (f₀ 1)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr a1.symm, SimpleGraph.dist_eq_one_iff_adj.mpr a2.symm] at t
          omega
        · right
          have a1 : G.Adj (f₀ (MergedTree.mpar l)) (f₀ l) := hM₀.adj l (by omega) hl'
          have a2 : G.Adj (f₀ 2) (f₀ (MergedTree.mpar l)) := by
            have := hM₀.adj (MergedTree.mpar l) (by omega) (by omega); rwa [hpp] at this
          have t := dist_le_dist_add hc (f₀ l) (f₀ (MergedTree.mpar l)) (f₀ 2)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr a1.symm, SimpleGraph.dist_eq_one_iff_adj.mpr a2.symm] at t
          omega
      omega
    exact ⟨l, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, rfl⟩
  -- Split on `t(x) = 1` vs `t(x) = 2`.
  have htx : 1 ≤ ∑ u ∈ layer G x 3, (G.degree u - 3) := by
    have : G.dist x h = 3 ∨ G.dist x k = 3 := ht x hxh hxk
    rcases this with eh | ek
    · exact H.one_le_excess eh
    · exact H.symm.one_le_excess ek
  by_cases ht2 : 2 ≤ ∑ u ∈ layer G x 3, (G.degree u - 3)
  · -- **Subcase `b₃ = 1, t = 2` (`h₃ = 2, b₄ = 0`).**
    obtain ⟨hxh3, hxk3⟩ := H.both_of_excess ht2
    obtain ⟨mh, hmh⟩ := even_horiz (G := G) x 3
    have h3pos : 2 ≤ horiz G x 3 := by
      by_contra h0
      have h3z : horiz G x 3 = 0 := by omega
      rcases ht y hyh hyk with eyh | eyk
      · obtain ⟨p, q, -, hpq, hqh, dp, dq⟩ := dist_three_step_layer3 hc h1 dy hxh3 eyh
        rcases dq with dq2 | dq3
        · exact not_adj_of_horiz_eq_zero h2 dp dq2 hpq
        · exact not_adj_of_horiz_eq_zero h3z dq3 hxh3 hqh
      · obtain ⟨p, q, -, hpq, hqk, dp, dq⟩ := dist_three_step_layer3 hc h1 dy hxk3 eyk
        rcases dq with dq2 | dq3
        · exact not_adj_of_horiz_eq_zero h2 dp dq2 hpq
        · exact not_adj_of_horiz_eq_zero h3z dq3 hxk3 hqk
    have h3 : horiz G x 3 = 2 := by omega
    have b4 : surplus G x 4 = 0 := by omega
    -- Both `y` and `z` reach `{h, k}` via the unique horizontal edge `(q, w)` in layer 3.
    have step3 : ∀ {w : V}, G.dist x w = 1 → (G.dist w h = 3 ∨ G.dist w k = 3) →
        ∃ p q u, (u = h ∨ u = k) ∧ G.Adj w p ∧ G.Adj p q ∧ G.Adj q u ∧
          G.dist x p = 2 ∧ G.dist x q = 3 := by
      intro w dw hw
      rcases hw with e | e
      · obtain ⟨p, q, hwp, hpq, hqh, dp, dq⟩ := dist_three_step_layer3 hc h1 dw hxh3 e
        exact ⟨p, q, h, Or.inl rfl, hwp, hpq, hqh, dp, dq.resolve_left (fun dq2 =>
          not_adj_of_horiz_eq_zero h2 dp dq2 hpq)⟩
      · obtain ⟨p, q, hwp, hpq, hqk, dp, dq⟩ := dist_three_step_layer3 hc h1 dw hxk3 e
        exact ⟨p, q, k, Or.inr rfl, hwp, hpq, hqk, dp, dq.resolve_left (fun dq2 =>
          not_adj_of_horiz_eq_zero h2 dp dq2 hpq)⟩
    obtain ⟨p₁, q₁, u₁, hu₁, hyp₁, hpq₁, hqu₁, dp₁, dq₁⟩ := step3 dy (ht y hyh hyk)
    obtain ⟨p₂, q₂, u₂, hu₂, hzp₂, hpq₂, hqu₂, dp₂, dq₂⟩ := step3 dz (ht z hzh hzk)
    have du₁ : G.dist x u₁ = 3 := by rcases hu₁ with rfl | rfl <;> assumption
    have du₂ : G.dist x u₂ = 3 := by rcases hu₂ with rfl | rfl <;> assumption
    have hq1_ne_u2 : q₁ ≠ u₂ := by
      rintro rfl
      have t := dist_le_dist_add hc y p₁ q₁
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hyp₁, SimpleGraph.dist_eq_one_iff_adj.mpr hpq₁,
        SimpleGraph.dist_comm (u := y)] at t
      rcases hu₂ with rfl | rfl <;> omega
    have hq12 : q₁ = q₂ :=
      (eq_or_eq_of_horiz_le_two (by omega) dq₂ du₂ dq₁ du₁ hqu₂ hqu₁).resolve_right hq1_ne_u2
    subst hq12
    obtain ⟨hq10, hC⟩ := identify_branches dq₁ dp₁ dp₂ hyp₁ hpq₁ hzp₂ hpq₂
    have run_m2 : ∀ {h' k' : V} (H' : Hyp G h' k'),
        G.Adj (f₀ 10) h' →
        (∃ lh ∈ [17, 18, 19, 20], f₀ lh = h') →
        (∃ lk ∈ [17, 18, 19, 20], f₀ lk = k') → False := by
      intro h' k' H' ha10 ⟨lh, hlh, hflh⟩ ⟨lk, hlk, hflk⟩
      have hne_lk : lh ≠ lk := fun e => H'.ne (hflh.symm.trans ((congrArg f₀ e).trans hflk))
      have hn2 := norm_m2_ok lh hlh lk hlk hne_lk
      generalize m2Norm lh lk = code at hn2
      obtain ⟨e17, e189⟩ := hn2
      let f := f₀ ∘ mAut code
      have hM : MergedTree.IsMTree G x f := SingleHubHex41.isMTree_comp hM₀ (isMAut_mAut code)
      have hf10 : f 10 = f₀ 10 := by change f₀ (mAut code 10) = f₀ 10; rw [mAut_fix10 code]
      have hf17 : f 17 = h' := by change f₀ (mAut code 17) = h'; rw [e17, hflh]
      have ha1017 : G.Adj (f 10) (f 17) := by rw [hf10, hf17]; exact ha10
      have finish : ∀ (hb : ℕ), (hb = 18 ∨ hb = 19) → f hb = k' →
          Completion.Refuted 42 [(17, 4), (hb, 4)]
            (Completion.init 42 (MergedChart.E [(17, 1), (hb, 1)] [(10, 17)] []) MergedChart.mcl 0 0) →
          False := by
        intro hb hhb hfhb href
        have hdeg_f : ∀ l, 10 ≤ l → l < 21 → G.degree (f l) = 3 + excessOf [(17, 1), (hb, 1)] l := by
          intro l hl hl'
          by_cases h17l : l = 17
          · subst h17l; rw [hf17, H'.dh]; rcases hhb with rfl | rfl <;> decide
          by_cases hbl : l = hb
          · subst hbl; rw [hfhb, H'.dk]; rcases hhb with rfl | rfl <;> decide
          · rw [H'.cubic (f l) (fun e => h17l (hM.inj l hl' 17 (by decide) (e.trans hf17.symm)))
              (fun e => hbl (hM.inj l hl' hb (by omega) (e.trans hfhb.symm)))]
            have hex0 : excessOf [(17, 1), (hb, 1)] l = 0 := by
              simp [excessOf, Ne.symm h17l, Ne.symm hbl]
            rw [hex0]
        obtain ⟨g, hgt, hErange, hE, hCl, hfar, -, -⟩ :=
          MergedChart.exists_labels hc hM (n := 42) (near := [(17, 1), (hb, 1)])
            (hor := [(10, 17)]) (rlist := []) hdeg_f
            (by decide) (by intro e he; simp at he; subst he; decide)
            (by intro e he; simp at he; subst he; exact ha1017)
            (fun a b ha hab hb' hadj => by
              simp only [List.mem_singleton, Prod.mk.injEq]
              have e1 := eq_or_eq_of_horiz_le_two (by omega : horiz G x 3 ≤ 2)
                (hM.dist_three (by decide) (by decide)) (hM.dist_three (by decide) (by decide))
                (hM.dist_three ha (by omega)) (hM.dist_three (by omega) hb') ha1017 hadj
              have e2 := eq_or_eq_of_horiz_le_two (by omega : horiz G x 3 ≤ 2)
                (hM.dist_three (by decide) (by decide)) (hM.dist_three (by decide) (by decide))
                (hM.dist_three (by omega) hb') (hM.dist_three ha (by omega)) ha1017 hadj.symm
              rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
              · have := hM.inj a (by omega) 10 (by decide) e1
                have := hM.inj b hb' 10 (by decide) e2; omega
              · exact ⟨hM.inj a (by omega) 10 (by decide) e1, hM.inj b hb' 17 (by decide) e2⟩
              · have := hM.inj a (by omega) 17 (by decide) e1
                have := hM.inj b hb' 10 (by decide) e2; omega
              · have := hM.inj a (by omega) 17 (by decide) e1
                have := hM.inj b hb' 17 (by decide) e2; omega)
            (by simp) (fun _ hm => by cases hm)
            (fun r dr => by
              have := sub_one_le_surplus (G := G) (y := x) (i := 3) (j := 4) rfl dr; omega)
            (by simp only [List.map_nil, List.length_nil]
                rcases hhb with rfl | rfl <;> decide)
        exact H'.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by omega)
          ((hgt 17 (by decide)).trans hf17) ((hgt hb (by omega)).trans hfhb) href
      rcases e189 with e18 | e19
      · exact finish 18 (Or.inl rfl) (by change f₀ (mAut code 18) = _; rw [e18, hflk]) refuted_m2_18
      · exact finish 19 (Or.inr rfl) (by change f₀ (mAut code 19) = _; rw [e19, hflk]) refuted_m2_19
    rcases hu₁ with hu₁ | hu₁
    · exact run_m2 H (hq10 ▸ hu₁ ▸ hqu₁) (hC h hxh3 hyh hzh) (hC k hxk3 hyk hzk)
    · exact run_m2 H.symm (hq10 ▸ hu₁ ▸ hqu₁) (hC k hxk3 hyk hzk) (hC h hxh3 hyh hzh)
  · -- **Subcase `b₃ = 1, t = 1` (`h₃ = 0, b₄ = 1`).**
    obtain ⟨mh, hmh⟩ := even_horiz (G := G) x 3
    have h3 : horiz G x 3 = 0 := by omega
    have b4 : surplus G x 4 = 1 := by omega
    have run_m1 : ∀ {h' k' : V} (H' : Hyp G h' k'),
        G.dist x h' = 3 → G.dist x k' = 4 →
        3 ≤ G.dist h' y → 3 ≤ G.dist h' z →
        G.dist y k' = 3 → G.dist z k' = 3 → False := by
      intro h' k' H' dh' dk' dyh' dzh' dyk' dzk'
      obtain ⟨p₁, q₁, hyp₁, hpq₁, hqk₁, dp₁, dq₁⟩ := dist_three_step_layer4 hc dy dk' dyk'
      obtain ⟨p₂, q₂, hzp₂, hpq₂, hqk₂, dp₂, dq₂⟩ := dist_three_step_layer4 hc dz dk' dzk'
      have hp12 : p₁ ≠ p₂ := ne_of_parent_ne rfl b2 dp₁ dy dz hyp₁ hzp₂ hyz
      have hq12 : q₁ = q₂ := by
        by_contra hqne
        have dx : G.dist x x = 0 := SimpleGraph.dist_self
        exact H'.no8 (hasCycleOfLength_eight hxy hyp₁ hpq₁ hqk₁ hqk₂.symm hpq₂.symm hzp₂.symm hxz.symm
          (by nodup_by neq_at (G.dist x)))
      subst hq12
      obtain ⟨hq10, hC⟩ := identify_branches dq₁ dp₁ dp₂ hyp₁ hpq₁ hzp₂ hpq₂
      obtain ⟨lh, hlh, hflh⟩ := hC h' dh' dyh' dzh'
      -- Extract the unique rim fold `r` (`b₄ = 1`) and normalize `(lh, fold)`.
      obtain ⟨r, dr, hr2, hruniq⟩ := surplus_one_unique hc (rfl : 4 = 3 + 1) b4
      obtain ⟨u₁, u₂, hu12, du₁, du₂, au₁, au₂⟩ := exists_two_nbrAt (by omega : 2 ≤ nbrAt G x r 3)
      obtain ⟨i₀, hi₀, hi₀', rfl⟩ := hM₀.cover₃ hc du₁
      obtain ⟨j₀, hj₀, hj₀', rfl⟩ := hM₀.cover₃ hc du₂
      have hij₀ : i₀ ≠ j₀ := fun e => hu12 (congrArg f₀ e)
      obtain ⟨hi11, hj11, hanc, hpar⟩ := mfold_labels H'.no4 H'.no8 hM₀ dr hi₀ hi₀' hj₀ hj₀' hij₀ au₁ au₂
      obtain ⟨fp, hfp_mem, af1, af2⟩ : ∃ fp ∈ validMFolds, G.Adj r (f₀ fp.1) ∧ G.Adj r (f₀ fp.2) := by
        rcases lt_or_gt_of_ne hij₀ with hlt | hgt
        · exact ⟨(i₀, j₀), mem_validMFolds i₀ (List.mem_range.mpr hi₀') j₀ (List.mem_range.mpr hj₀')
            hi11 hlt hanc hpar, au₁, au₂⟩
        · exact ⟨(j₀, i₀), mem_validMFolds j₀ (List.mem_range.mpr hj₀') i₀ (List.mem_range.mpr hi₀')
            hj11 hgt hanc.symm hpar.symm, au₂, au₁⟩
      have hn1 := norm_m1_ok lh hlh fp hfp_mem
      rcases hres : m1Norm lh fp with ⟨code, rep⟩
      rw [hres] at hn1
      obtain ⟨e17, hrep_mem, hrmap⟩ := hn1
      let f := f₀ ∘ mAut code
      have hM : MergedTree.IsMTree G x f := SingleHubHex41.isMTree_comp hM₀ (isMAut_mAut code)
      have hf10 : f 10 = f₀ 10 := by change f₀ (mAut code 10) = f₀ 10; rw [mAut_fix10 code]
      have hf17 : f 17 = h' := by change f₀ (mAut code 17) = h'; rw [e17, hflh]
      have ha10k : G.Adj (f 10) k' := by rw [hf10, ← hq10]; exact hqk₁
      have ar1 : G.Adj r (f rep.1) := by
        rcases hrmap with ⟨r1, -⟩ | ⟨r1, -⟩
        · change G.Adj r (f₀ (mAut code rep.1)); rw [r1]; exact af1
        · change G.Adj r (f₀ (mAut code rep.1)); rw [r1]; exact af2
      have ar2 : G.Adj r (f rep.2) := by
        rcases hrmap with ⟨-, r2⟩ | ⟨-, r2⟩
        · change G.Adj r (f₀ (mAut code rep.2)); rw [r2]; exact af2
        · change G.Adj r (f₀ (mAut code rep.2)); rw [r2]; exact af1
      have finish_m1 : ∀ (fp' : ℕ × ℕ), fp' ∈ [(11, 12), (17, 19), (18, 19)] →
          G.Adj r (f fp'.1) → G.Adj r (f fp'.2) →
          Completion.Refuted 42 [(17, 4), (22, 4)]
            (Completion.init 42 (MergedChart.E [(17, 1)] [] [fp']) MergedChart.mcl 0 0) → False := by
        intro fp' hfp' ar1' ar2' href
        have hfp_v : 11 ≤ fp'.1 ∧ fp'.1 < fp'.2 ∧ fp'.2 < 21 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp'
          rcases hfp' with rfl | rfl | rfl <;> decide
        have hdeg_f : ∀ l, 10 ≤ l → l < 21 → G.degree (f l) = 3 + excessOf [(17, 1)] l := by
          intro l hl hl'
          by_cases h17l : l = 17
          · subst h17l; rw [hf17, H'.dh]; decide
          · rw [H'.cubic (f l) (fun e => h17l (hM.inj l hl' 17 (by decide) (e.trans hf17.symm)))
              (fun e => by have := hM.dist_three hl hl'; rw [e] at this; omega)]
            have hex0 : excessOf [(17, 1)] l = 0 := by
              simp [excessOf, Ne.symm h17l]
            rw [hex0]
        obtain ⟨g, hgt, hErange, hE, hCl, hfar, -, hg10⟩ :=
          MergedChart.exists_labels hc hM (n := 42) (near := [(17, 1)]) (hor := []) (rlist := [(r, fp')])
            hdeg_f
            List.nodup_nil (fun _ hm => by cases hm) (fun _ hm => by cases hm)
            (fun a b ha hab hb' hadj => absurd hadj
              (not_adj_of_horiz_eq_zero h3 (hM.dist_three ha (by omega)) (hM.dist_three (by omega) hb')))
            (by simp)
            (by intro t ht; simp only [List.mem_singleton] at ht; subst ht
                exact ⟨dr, hfp_v.1, hfp_v.2.1, hfp_v.2.2, ar1', ar2'⟩)
            (fun r' dr' => by
              by_cases he : r' = r
              · rw [he, hr2]
              · have := hruniq r' dr' he; omega)
            (by simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp'
                rcases hfp' with rfl | rfl | rfl <;> decide)
        have hg22 : g 22 = k' := hg10 k' dk' ha10k (by
          simp only [List.map_cons, List.map_nil]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hfp'
          rcases hfp' with rfl | rfl | rfl <;> decide)
        exact H'.false_of_chart_labels_init0 g hErange hE hCl hfar (by decide) (by decide)
          ((hgt 17 (by decide)).trans hf17) hg22 href
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrep_mem
      rcases hrep_mem with rfl | rfl | rfl
      · exact finish_m1 (11, 12) (by decide) ar1 ar2 refuted_m1_11_12
      · exact finish_m1 (17, 19) (by decide) ar1 ar2 refuted_m1_17_19
      · exact finish_m1 (18, 19) (by decide) ar1 ar2 refuted_m1_18_19
    -- Neither `y` nor `z` can see the depth-3 hub (since `h₃ = 0`), so both see the rim hub!
    have no_see_d3 : ∀ {w u : V}, G.dist x w = 1 → G.dist x u = 3 → G.dist w u ≠ 3 := by
      intro w u dw du hwu
      obtain ⟨p, q, -, hpq, hqu, dp, dq⟩ := dist_three_step_layer3 hc h1 dw du hwu
      rcases dq with dq2 | dq3
      · exact not_adj_of_horiz_eq_zero h2 dp dq2 hpq
      · exact not_adj_of_horiz_eq_zero h3 dq3 du hqu
    rcases ht x hxh hxk with exh | exk
    · have exk4 : G.dist x k = 4 := by
        have := H.diam.2 x k; have : G.dist x k ≠ 3 := fun e => by
          have := H.symm.one_le_excess e; have := H.one_le_excess exh
          have h2' : 2 ≤ ∑ u ∈ layer G x 3, (G.degree u - 3) := by
            have hsub : ({h, k} : Finset V) ⊆ layer G x 3 := by
              intro u hu; simp only [mem_insert, mem_singleton, mem_layer] at hu ⊢
              rcases hu with rfl | rfl <;> assumption
            have hs := sum_le_sum_of_subset (f := fun u => G.degree u - 3) hsub
            rw [sum_pair H.ne, H.dh, H.dk] at hs; exact hs
          omega
        rw [SimpleGraph.dist_comm] at hxk; omega
      exact run_m1 H exh exk4 hyh hzh ((ht y hyh hyk).resolve_left (no_see_d3 dy exh))
        ((ht z hzh hzk).resolve_left (no_see_d3 dz exh))
    · have exh4 : G.dist x h = 4 := by
        have := H.diam.2 x h; have : G.dist x h ≠ 3 := fun e => by
          have h2' : 2 ≤ ∑ u ∈ layer G x 3, (G.degree u - 3) := by
            have hsub : ({h, k} : Finset V) ⊆ layer G x 3 := by
              intro u hu; simp only [mem_insert, mem_singleton, mem_layer] at hu ⊢
              rcases hu with rfl | rfl <;> assumption
            have hs := sum_le_sum_of_subset (f := fun u => G.degree u - 3) hsub
            rw [sum_pair H.ne, H.dh, H.dk] at hs; exact hs
          omega
        rw [SimpleGraph.dist_comm] at hxh; omega
      exact run_m1 H.symm exk exh4 hyk hzk ((ht y hyh hyk).resolve_right (no_see_d3 dy exk))
        ((ht z hzh hzk).resolve_right (no_see_d3 dz exk))

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.TwoDegreeFour42
