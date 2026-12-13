import MathProofs.ErdosGyarfas.DiameterFour.TreeChart
import MathProofs.ErdosGyarfas.DiameterFour.MergedChart
import MathProofs.ErdosGyarfas.DiameterFour.TwoHubs
import MathProofs.ErdosGyarfas.DiameterFour.Completion
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Defs

/-!
# Mixed hubs (degrees 4 and 5) at order 43: hypotheses, shared geometry, and analytical exclusions

This module provides:
* `Hyp`: the hypotheses of Claim M at order `43` (diameter `≤ 4`, one degree-`4` hub `h`, one
  degree-`5` hub `k`, all other vertices cubic, no `C₄`, no `C₈`).
* `exists_w_root`, `identity`, `false_of_chart_labels_init0`, `false_of_chart_labels_init0_swap`.
* Generic horizontal-edge and rim-fold extraction, feasibility, and automorphism transfer for both
  `RootedTree.IsTree` and `MergedTree.IsMTree`.
* The certificate-free analytical exclusions of our non-circular proof DAG:
  1. `c6_fold_forces_t_pos` (for `CaseT0`),
  2. `no_a2` (`horiz₂ = 0` from `no_t0`),
  3. `dist_h_eq_three_of_no_t0_no_t2` (every W-vertex sees `h` at distance `3` once `no_t0` and
     `no_t2` hold),
  4. `no_b3_t1` (`b₃ = 1, t = 1` excluded analytically from `no_t0 + no_a2 + no_t2`),
  5. `no_t1_b3_eq_0` and `no_t3_same_branch` (excluded analytically via `C₈`),
  6. `no_l3_edge_in_w_branch` and `no_fold_in_w_branch` (for `CaseT3`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.MixedHub43

open SimpleGraph Finset RootedTree TreeChart MergedTree MergedChart Defs

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Shared edge/pair lists and elementary helper lemmas -/

/-- All `66` unordered layer-three pairs `(a, b)` with `10 ≤ a < b < 22`. -/
def allTreePairs : List (ℕ × ℕ) :=
  TreeChart.parents.flatMap fun a => (TreeChart.parents.filter fun b => a < b).map (a, ·)

/-- All `55` unordered layer-three pairs `(a, b)` with `10 ≤ a < b < 21` in the merged tree. -/
def allMTreePairs : List (ℕ × ℕ) :=
  mparents.flatMap fun a => (mparents.filter fun b => a < b).map (a, ·)

theorem allTreePairs_nodup : allTreePairs.Nodup := by decide +kernel
theorem allMTreePairs_nodup : allMTreePairs.Nodup := by decide +kernel
theorem validFolds_nodup : validFolds.Nodup := by decide +kernel
theorem validMFolds_nodup : validMFolds.Nodup := by decide +kernel

theorem mem_allTreePairs_iff {a b : ℕ} :
    (a, b) ∈ allTreePairs ↔ 10 ≤ a ∧ a < b ∧ b < 22 := by
  simp only [allTreePairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    TreeChart.mem_parents_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨a', ⟨ha1, ha2⟩, b', ⟨⟨hb1, hb2⟩, hab⟩, h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨ha1, hab, hb2⟩
  · rintro ⟨ha, hab, hb⟩
    exact ⟨a, ⟨ha, by omega⟩, b, ⟨⟨by omega, hb⟩, hab⟩, rfl⟩

theorem mem_allMTreePairs_iff {a b : ℕ} :
    (a, b) ∈ allMTreePairs ↔ 10 ≤ a ∧ a < b ∧ b < 21 := by
  simp only [allMTreePairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    MergedChart.mem_mparents_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨a', ⟨ha1, ha2⟩, b', ⟨⟨hb1, hb2⟩, hab⟩, h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨ha1, hab, hb2⟩
  · rintro ⟨ha, hab, hb⟩
    exact ⟨a, ⟨ha, by omega⟩, b, ⟨⟨by omega, hb⟩, hab⟩, rfl⟩

theorem mem_validFolds_of {a b : ℕ} (ha : 10 ≤ a) (hab : a < b) (hb : b < 22)
    (hanc : anc a = anc b) (hpar : par a ≠ par b) : (a, b) ∈ validFolds := by
  have h : ∀ u ∈ TreeChart.parents, ∀ v ∈ TreeChart.parents, u < v →
      anc u = anc v → par u ≠ par v → (u, v) ∈ validFolds := by decide
  exact h a (TreeChart.mem_parents_iff.mpr ⟨ha, by omega⟩)
    b (TreeChart.mem_parents_iff.mpr ⟨by omega, hb⟩) hab hanc hpar

theorem validFolds_spec {e : ℕ × ℕ} (he : e ∈ validFolds) :
    10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2 ∧ par e.1 ≠ par e.2 := by
  have h : ∀ p ∈ validFolds,
      10 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < 22 ∧ anc p.1 = anc p.2 ∧ par p.1 ≠ par p.2 := by decide
  exact h e he

theorem mem_validMFolds_of {a b : ℕ} (ha : 11 ≤ a) (hab : a < b) (hb : b < 21)
    (hanc : manc a = manc b) (hpar : mpar a ≠ mpar b) : (a, b) ∈ validMFolds := by
  have h : ∀ u ∈ List.range 21, ∀ v ∈ List.range 21, 11 ≤ u → u < v →
      manc u = manc v → mpar u ≠ mpar v → (u, v) ∈ validMFolds := by decide
  exact h a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr hb) ha hab hanc hpar

theorem validMFolds_spec {e : ℕ × ℕ} (he : e ∈ validMFolds) :
    11 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21 ∧ manc e.1 = manc e.2 ∧ mpar e.1 ≠ mpar e.2 := by
  have h : ∀ p ∈ validMFolds,
      11 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < 21 ∧ manc p.1 = manc p.2 ∧ mpar p.1 ≠ mpar p.2 := by decide
  exact h e he

/-- Extract the exact undirected pairs matching `normEdge σ e = d`. -/
theorem normEdge_eq_iff {σ : ℕ → ℕ} {e d : ℕ × ℕ} (h : normEdge σ e = d) :
    (σ e.1 = d.1 ∧ σ e.2 = d.2) ∨ (σ e.1 = d.2 ∧ σ e.2 = d.1) := by
  unfold normEdge at h
  dsimp only at h
  split_ifs at h
  · exact Or.inl (Prod.mk.inj h)
  · exact Or.inr ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Transfer an undirected adjacency across `f ∘ σ` when `normEdge σ e = d`. -/
theorem adj_of_normEdge {f : ℕ → V} {σ : ℕ → ℕ} {e d : ℕ × ℕ}
    (h : normEdge σ e = d) (hadj : G.Adj (f d.1) (f d.2)) :
    G.Adj ((f ∘ σ) e.1) ((f ∘ σ) e.2) := by
  rcases normEdge_eq_iff h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change G.Adj (f (σ e.1)) (f (σ e.2)); rw [h1, h2]; exact hadj
  · change G.Adj (f (σ e.1)) (f (σ e.2)); rw [h1, h2]; exact hadj.symm

/-! ### Merged-tree rim-fold geometry -/

omit [Fintype V] [DecidableRel G.Adj] in
/-- In `IsMTree G x f`, no rim fold can use the merged vertex `10` as a parent (`C₈`). -/
theorem mfold_ne_ten {x : V} {f : ℕ → V} (no8 : ¬HasCycleOfLength G 8)
    (hM : IsMTree G x f) {r : V} (dr : G.dist x r = 4) {j : ℕ}
    (hj : 11 ≤ j) (hj' : j < 21) (a10 : G.Adj r (f 10)) (aj : G.Adj r (f j)) : False := by
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have d1 : G.dist x (f 1) = 1 := hM.dist 1 (by decide)
  have d2 : G.dist x (f 2) = 1 := hM.dist 2 (by decide)
  have d4 : G.dist x (f 4) = 2 := hM.dist 4 (by decide)
  have d6 : G.dist x (f 6) = 2 := hM.dist 6 (by decide)
  have d10 : G.dist x (f 10) = 3 := hM.dist 10 (by decide)
  have dj : G.dist x (f j) = 3 := hM.dist_three (by omega) hj'
  have mprop : ∀ k < 21, 11 ≤ k → 0 < manc k ∧ manc k < 4 ∧ mpar (manc k) = 0 ∧
      4 ≤ mpar k ∧ mpar k < 10 ∧ mpar (mpar k) = manc k := by decide
  obtain ⟨ha0, ha4, hpa, hp4, hp10, hpp⟩ := mprop j hj' hj
  have daj : G.dist x (f (manc j)) = 1 := hM.dist_anc hj hj'
  have dpj : G.dist x (f (mpar j)) = 2 := hM.dist_par hj hj'
  have ax1 : G.Adj x (f 1) := by
    have h1 := hM.adj 1 (by decide) (by decide); change G.Adj (f 0) (f 1) at h1; rwa [hM.root] at h1
  have ax2 : G.Adj x (f 2) := by
    have h2 := hM.adj 2 (by decide) (by decide); change G.Adj (f 0) (f 2) at h2; rwa [hM.root] at h2
  have a14 : G.Adj (f 1) (f 4) := hM.adj 4 (by decide) (by decide)
  have a26 : G.Adj (f 2) (f 6) := hM.adj 6 (by decide) (by decide)
  have a410 : G.Adj (f 4) (f 10) := hM.adj 10 (by decide) (by decide)
  have a610 : G.Adj (f 6) (f 10) := hM.adj₂
  have axa : G.Adj x (f (manc j)) := by
    have := hM.adj (manc j) ha0 (by omega); rwa [hpa, hM.root] at this
  have aap : G.Adj (f (manc j)) (f (mpar j)) := hM.adj_anc hj hj'
  have apj : G.Adj (f (mpar j)) (f j) := hM.adj j (by omega) hj'
  have nj10 : f 10 ≠ f j := fun e => by have := hM.inj 10 (by decide) j hj' e; omega
  by_cases ha1 : manc j = 1
  · have np : f 6 ≠ f (mpar j) := fun e => by
      have := hM.inj 6 (by decide) _ (by omega) e; rw [← this] at hpp; simp [mpar] at hpp; omega
    have na : f 2 ≠ f (manc j) := fun e => by have := hM.inj 2 (by decide) _ (by omega) e; omega
    exact no8 (hasCycleOfLength_eight ax2 a26 a610 a10.symm aj apj.symm aap.symm axa.symm
      (by nodup_by neq_at (G.dist x)))
  · have np : f 4 ≠ f (mpar j) := fun e => by
      have := hM.inj 4 (by decide) _ (by omega) e; rw [← this] at hpp; simp [mpar] at hpp; omega
    have na : f 1 ≠ f (manc j) := fun e => by have := hM.inj 1 (by decide) _ (by omega) e; omega
    exact no8 (hasCycleOfLength_eight ax1 a14 a410 a10.symm aj apj.symm aap.symm axa.symm
      (by nodup_by neq_at (G.dist x)))

omit [Fintype V] [DecidableRel G.Adj] in
/-- Any two distinct layer-three parents of a rim fold in `IsMTree` are ordinary (`11 ≤ i, j < 21`),
lie in one branch, and have distinct layer-two parents. -/
theorem mfold_labels {x : V} {f : ℕ → V} (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) (hM : IsMTree G x f) {r : V} (dr : G.dist x r = 4)
    {i j : ℕ} (hi : 10 ≤ i) (hi' : i < 21) (hj : 10 ≤ j) (hj' : j < 21) (hij : i ≠ j)
    (ai : G.Adj r (f i)) (aj : G.Adj r (f j)) :
    11 ≤ i ∧ 11 ≤ j ∧ manc i = manc j ∧ mpar i ≠ mpar j := by
  have hi11 : 11 ≤ i := by
    by_contra hlt; have hi10 : i = 10 := by omega
    subst hi10; exact mfold_ne_ten no8 hM dr (by omega) hj' ai aj
  have hj11 : 11 ≤ j := by
    by_contra hlt; have hj10 : j = 10 := by omega
    subst hj10; exact mfold_ne_ten no8 hM dr hi11 hi' aj ai
  have mprop : ∀ k < 21, 11 ≤ k → 0 < manc k ∧ manc k < 4 ∧ mpar (manc k) = 0 ∧
      4 ≤ mpar k ∧ mpar k < 10 ∧ mpar (mpar k) = manc k := by decide
  obtain ⟨hi0, hi4, hpai, hpi4, hpi10, _⟩ := mprop i hi' hi11
  obtain ⟨hj0, hj4, hpaj, hpj4, hpj10, _⟩ := mprop j hj' hj11
  have di : G.dist x (f i) = 3 := hM.dist_three hi hi'
  have dj : G.dist x (f j) = 3 := hM.dist_three hj hj'
  have dpi : G.dist x (f (mpar i)) = 2 := hM.dist_par hi11 hi'
  have dpj : G.dist x (f (mpar j)) = 2 := hM.dist_par hj11 hj'
  have dai : G.dist x (f (manc i)) = 1 := hM.dist_anc hi11 hi'
  have daj : G.dist x (f (manc j)) = 1 := hM.dist_anc hj11 hj'
  have api : G.Adj (f (mpar i)) (f i) := hM.adj i (by omega) hi'
  have apj : G.Adj (f (mpar j)) (f j) := hM.adj j (by omega) hj'
  have nij : f i ≠ f j := fun e => hij (hM.inj i hi' j hj' e)
  have hpne : mpar i ≠ mpar j := by
    intro hp; rw [← hp] at apj
    exact no4 (hasCycleOfLength_four ai api.symm apj aj.symm
      (ne_of_apply_ne (G.dist x) (by omega)) nij)
  have hanc : manc i = manc j := by
    by_contra ha
    have axai : G.Adj x (f (manc i)) := by
      have := hM.adj (manc i) hi0 (by omega); rwa [hpai, hM.root] at this
    have axaj : G.Adj x (f (manc j)) := by
      have := hM.adj (manc j) hj0 (by omega); rwa [hpaj, hM.root] at this
    have aapi : G.Adj (f (manc i)) (f (mpar i)) := hM.adj_anc hi11 hi'
    have aapj : G.Adj (f (manc j)) (f (mpar j)) := hM.adj_anc hj11 hj'
    have npp : f (mpar i) ≠ f (mpar j) :=
      fun e => hpne (hM.inj _ (by omega) _ (by omega) e)
    have naa : f (manc i) ≠ f (manc j) :=
      fun e => ha (hM.inj _ (by omega) _ (by omega) e)
    have dx : G.dist x x = 0 := SimpleGraph.dist_self
    exact no8 (hasCycleOfLength_eight axai aapi api ai.symm aj apj.symm aapj.symm axaj.symm
      (by nodup_by neq_at (G.dist x)))
  exact ⟨hi11, hj11, hanc, hpne⟩

/-- Every rim vertex in a merged tree has at most two layer-three parents. -/
theorem nbrAt_le_two_of_mtree {x : V} {f : ℕ → V} (hc : G.Connected) (hM : IsMTree G x f)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8)
    {r : V} (hr : G.dist x r = 4) : nbrAt G x r 3 ≤ 2 := by
  by_contra hgt
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, d₁, d₂, d₃, a₁, a₂, a₃⟩ :=
    exists_three_nbrAt (by omega : 3 ≤ nbrAt G x r 3)
  obtain ⟨i₁, hi₁, hi₁', rfl⟩ := hM.cover₃ hc d₁
  obtain ⟨i₂, hi₂, hi₂', rfl⟩ := hM.cover₃ hc d₂
  obtain ⟨i₃, hi₃, hi₃', rfl⟩ := hM.cover₃ hc d₃
  have n12 : i₁ ≠ i₂ := fun e => h12 (congrArg f e)
  have n13 : i₁ ≠ i₃ := fun e => h13 (congrArg f e)
  have n23 : i₂ ≠ i₃ := fun e => h23 (congrArg f e)
  have f12 := mfold_labels no4 no8 hM hr hi₁ hi₁' hi₂ hi₂' n12 a₁ a₂
  have f13 := mfold_labels no4 no8 hM hr hi₁ hi₁' hi₃ hi₃' n13 a₁ a₃
  have f23 := mfold_labels no4 no8 hM hr hi₂ hi₂' hi₃ hi₃' n23 a₂ a₃
  have hfin : ∀ a ∈ List.range 21, ∀ b ∈ List.range 21, ∀ c ∈ List.range 21,
      11 ≤ a → 11 ≤ b → 11 ≤ c →
      manc a = manc b → manc a = manc c →
      mpar a ≠ mpar b → mpar a ≠ mpar c → mpar b ≠ mpar c → False := by decide +kernel
  exact hfin i₁ (List.mem_range.mpr hi₁') i₂ (List.mem_range.mpr hi₂') i₃ (List.mem_range.mpr hi₃')
    f12.1 f12.2.1 f13.2.1 f12.2.2.1 f13.2.2.1 f12.2.2.2 f13.2.2.2 f23.2.2.2

omit [Fintype V] [DecidableRel G.Adj] in
/-- Two distinct rim fold vertices in `IsMTree` cannot share the same pair of layer-three parents. -/
theorem mfold_pair_ne {x : V} {f : ℕ → V} (hM : IsMTree G x f) (no4 : ¬HasCycleOfLength G 4)
    {r₁ r₂ : V} (hr : r₁ ≠ r₂) {u v : ℕ} (hu : u < 21) (hv : v < 21) (huv : u ≠ v)
    (a₁ : G.Adj r₁ (f u)) (a₂ : G.Adj r₁ (f v)) (b₁ : G.Adj r₂ (f u)) (b₂ : G.Adj r₂ (f v)) :
    False :=
  no4 (hasCycleOfLength_four a₁ b₁.symm b₂ a₂.symm hr fun e => huv (hM.inj u hu v hv e))

/-! ### Generic horizontal-edge and rim-fold extraction -/

private theorem sum_pairDeg_eq_tree {es : List (ℕ × ℕ)}
    (hvalid : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) :
    ∑ l ∈ TreeChart.parents.toFinset, pairDeg es l = 2 * es.length := by
  have hpnd : TreeChart.parents.Nodup := List.nodup_range.map (fun _ _ h => by omega)
  rw [List.sum_toFinset _ hpnd]
  induction es with
  | nil => decide
  | cons e rest ih =>
    have he := hvalid e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, 10 ≤ e'.1 ∧ e'.1 < e'.2 ∧ e'.2 < 22 :=
      fun e' he' => hvalid e' (List.mem_cons_of_mem e he')
    have hstep : ∀ l, pairDeg (e :: rest) l =
        (if e.1 = l ∨ e.2 = l then 1 else 0) + pairDeg rest l := by
      intro l; simp only [pairDeg, List.filter_cons]
      by_cases h : e.1 = l ∨ e.2 = l <;> simp [h, Nat.add_comm]
    have hsplit : ∀ xs : List ℕ, (xs.map (pairDeg (e :: rest))).sum =
        (xs.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum +
        (xs.map (pairDeg rest)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ihx => simp [hstep x, ihx]; omega
    rw [hsplit TreeChart.parents, ih hrest]
    have htwo : (TreeChart.parents.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum = 2 := by
      have hcount : ∀ a ∈ TreeChart.parents, ∀ b ∈ TreeChart.parents, a < b →
          (TreeChart.parents.map fun l => if a = l ∨ b = l then 1 else 0).sum = 2 := by decide +kernel
      exact hcount e.1 (TreeChart.mem_parents_iff.mpr ⟨he.1, by omega⟩)
        e.2 (TreeChart.mem_parents_iff.mpr ⟨by omega, he.2.2⟩) he.2.1
    rw [htwo]; simp [Nat.mul_add]; omega

private theorem sum_pairDeg_eq_mtree {es : List (ℕ × ℕ)}
    (hvalid : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21) :
    ∑ l ∈ mparents.toFinset, pairDeg es l = 2 * es.length := by
  have hpnd : mparents.Nodup := List.nodup_range.map (fun _ _ h => by omega)
  rw [List.sum_toFinset _ hpnd]
  induction es with
  | nil => decide
  | cons e rest ih =>
    have he := hvalid e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, 10 ≤ e'.1 ∧ e'.1 < e'.2 ∧ e'.2 < 21 :=
      fun e' he' => hvalid e' (List.mem_cons_of_mem e he')
    have hstep : ∀ l, pairDeg (e :: rest) l =
        (if e.1 = l ∨ e.2 = l then 1 else 0) + pairDeg rest l := by
      intro l; simp only [pairDeg, List.filter_cons]
      by_cases h : e.1 = l ∨ e.2 = l <;> simp [h, Nat.add_comm]
    have hsplit : ∀ xs : List ℕ, (xs.map (pairDeg (e :: rest))).sum =
        (xs.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum +
        (xs.map (pairDeg rest)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ihx => simp [hstep x, ihx]; omega
    rw [hsplit mparents, ih hrest]
    have htwo : (mparents.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum = 2 := by
      have hcount : ∀ a ∈ mparents, ∀ b ∈ mparents, a < b →
          (mparents.map fun l => if a = l ∨ b = l then 1 else 0).sum = 2 := by decide +kernel
      exact hcount e.1 (MergedChart.mem_mparents_iff.mpr ⟨he.1, by omega⟩)
        e.2 (MergedChart.mem_mparents_iff.mpr ⟨by omega, he.2.2⟩) he.2.1
    rw [htwo]; simp [Nat.mul_add]; omega

/-- Extract the exact sorted list of all layer-three horizontal edges of `IsTree G x f`. -/
theorem horiz_extract_tree {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f) :
    ∃ hor : List (ℕ × ℕ), hor.Sublist allTreePairs ∧ hor.Nodup ∧
      2 * hor.length = horiz G x 3 ∧
      (∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ hor) := by
  classical
  let hor := allTreePairs.filter fun e => decide (G.Adj (f e.1) (f e.2))
  have hsub : hor.Sublist allTreePairs := List.filter_sublist
  have hnd : hor.Nodup := allTreePairs_nodup.filter _
  have hvalid : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f e.1) (f e.2) := by
    intro e he
    rw [List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨h1, h2, h3⟩ := mem_allTreePairs_iff.mp he.1
    exact ⟨h1, h2, h3, he.2⟩
  have hall : ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ hor := by
    intro a b ha hab hb hadj
    exact List.mem_filter.mpr ⟨mem_allTreePairs_iff.mpr ⟨ha, hab, hb⟩, decide_eq_true hadj⟩
  have hpt : ∀ l ∈ TreeChart.parents.toFinset, pairDeg hor l = nbrAt G x (f l) 3 := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := TreeChart.mem_parents_iff.mp (List.mem_toFinset.mp hl)
    let flt := hor.filter fun e => decide (e.1 = l ∨ e.2 = l)
    let E : Finset V := (flt.map fun e => if e.1 = l then f e.2 else f e.1).toFinset
    have hEcard : #E = pairDeg hor l := by
      unfold E flt pairDeg
      rw [List.toFinset_card_of_nodup]
      · exact List.length_map ..
      · refine (hnd.filter _).map_on ?_
        intro e₁ he₁ e₂ he₂ heq
        rw [List.mem_filter] at he₁ he₂
        have v1 := hvalid e₁ he₁.1; have v2 := hvalid e₂ he₂.1
        have h1 : e₁.1 = l ∨ e₁.2 = l := of_decide_eq_true he₁.2
        have h2 : e₂.1 = l ∨ e₂.2 = l := of_decide_eq_true he₂.2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Prod.ext (h1.trans h2.symm) (hT.inj _ v1.2.2.1 _ v2.2.2.1 heq)
        · have hn2 : e₂.1 ≠ l := by omega
          simp only [h1, hn2, ↓reduceIte] at heq
          have := hT.inj _ v1.2.2.1 _ (by omega) heq; omega
        · have hn1 : e₁.1 ≠ l := by omega
          simp only [hn1, h2, ↓reduceIte] at heq
          have := hT.inj _ (by omega) _ v2.2.2.1 heq; omega
        · have hn1 : e₁.1 ≠ l := by omega
          have hn2 : e₂.1 ≠ l := by omega
          simp only [hn1, hn2, ↓reduceIte] at heq
          exact Prod.ext (hT.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
    have hEeq : E = (layer G x 3).filter (G.Adj (f l)) := by
      ext w
      simp only [E, flt, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        mem_filter, mem_layer]
      constructor
      · rintro ⟨e, ⟨he, h1 | h1⟩, rfl⟩
        · have hv := hvalid e he
          simp only [h1, ↓reduceIte]
          exact ⟨(hT.dists_three (by omega) hv.2.2.1).1, h1 ▸ hv.2.2.2⟩
        · have hv := hvalid e he
          have hn : e.1 ≠ l := by omega
          simp only [hn, ↓reduceIte]
          exact ⟨(hT.dists_three hv.1 (by omega)).1, (h1 ▸ hv.2.2.2).symm⟩
      · rintro ⟨dw, hadj⟩
        obtain ⟨j, hj1, hj2, rfl⟩ := hT.cover₃ hc dw
        have hlj : l ≠ j := fun e => G.irrefl (e ▸ hadj)
        rcases lt_or_gt_of_ne hlj with hlt | hgt
        · exact ⟨(l, j), ⟨hall l j hl1 hlt hj2 hadj, Or.inl rfl⟩, by simp⟩
        · exact ⟨(j, l), ⟨hall j l hj1 hgt hl2 hadj.symm, Or.inr rfl⟩, by simp [Nat.ne_of_lt hgt]⟩
    rw [← hEcard, hEeq]; rfl
  have hsum : ∑ l ∈ TreeChart.parents.toFinset, nbrAt G x (f l) 3 = horiz G x 3 := by
    have himg : TreeChart.parents.toFinset.image f = layer G x 3 := by
      ext w; simp only [mem_image, List.mem_toFinset, TreeChart.mem_parents_iff, mem_layer]
      exact ⟨fun ⟨l, ⟨h1, h2⟩, he⟩ => he ▸ (hT.dists_three h1 h2).1, fun hw => by
        obtain ⟨l, h1, h2, rfl⟩ := hT.cover₃ hc hw; exact ⟨l, ⟨h1, h2⟩, rfl⟩⟩
    have hinj : Set.InjOn f (TreeChart.parents.toFinset : Set ℕ) := fun a ha b hb hab =>
      hT.inj a (TreeChart.mem_parents_iff.mp (List.mem_toFinset.mp ha)).2
        b (TreeChart.mem_parents_iff.mp (List.mem_toFinset.mp hb)).2 hab
    rw [← sum_image (f := fun v => nbrAt G x v 3) hinj, himg]; rfl
  have hlen : 2 * hor.length = horiz G x 3 := by
    rw [← hsum, ← sum_pairDeg_eq_tree (fun e he => ⟨(hvalid e he).1, (hvalid e he).2.1, (hvalid e he).2.2.1⟩)]
    exact sum_congr rfl hpt
  exact ⟨hor, hsub, hnd, hlen, hvalid, hall⟩

/-- Extract the exact sorted list of all layer-three horizontal edges of `IsMTree G x f`. -/
theorem horiz_extract_mtree {x : V} {f : ℕ → V} (hc : G.Connected) (hM : IsMTree G x f) :
    ∃ hor : List (ℕ × ℕ), hor.Sublist allMTreePairs ∧ hor.Nodup ∧
      2 * hor.length = horiz G x 3 ∧
      (∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21 ∧ G.Adj (f e.1) (f e.2)) ∧
      (∀ a b, 10 ≤ a → a < b → b < 21 → G.Adj (f a) (f b) → (a, b) ∈ hor) := by
  classical
  let hor := allMTreePairs.filter fun e => decide (G.Adj (f e.1) (f e.2))
  have hsub : hor.Sublist allMTreePairs := List.filter_sublist
  have hnd : hor.Nodup := allMTreePairs_nodup.filter _
  have hvalid : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21 ∧ G.Adj (f e.1) (f e.2) := by
    intro e he
    rw [List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨h1, h2, h3⟩ := mem_allMTreePairs_iff.mp he.1
    exact ⟨h1, h2, h3, he.2⟩
  have hall : ∀ a b, 10 ≤ a → a < b → b < 21 → G.Adj (f a) (f b) → (a, b) ∈ hor := by
    intro a b ha hab hb hadj
    exact List.mem_filter.mpr ⟨mem_allMTreePairs_iff.mpr ⟨ha, hab, hb⟩, decide_eq_true hadj⟩
  have hpt : ∀ l ∈ mparents.toFinset, pairDeg hor l = nbrAt G x (f l) 3 := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := MergedChart.mem_mparents_iff.mp (List.mem_toFinset.mp hl)
    let flt := hor.filter fun e => decide (e.1 = l ∨ e.2 = l)
    let E : Finset V := (flt.map fun e => if e.1 = l then f e.2 else f e.1).toFinset
    have hEcard : #E = pairDeg hor l := by
      unfold E flt pairDeg
      rw [List.toFinset_card_of_nodup]
      · exact List.length_map ..
      · refine (hnd.filter _).map_on ?_
        intro e₁ he₁ e₂ he₂ heq
        rw [List.mem_filter] at he₁ he₂
        have v1 := hvalid e₁ he₁.1; have v2 := hvalid e₂ he₂.1
        have h1 : e₁.1 = l ∨ e₁.2 = l := of_decide_eq_true he₁.2
        have h2 : e₂.1 = l ∨ e₂.2 = l := of_decide_eq_true he₂.2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Prod.ext (h1.trans h2.symm) (hM.inj _ v1.2.2.1 _ v2.2.2.1 heq)
        · have hn2 : e₂.1 ≠ l := by omega
          simp only [h1, hn2, ↓reduceIte] at heq
          have := hM.inj _ v1.2.2.1 _ (by omega) heq; omega
        · have hn1 : e₁.1 ≠ l := by omega
          simp only [hn1, h2, ↓reduceIte] at heq
          have := hM.inj _ (by omega) _ v2.2.2.1 heq; omega
        · have hn1 : e₁.1 ≠ l := by omega
          have hn2 : e₂.1 ≠ l := by omega
          simp only [hn1, hn2, ↓reduceIte] at heq
          exact Prod.ext (hM.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
    have hEeq : E = (layer G x 3).filter (G.Adj (f l)) := by
      ext w
      simp only [E, flt, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
        mem_filter, mem_layer]
      constructor
      · rintro ⟨e, ⟨he, h1 | h1⟩, rfl⟩
        · have hv := hvalid e he
          simp only [h1, ↓reduceIte]
          exact ⟨hM.dist_three (by omega) hv.2.2.1, h1 ▸ hv.2.2.2⟩
        · have hv := hvalid e he
          have hn : e.1 ≠ l := by omega
          simp only [hn, ↓reduceIte]
          exact ⟨hM.dist_three hv.1 (by omega), (h1 ▸ hv.2.2.2).symm⟩
      · rintro ⟨dw, hadj⟩
        obtain ⟨j, hj1, hj2, rfl⟩ := hM.cover₃ hc dw
        have hlj : l ≠ j := fun e => G.irrefl (e ▸ hadj)
        rcases lt_or_gt_of_ne hlj with hlt | hgt
        · exact ⟨(l, j), ⟨hall l j hl1 hlt hj2 hadj, Or.inl rfl⟩, by simp⟩
        · exact ⟨(j, l), ⟨hall j l hj1 hgt hl2 hadj.symm, Or.inr rfl⟩, by simp [Nat.ne_of_lt hgt]⟩
    rw [← hEcard, hEeq]; rfl
  have hsum : ∑ l ∈ mparents.toFinset, nbrAt G x (f l) 3 = horiz G x 3 := by
    have himg : mparents.toFinset.image f = layer G x 3 := by
      ext w; simp only [mem_image, List.mem_toFinset, MergedChart.mem_mparents_iff, mem_layer]
      exact ⟨fun ⟨l, ⟨h1, h2⟩, he⟩ => he ▸ hM.dist_three h1 h2, fun hw => by
        obtain ⟨l, h1, h2, rfl⟩ := hM.cover₃ hc hw; exact ⟨l, ⟨h1, h2⟩, rfl⟩⟩
    have hinj : Set.InjOn f (mparents.toFinset : Set ℕ) := fun a ha b hb hab =>
      hM.inj a (MergedChart.mem_mparents_iff.mp (List.mem_toFinset.mp ha)).2
        b (MergedChart.mem_mparents_iff.mp (List.mem_toFinset.mp hb)).2 hab
    rw [← sum_image (f := fun v => nbrAt G x v 3) hinj, himg]; rfl
  have hlen : 2 * hor.length = horiz G x 3 := by
    rw [← hsum, ← sum_pairDeg_eq_mtree (fun e he => ⟨(hvalid e he).1, (hvalid e he).2.1, (hvalid e he).2.2.1⟩)]
    exact sum_congr rfl hpt
  exact ⟨hor, hsub, hnd, hlen, hvalid, hall⟩

/-- Extract the exact sorted list of all rim-fold vertices and their parent pairs in `IsTree G x f`. -/
theorem fold_extract_tree {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) :
    ∃ rlist : List (V × ℕ × ℕ),
      (rlist.map Prod.snd).Sublist validFolds ∧
      (rlist.map Prod.fst).Nodup ∧
      rlist.length = surplus G x 4 ∧
      (∀ t ∈ rlist, G.dist x t.1 = 4 ∧ t.2 ∈ validFolds ∧
        10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧ anc t.2.1 = anc t.2.2 ∧
        G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) ∧
      (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst) := by
  classical
  let foldPairs := validFolds.filter fun e =>
    decide (∃ r : V, G.dist x r = 4 ∧ G.Adj r (f e.1) ∧ G.Adj r (f e.2))
  have hpick : ∀ e : ℕ × ℕ, ∃ r : V,
      e ∈ foldPairs → G.dist x r = 4 ∧ G.Adj r (f e.1) ∧ G.Adj r (f e.2) := by
    intro e
    by_cases he : e ∈ foldPairs
    · obtain ⟨-, hex⟩ := List.mem_filter.mp he
      obtain ⟨r, hr⟩ := of_decide_eq_true hex
      exact ⟨r, fun _ => hr⟩
    · exact ⟨x, fun h => (he h).elim⟩
  choose r_of hr_of using hpick
  let rlist : List (V × ℕ × ℕ) := foldPairs.map fun e => (r_of e, e)
  have hsnd : rlist.map Prod.snd = foldPairs := by simp [rlist, Function.comp_def]
  have hsub : (rlist.map Prod.snd).Sublist validFolds := hsnd ▸ List.filter_sublist
  have hfp_nd : foldPairs.Nodup := validFolds_nodup.filter _
  have hfst_nd : (rlist.map Prod.fst).Nodup := by
    simp only [rlist, List.map_map, Function.comp_def]
    refine hfp_nd.map_on ?_
    intro e₁ he₁ e₂ he₂ heq
    have v1 := validFolds_spec (List.mem_filter.mp he₁).1
    have v2 := validFolds_spec (List.mem_filter.mp he₂).1
    have h1 := hr_of e₁ he₁
    have h2 := hr_of e₂ he₂
    rw [← heq] at h2
    have hle := nbrAt_le_two_of_tree hc hT no4 no8 h1.1
    have hmem : ∀ l, 10 ≤ l → l < 22 → G.Adj (r_of e₁) (f l) → l = e₁.1 ∨ l = e₁.2 := by
      intro l hl hl' hal
      by_contra hne; rw [not_or] at hne
      have h3 := three_le_nbrAt (hT.dists_three v1.1 (by omega)).1
        (hT.dists_three (by omega) v1.2.2.1).1 (hT.dists_three hl hl').1
        h1.2.1 h1.2.2 hal
        (fun e => by have := hT.inj _ (by omega) _ v1.2.2.1 e; omega)
        (fun e => hne.1 (hT.inj _ (by omega) _ hl' e).symm)
        (fun e => hne.2 (hT.inj _ v1.2.2.1 _ hl' e).symm)
      omega
    have m1 := hmem e₂.1 v2.1 (by omega) h2.2.1
    have m2 := hmem e₂.2 (by omega) v2.2.2.1 h2.2.2
    exact Prod.ext (by omega) (by omega)
  have hr_valid : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ t.2 ∈ validFolds ∧
      10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧ anc t.2.1 = anc t.2.2 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hv := validFolds_spec (List.mem_filter.mp he).1
    have hr := hr_of e he
    exact ⟨hr.1, (List.mem_filter.mp he).1, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hr.2.1, hr.2.2⟩
  have hr_all : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst := by
    intro r dr hnr
    obtain ⟨p₁, p₂, hp12, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt hnr
    obtain ⟨u, hu, hu', rfl⟩ := hT.cover₃ hc dp₁
    obtain ⟨v, hv, hv', rfl⟩ := hT.cover₃ hc dp₂
    have huv : u ≠ v := fun e => hp12 (congrArg f e)
    obtain ⟨hanc, hpar⟩ := fold_parents_of_tree hT no4 no8 dr hu hu' hv hv' huv a₁ a₂
    obtain ⟨e, he_vf, hau, hav⟩ : ∃ e ∈ validFolds, G.Adj r (f e.1) ∧ G.Adj r (f e.2) := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨(u, v), mem_validFolds_of hu hlt hv' hanc hpar, a₁, a₂⟩
      · exact ⟨(v, u), mem_validFolds_of hv hgt hu' hanc.symm hpar.symm, a₂, a₁⟩
    have he_fp : e ∈ foldPairs :=
      List.mem_filter.mpr ⟨he_vf, decide_eq_true ⟨r, dr, hau, hav⟩⟩
    have hr_eq : r_of e = r := by
      by_contra hne
      have hv := validFolds_spec he_vf
      have hre := hr_of e he_fp
      exact fold_pair_ne hT no4 hne (by omega) hv.2.2.1 (by omega) hre.2.1 hre.2.2 hau hav
    simp only [rlist, List.map_map, Function.comp_def]
    exact List.mem_map.mpr ⟨e, he_fp, hr_eq⟩
  let F : Finset V := (layer G x 4).filter fun r => 2 ≤ nbrAt G x r 3
  have hF_eq : surplus G x 4 = #F := by
    unfold surplus
    have : ∀ r ∈ layer G x 4, nbrAt G x r 3 - 1 = if 2 ≤ nbrAt G x r 3 then 1 else 0 := by
      intro r hr
      have hle := nbrAt_le_two_of_tree hc hT no4 no8 (mem_layer.mp hr)
      split_ifs <;> omega
    rw [sum_congr rfl this, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
  have hset_eq : (rlist.map Prod.fst).toFinset = F := by
    ext r
    simp only [List.mem_toFinset, F, mem_filter, mem_layer]
    constructor
    · intro hm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      have hv := hr_valid t ht
      refine ⟨hv.1, two_le_nbrAt (hT.dists_three hv.2.2.1 (by omega)).1
        (hT.dists_three (by omega) hv.2.2.2.2.1).1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2
        (fun e => by have := hT.inj _ (by omega) _ hv.2.2.2.2.1 e; omega)⟩
    · exact fun ⟨dr, hnr⟩ => hr_all r dr hnr
  have hlen : rlist.length = surplus G x 4 := by
    calc rlist.length = (rlist.map Prod.fst).length := (List.length_map ..).symm
      _ = #(rlist.map Prod.fst).toFinset := (List.toFinset_card_of_nodup hfst_nd).symm
      _ = #F := by rw [hset_eq]
      _ = surplus G x 4 := hF_eq.symm
  exact ⟨rlist, hsub, hfst_nd, hlen, hr_valid, hr_all⟩

/-- Extract the exact sorted list of all rim-fold vertices and their parent pairs in `IsMTree G x f`. -/
theorem fold_extract_mtree {x : V} {f : ℕ → V} (hc : G.Connected) (hM : IsMTree G x f)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8) :
    ∃ rlist : List (V × ℕ × ℕ),
      (rlist.map Prod.snd).Sublist validMFolds ∧
      (rlist.map Prod.fst).Nodup ∧
      rlist.length = surplus G x 4 ∧
      (∀ t ∈ rlist, G.dist x t.1 = 4 ∧ t.2 ∈ validMFolds ∧
        11 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 21 ∧
        G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) ∧
      (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst) := by
  classical
  let foldPairs := validMFolds.filter fun e =>
    decide (∃ r : V, G.dist x r = 4 ∧ G.Adj r (f e.1) ∧ G.Adj r (f e.2))
  have hpick : ∀ e : ℕ × ℕ, ∃ r : V,
      e ∈ foldPairs → G.dist x r = 4 ∧ G.Adj r (f e.1) ∧ G.Adj r (f e.2) := by
    intro e
    by_cases he : e ∈ foldPairs
    · obtain ⟨-, hex⟩ := List.mem_filter.mp he
      obtain ⟨r, hr⟩ := of_decide_eq_true hex
      exact ⟨r, fun _ => hr⟩
    · exact ⟨x, fun h => (he h).elim⟩
  choose r_of hr_of using hpick
  let rlist : List (V × ℕ × ℕ) := foldPairs.map fun e => (r_of e, e)
  have hsnd : rlist.map Prod.snd = foldPairs := by simp [rlist, Function.comp_def]
  have hsub : (rlist.map Prod.snd).Sublist validMFolds := hsnd ▸ List.filter_sublist
  have hfp_nd : foldPairs.Nodup := validMFolds_nodup.filter _
  have hfst_nd : (rlist.map Prod.fst).Nodup := by
    simp only [rlist, List.map_map, Function.comp_def]
    refine hfp_nd.map_on ?_
    intro e₁ he₁ e₂ he₂ heq
    have v1 := validMFolds_spec (List.mem_filter.mp he₁).1
    have v2 := validMFolds_spec (List.mem_filter.mp he₂).1
    have h1 := hr_of e₁ he₁
    have h2 := hr_of e₂ he₂
    rw [← heq] at h2
    have hle := nbrAt_le_two_of_mtree hc hM no4 no8 h1.1
    have hmem : ∀ l, 10 ≤ l → l < 21 → G.Adj (r_of e₁) (f l) → l = e₁.1 ∨ l = e₁.2 := by
      intro l hl hl' hal
      by_contra hne; rw [not_or] at hne
      have h3 := three_le_nbrAt (hM.dist_three (by omega) (by omega))
        (hM.dist_three (by omega) v1.2.2.1) (hM.dist_three hl hl')
        h1.2.1 h1.2.2 hal
        (fun e => by have := hM.inj _ (by omega) _ v1.2.2.1 e; omega)
        (fun e => hne.1 (hM.inj _ (by omega) _ hl' e).symm)
        (fun e => hne.2 (hM.inj _ v1.2.2.1 _ hl' e).symm)
      omega
    have m1 := hmem e₂.1 (by omega) (by omega) h2.2.1
    have m2 := hmem e₂.2 (by omega) v2.2.2.1 h2.2.2
    exact Prod.ext (by omega) (by omega)
  have hr_valid : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ t.2 ∈ validMFolds ∧
      11 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 21 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2) := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hv := validMFolds_spec (List.mem_filter.mp he).1
    have hr := hr_of e he
    exact ⟨hr.1, (List.mem_filter.mp he).1, hv.1, hv.2.1, hv.2.2.1, hr.2.1, hr.2.2⟩
  have hr_all : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst := by
    intro r dr hnr
    obtain ⟨p₁, p₂, hp12, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt hnr
    obtain ⟨u, hu, hu', rfl⟩ := hM.cover₃ hc dp₁
    obtain ⟨v, hv, hv', rfl⟩ := hM.cover₃ hc dp₂
    have huv : u ≠ v := fun e => hp12 (congrArg f e)
    obtain ⟨hu11, hv11, hanc, hpar⟩ := mfold_labels no4 no8 hM dr hu hu' hv hv' huv a₁ a₂
    obtain ⟨e, he_vf, hau, hav⟩ : ∃ e ∈ validMFolds, G.Adj r (f e.1) ∧ G.Adj r (f e.2) := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨(u, v), mem_validMFolds_of hu11 hlt hv' hanc hpar, a₁, a₂⟩
      · exact ⟨(v, u), mem_validMFolds_of hv11 hgt hu' hanc.symm hpar.symm, a₂, a₁⟩
    have he_fp : e ∈ foldPairs :=
      List.mem_filter.mpr ⟨he_vf, decide_eq_true ⟨r, dr, hau, hav⟩⟩
    have hr_eq : r_of e = r := by
      by_contra hne
      have hv := validMFolds_spec he_vf
      have hre := hr_of e he_fp
      exact mfold_pair_ne hM no4 hne (by omega) hv.2.2.1 (by omega) hre.2.1 hre.2.2 hau hav
    simp only [rlist, List.map_map, Function.comp_def]
    exact List.mem_map.mpr ⟨e, he_fp, hr_eq⟩
  let F : Finset V := (layer G x 4).filter fun r => 2 ≤ nbrAt G x r 3
  have hF_eq : surplus G x 4 = #F := by
    unfold surplus
    have : ∀ r ∈ layer G x 4, nbrAt G x r 3 - 1 = if 2 ≤ nbrAt G x r 3 then 1 else 0 := by
      intro r hr
      have hle := nbrAt_le_two_of_mtree hc hM no4 no8 (mem_layer.mp hr)
      split_ifs <;> omega
    rw [sum_congr rfl this, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
  have hset_eq : (rlist.map Prod.fst).toFinset = F := by
    ext r
    simp only [List.mem_toFinset, F, mem_filter, mem_layer]
    constructor
    · intro hm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      have hv := hr_valid t ht
      refine ⟨hv.1, two_le_nbrAt (hM.dist_three (by omega) (by omega))
        (hM.dist_three (by omega) hv.2.2.2.2.1) hv.2.2.2.2.2.1 hv.2.2.2.2.2.2
        (fun e => by have := hM.inj _ (by omega) _ hv.2.2.2.2.1 e; omega)⟩
    · exact fun ⟨dr, hnr⟩ => hr_all r dr hnr
  have hlen : rlist.length = surplus G x 4 := by
    calc rlist.length = (rlist.map Prod.fst).length := (List.length_map ..).symm
      _ = #(rlist.map Prod.fst).toFinset := (List.toFinset_card_of_nodup hfst_nd).symm
      _ = #F := by rw [hset_eq]
      _ = surplus G x 4 := hF_eq.symm
  exact ⟨rlist, hsub, hfst_nd, hlen, hr_valid, hr_all⟩

/-! ### Degree-capacity feasibility and automorphism transfer -/

/-- Feasibility `isFeas near hor (rlist.map Prod.snd) = true` directly from vertex degrees in a
rooted tree. -/
theorem isFeas_of_tree {x : V} {f : ℕ → V} (hT : IsTree G x f)
    {near hor : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hdeg : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf near l)
    (hhor_nd : hor.Nodup)
    (hhor_v : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ G.Adj (f e.1) (f e.2))
    (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) :
    isFeas near hor (rlist.map Prod.snd) = true := by
  have : DecidableEq V := Classical.decEq V
  unfold isFeas
  rw [List.all_eq_true]
  intro l hl
  obtain ⟨hl1, hl2⟩ := TreeChart.mem_parents_iff.mp hl
  rw [decide_eq_true_eq]
  let HorN : Finset V :=
    ((hor.filter fun e => decide (e.1 = l ∨ e.2 = l)).map
      fun e => if e.1 = l then f e.2 else f e.1).toFinset
  let FoldN : Finset V :=
    ((rlist.filter fun t => decide (t.2.1 = l ∨ t.2.2 = l)).map Prod.fst).toFinset
  have hHor_card : #HorN = pairDeg hor l := by
    unfold HorN pairDeg
    rw [List.toFinset_card_of_nodup]
    · exact List.length_map ..
    · refine (hhor_nd.filter _).map_on ?_
      intro e₁ he₁ e₂ he₂ heq
      rw [List.mem_filter] at he₁ he₂
      have v1 := hhor_v e₁ he₁.1; have v2 := hhor_v e₂ he₂.1
      have h1 : e₁.1 = l ∨ e₁.2 = l := of_decide_eq_true he₁.2
      have h2 : e₂.1 = l ∨ e₂.2 = l := of_decide_eq_true he₂.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq
        exact Prod.ext (h1.trans h2.symm) (hT.inj _ v1.2.2.1 _ v2.2.2.1 heq)
      · have hn2 : e₂.1 ≠ l := by omega
        simp only [h1, hn2, ↓reduceIte] at heq
        have := hT.inj _ v1.2.2.1 _ (by omega) heq; omega
      · have hn1 : e₁.1 ≠ l := by omega
        simp only [hn1, h2, ↓reduceIte] at heq
        have := hT.inj _ (by omega) _ v2.2.2.1 heq; omega
      · have hn1 : e₁.1 ≠ l := by omega
        have hn2 : e₂.1 ≠ l := by omega
        simp only [hn1, hn2, ↓reduceIte] at heq
        exact Prod.ext (hT.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
  have hFold_card : #FoldN = pairDeg (rlist.map Prod.snd) l := by
    unfold FoldN pairDeg
    have hnd : ((rlist.filter fun t => decide (t.2.1 = l ∨ t.2.2 = l)).map Prod.fst).Nodup :=
      hr_nd.sublist (List.filter_sublist.map Prod.fst)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.filter_map]
    simp [Function.comp_def]
  have hHor_sub : ∀ w ∈ HorN, G.Adj (f l) w ∧ G.dist x w = 3 := by
    intro w hw
    simp only [HorN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
    obtain ⟨e, ⟨he, h1 | h1⟩, rfl⟩ := hw
    · have hv := hhor_v e he
      simp only [h1, ↓reduceIte]
      exact ⟨h1 ▸ hv.2.2.2, (hT.dists_three (by omega) hv.2.2.1).1⟩
    · have hv := hhor_v e he
      have hn : e.1 ≠ l := by omega
      simp only [hn, ↓reduceIte]
      exact ⟨(h1 ▸ hv.2.2.2).symm, (hT.dists_three hv.1 (by omega)).1⟩
  have hFold_sub : ∀ w ∈ FoldN, G.Adj (f l) w ∧ G.dist x w = 4 := by
    intro w hw
    simp only [FoldN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
    obtain ⟨t, ⟨ht, h1 | h1⟩, rfl⟩ := hw
    · have hv := hr_v t ht; exact ⟨h1 ▸ hv.2.2.2.2.1.symm, hv.1⟩
    · have hv := hr_v t ht; exact ⟨h1 ▸ hv.2.2.2.2.2.symm, hv.1⟩
  have hdp : G.dist x (f (par l)) = 2 := (hT.dists_three hl1 hl2).2.1
  have hsub : ({f (par l)} ∪ HorN) ∪ FoldN ⊆ G.neighborFinset (f l) := by
    intro w hw
    simp only [mem_union, mem_singleton, mem_neighborFinset] at hw ⊢
    rcases hw with (rfl | hw) | hw
    · exact (hT.adj l (by omega) hl2).symm
    · exact (hHor_sub w hw).1
    · exact (hFold_sub w hw).1
  have hd1 : Disjoint ({f (par l)} : Finset V) HorN := by
    rw [disjoint_singleton_left]; intro hm; have := (hHor_sub _ hm).2; omega
  have hd2 : Disjoint ({f (par l)} ∪ HorN) FoldN := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    have h4 := (hFold_sub w hw2).2
    rcases mem_union.mp hw1 with hw1 | hw1
    · rw [mem_singleton.mp hw1] at h4; omega
    · have := (hHor_sub w hw1).2; omega
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton, hHor_card, hFold_card,
    card_neighborFinset_eq_degree, hdeg l hl1 hl2] at hcard
  omega

/-- Feasibility `mIsFeas near hor (rlist.map Prod.snd) = true` from vertex degrees in `IsMTree`. -/
theorem mIsFeas_of_mtree {x : V} {f : ℕ → V} (hM : IsMTree G x f)
    {near hor : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hdeg : ∀ l, 10 ≤ l → l < 21 → G.degree (f l) = 3 + excessOf near l)
    (hhor_nd : hor.Nodup)
    (hhor_v : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21 ∧ G.Adj (f e.1) (f e.2))
    (hr_nd : (rlist.map Prod.fst).Nodup)
    (hr_v : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 11 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 21 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2)) :
    mIsFeas near hor (rlist.map Prod.snd) = true := by
  have : DecidableEq V := Classical.decEq V
  unfold mIsFeas
  rw [List.all_eq_true]
  intro l hl
  obtain ⟨hl1, hl2⟩ := MergedChart.mem_mparents_iff.mp hl
  rw [decide_eq_true_eq]
  let ParS : Finset V := if l = 10 then {f 4, f 6} else {f (mpar l)}
  let HorN : Finset V :=
    ((hor.filter fun e => decide (e.1 = l ∨ e.2 = l)).map
      fun e => if e.1 = l then f e.2 else f e.1).toFinset
  let FoldN : Finset V :=
    ((rlist.filter fun t => decide (t.2.1 = l ∨ t.2.2 = l)).map Prod.fst).toFinset
  have hPar_card : #ParS = if l = 10 then 2 else 1 := by
    unfold ParS; split_ifs
    · exact card_pair (hM.ne (by decide) (by decide) (by decide))
    · exact card_singleton _
  have hPar_sub : ∀ w ∈ ParS, G.Adj (f l) w ∧ G.dist x w = 2 := by
    intro w hw
    unfold ParS at hw
    split_ifs at hw with h10
    · subst h10; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨(hM.adj 10 (by decide) (by decide)).symm, hM.dist 4 (by decide)⟩
      · exact ⟨hM.adj₂.symm, hM.dist 6 (by decide)⟩
    · rw [mem_singleton] at hw; subst hw
      exact ⟨(hM.adj l (by omega) hl2).symm, hM.dist_par (by omega) hl2⟩
  have hHor_card : #HorN = pairDeg hor l := by
    unfold HorN pairDeg
    rw [List.toFinset_card_of_nodup]
    · exact List.length_map ..
    · refine (hhor_nd.filter _).map_on ?_
      intro e₁ he₁ e₂ he₂ heq
      rw [List.mem_filter] at he₁ he₂
      have v1 := hhor_v e₁ he₁.1; have v2 := hhor_v e₂ he₂.1
      have h1 : e₁.1 = l ∨ e₁.2 = l := of_decide_eq_true he₁.2
      have h2 : e₂.1 = l ∨ e₂.2 = l := of_decide_eq_true he₂.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq
        exact Prod.ext (h1.trans h2.symm) (hM.inj _ v1.2.2.1 _ v2.2.2.1 heq)
      · have hn2 : e₂.1 ≠ l := by omega
        simp only [h1, hn2, ↓reduceIte] at heq
        have := hM.inj _ v1.2.2.1 _ (by omega) heq; omega
      · have hn1 : e₁.1 ≠ l := by omega
        simp only [hn1, h2, ↓reduceIte] at heq
        have := hM.inj _ (by omega) _ v2.2.2.1 heq; omega
      · have hn1 : e₁.1 ≠ l := by omega
        have hn2 : e₂.1 ≠ l := by omega
        simp only [hn1, hn2, ↓reduceIte] at heq
        exact Prod.ext (hM.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
  have hFold_card : #FoldN = pairDeg (rlist.map Prod.snd) l := by
    unfold FoldN pairDeg
    have hnd : ((rlist.filter fun t => decide (t.2.1 = l ∨ t.2.2 = l)).map Prod.fst).Nodup :=
      hr_nd.sublist (List.filter_sublist.map Prod.fst)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.filter_map]
    simp [Function.comp_def]
  have hHor_sub : ∀ w ∈ HorN, G.Adj (f l) w ∧ G.dist x w = 3 := by
    intro w hw
    simp only [HorN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
    obtain ⟨e, ⟨he, h1 | h1⟩, rfl⟩ := hw
    · have hv := hhor_v e he
      simp only [h1, ↓reduceIte]
      exact ⟨h1 ▸ hv.2.2.2, hM.dist_three (by omega) hv.2.2.1⟩
    · have hv := hhor_v e he
      have hn : e.1 ≠ l := by omega
      simp only [hn, ↓reduceIte]
      exact ⟨(h1 ▸ hv.2.2.2).symm, hM.dist_three hv.1 (by omega)⟩
  have hFold_sub : ∀ w ∈ FoldN, G.Adj (f l) w ∧ G.dist x w = 4 := by
    intro w hw
    simp only [FoldN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hw
    obtain ⟨t, ⟨ht, h1 | h1⟩, rfl⟩ := hw
    · have hv := hr_v t ht; exact ⟨h1 ▸ hv.2.2.2.2.1.symm, hv.1⟩
    · have hv := hr_v t ht; exact ⟨h1 ▸ hv.2.2.2.2.2.symm, hv.1⟩
  have hsub : (ParS ∪ HorN) ∪ FoldN ⊆ G.neighborFinset (f l) := by
    intro w hw
    simp only [mem_union, mem_neighborFinset] at hw ⊢
    rcases hw with (hw | hw) | hw
    · exact (hPar_sub w hw).1
    · exact (hHor_sub w hw).1
    · exact (hFold_sub w hw).1
  have hd1 : Disjoint ParS HorN := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have := (hPar_sub w h1).2; have := (hHor_sub w h2).2; omega
  have hd2 : Disjoint (ParS ∪ HorN) FoldN := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    have h4 := (hFold_sub w hw2).2
    rcases mem_union.mp hw1 with hw1 | hw1
    · have := (hPar_sub w hw1).2; omega
    · have := (hHor_sub w hw1).2; omega
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hPar_card, hHor_card, hFold_card,
    card_neighborFinset_eq_degree, hdeg l hl1 hl2] at hcard
  split_ifs at hcard ⊢ <;> omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Transfer a complete horizontal edge set `dst` under `IsAut σ` when `mapsEdgeSet σ src dst = true`. -/
theorem horiz_transfer {x : V} {f : ℕ → V} (_hT : IsTree G x f) {σ : ℕ → ℕ} (hσ : IsAut σ)
    {src dst : List (ℕ × ℕ)} (hmap : mapsEdgeSet σ src dst = true)
    (hsrc_valid : ∀ e ∈ src, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22)
    (hdst_adj : ∀ d ∈ dst, G.Adj (f d.1) (f d.2))
    (hdst_all : ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ dst) :
    (∀ e ∈ src, G.Adj ((f ∘ σ) e.1) ((f ∘ σ) e.2)) ∧
    (∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj ((f ∘ σ) a) ((f ∘ σ) b) → (a, b) ∈ src) := by
  simp only [mapsEdgeSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hmap
  obtain ⟨hfwd, hbwd⟩ := hmap
  constructor
  · intro e he
    exact adj_of_normEdge rfl (hdst_adj _ (hfwd e he))
  · intro a b ha hab hb hadj
    obtain ⟨-, hm, hinj, -⟩ := hσ
    have hsa_lt : σ a < 22 := (hm a (by omega)).1
    have hsb_lt : σ b < 22 := (hm b hb).1
    have hsa_10 : 10 ≤ σ a := ten_le_of_lay (σ a) hsa_lt ((hm a (by omega)).2.1.trans (lay_three a (by omega) ha))
    have hsb_10 : 10 ≤ σ b := ten_le_of_lay (σ b) hsb_lt ((hm b hb).2.1.trans (lay_three b hb (by omega)))
    have hne : σ a ≠ σ b := fun e => by have := hinj a (by omega) b hb e; omega
    have hmem_dst : normEdge σ (a, b) ∈ dst := by
      unfold normEdge
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [Nat.le_of_lt hlt, ↓reduceIte]
        exact hdst_all (σ a) (σ b) hsa_10 hlt hsb_lt hadj
      · have hng : ¬(σ a ≤ σ b) := by omega
        simp only [hng, ↓reduceIte]
        exact hdst_all (σ b) (σ a) hsb_10 hgt hsa_lt hadj.symm
    obtain ⟨e, he, hne_eq⟩ := hbwd _ hmem_dst
    have hv := hsrc_valid e he
    rcases normEdge_eq_iff hne_eq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · unfold normEdge at e1 e2; dsimp only at e1 e2; split_ifs at e1 e2
      · have := hinj e.1 (by omega) a (by omega) e1
        have := hinj e.2 hv.2.2 b hb e2
        have : e = (a, b) := Prod.ext (by omega) (by omega); rwa [← this]
      · have := hinj e.1 (by omega) b hb e1
        have := hinj e.2 hv.2.2 a (by omega) e2; omega
    · unfold normEdge at e1 e2; dsimp only at e1 e2; split_ifs at e1 e2
      · have := hinj e.1 (by omega) b hb e1
        have := hinj e.2 hv.2.2 a (by omega) e2; omega
      · have := hinj e.1 (by omega) a (by omega) e1
        have := hinj e.2 hv.2.2 b hb e2
        have : e = (a, b) := Prod.ext (by omega) (by omega); rwa [← this]

/-- Transfer a fold list `rlist` under `IsAut σ` when `mapsEdgeSet σ src (rlist.map Prod.snd) = true`. -/
theorem fold_transfer {x : V} {f : ℕ → V} (hT : IsTree G x f) {σ : ℕ → ℕ} (hσ : IsAut σ)
    {src : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hsrc_valid : ∀ e ∈ src, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22 ∧ anc e.1 = anc e.2)
    (hr_nodup : (rlist.map Prod.fst).Nodup)
    (hr_valid : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
    (hr_all : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst)
    (hmap : mapsEdgeSet σ src (rlist.map Prod.snd) = true)
    (hsrc_nodup : src.Nodup) (hno4 : ¬HasCycleOfLength G 4) :
    ∃ rlist' : List (V × ℕ × ℕ), rlist'.map Prod.snd = src ∧
      (rlist'.map Prod.fst).Nodup ∧
      (∀ t ∈ rlist', G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
        anc t.2.1 = anc t.2.2 ∧ G.Adj t.1 ((f ∘ σ) t.2.1) ∧ G.Adj t.1 ((f ∘ σ) t.2.2)) ∧
      (∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist'.map Prod.fst) := by
  classical
  simp only [mapsEdgeSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hmap
  obtain ⟨hfwd, hbwd⟩ := hmap
  have hpick : ∀ e : ℕ × ℕ, ∃ v : V,
      e ∈ src → ∃ t ∈ rlist, t.1 = v ∧ t.2 = normEdge σ e := by
    intro e
    by_cases he : e ∈ src
    · obtain ⟨t, ht, hte⟩ := List.mem_map.mp (hfwd e he)
      exact ⟨t.1, fun _ => ⟨t, ht, rfl, hte⟩⟩
    · exact ⟨x, fun h => (he h).elim⟩
  choose pick hpick_spec using hpick
  let rlist' : List (V × ℕ × ℕ) := src.map fun e => (pick e, e)
  have hmap_snd : rlist'.map Prod.snd = src := by simp [rlist', Function.comp_def]
  have hnorm_inj : ∀ e₁ ∈ src, ∀ e₂ ∈ src, normEdge σ e₁ = normEdge σ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨-, -, hinj, -⟩ := hσ
    have v1 := hsrc_valid e₁ he₁; have v2 := hsrc_valid e₂ he₂
    rcases normEdge_eq_iff heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · unfold normEdge at h1 h2; dsimp only at h1 h2; split_ifs at h1 h2
      · exact Prod.ext (hinj _ (by omega) _ (by omega) h1) (hinj _ v1.2.2.1 _ v2.2.2.1 h2)
      · have := hinj _ (by omega) _ v2.2.2.1 h1; have := hinj _ v1.2.2.1 _ (by omega) h2; omega
    · unfold normEdge at h1 h2; dsimp only at h1 h2; split_ifs at h1 h2
      · have := hinj _ (by omega) _ v2.2.2.1 h1; have := hinj _ v1.2.2.1 _ (by omega) h2; omega
      · exact Prod.ext (hinj _ (by omega) _ (by omega) h1) (hinj _ v1.2.2.1 _ v2.2.2.1 h2)
  have hpick_nodup : (rlist'.map Prod.fst).Nodup := by
    simp only [rlist', List.map_map, Function.comp_def]
    refine hsrc_nodup.map_on ?_
    intro e₁ he₁ e₂ he₂ hpeq
    obtain ⟨t₁, ht₁, h1v, h1e⟩ := hpick_spec e₁ he₁
    obtain ⟨t₂, ht₂, h2v, h2e⟩ := hpick_spec e₂ he₂
    have ht12 : t₁ = t₂ := by
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem ht₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem ht₂
      have hfv : (rlist.map Prod.fst)[i₁]'(by simpa using hi₁) =
          (rlist.map Prod.fst)[i₂]'(by simpa using hi₂) := by simp [h1v, h2v, hpeq]
      have hieq : i₁ = i₂ :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hr_nodup)
          (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩) hfv)
      subst hieq; rfl
    rw [ht12] at h1e
    exact hnorm_inj e₁ he₁ e₂ he₂ (h1e.symm.trans h2e)
  refine ⟨rlist', hmap_snd, hpick_nodup, ?_, ?_⟩
  · intro t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    obtain ⟨t₀, ht₀, htv, hte⟩ := hpick_spec e he
    have hv := hsrc_valid e he
    have hv0 := hr_valid t₀ ht₀
    refine ⟨htv ▸ hv0.1, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, ?_, ?_⟩
    · rcases normEdge_eq_iff hte.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change G.Adj (pick e) (f (σ e.1)); rw [← htv, h1]; exact hv0.2.2.2.2.1
      · change G.Adj (pick e) (f (σ e.1)); rw [← htv, h1]; exact hv0.2.2.2.2.2
    · rcases normEdge_eq_iff hte.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · change G.Adj (pick e) (f (σ e.2)); rw [← htv, h2]; exact hv0.2.2.2.2.2
      · change G.Adj (pick e) (f (σ e.2)); rw [← htv, h2]; exact hv0.2.2.2.2.1
  · intro r dr hnr
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp (hr_all r dr hnr)
    obtain ⟨e, he, heq⟩ := hbwd t₀.2 (List.mem_map.mpr ⟨t₀, ht₀, rfl⟩)
    obtain ⟨t₁, ht₁, h1v, h1e⟩ := hpick_spec e he
    have ht12_eq : t₁.1 = t₀.1 := by
      by_contra hne
      have hv0 := hr_valid t₀ ht₀
      have hv1 := hr_valid t₁ ht₁
      have hteq : t₁.2 = t₀.2 := h1e.trans heq
      rw [hteq] at hv1
      exact fold_pair_ne hT hno4 hne (by omega) hv0.2.2.2.1 (by omega)
        hv1.2.2.2.2.1 hv1.2.2.2.2.2 hv0.2.2.2.2.1 hv0.2.2.2.2.2
    simp only [rlist', List.map_map, Function.comp_def]
    exact List.mem_map.mpr ⟨e, he, h1v.symm.trans ht12_eq⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Transfer a complete horizontal edge set `dst` under `IsMAut σ` when `mapsEdgeSet σ src dst = true`. -/
theorem mhoriz_transfer {x : V} {f : ℕ → V} (_hM : IsMTree G x f) {σ : ℕ → ℕ}
    (hσ : SingleHubHex41.IsMAut σ) {src dst : List (ℕ × ℕ)} (hmap : mapsEdgeSet σ src dst = true)
    (hsrc_valid : ∀ e ∈ src, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21)
    (hdst_adj : ∀ d ∈ dst, G.Adj (f d.1) (f d.2))
    (hdst_all : ∀ a b, 10 ≤ a → a < b → b < 21 → G.Adj (f a) (f b) → (a, b) ∈ dst) :
    (∀ e ∈ src, G.Adj ((f ∘ σ) e.1) ((f ∘ σ) e.2)) ∧
    (∀ a b, 10 ≤ a → a < b → b < 21 → G.Adj ((f ∘ σ) a) ((f ∘ σ) b) → (a, b) ∈ src) := by
  simp only [mapsEdgeSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hmap
  obtain ⟨hfwd, hbwd⟩ := hmap
  obtain ⟨-, -, -, hl, hi, -, -⟩ := hσ
  have hinj : ∀ i < 21, ∀ j < 21, σ i = σ j → i = j :=
    fun i h1 j h2 e => hi i (List.mem_range.mpr h1) j (List.mem_range.mpr h2) e
  constructor
  · intro e he
    exact adj_of_normEdge rfl (hdst_adj _ (hfwd e he))
  · intro a b ha hab hb hadj
    have hsa_lt : σ a < 21 := (hl a (List.mem_range.mpr (by omega))).1
    have hsb_lt : σ b < 21 := (hl b (List.mem_range.mpr hb)).1
    have hsa_10 : 10 ≤ σ a := (MergedTree.lay_three_iff (σ a) hsa_lt).mp
      ((hl a (List.mem_range.mpr (by omega))).2.trans (MergedTree.lay_three a (by omega) ha))
    have hsb_10 : 10 ≤ σ b := (MergedTree.lay_three_iff (σ b) hsb_lt).mp
      ((hl b (List.mem_range.mpr hb)).2.trans (MergedTree.lay_three b hb (by omega)))
    have hne : σ a ≠ σ b := fun e => by have := hinj a (by omega) b hb e; omega
    have hmem_dst : normEdge σ (a, b) ∈ dst := by
      unfold normEdge
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp only [Nat.le_of_lt hlt, ↓reduceIte]
        exact hdst_all (σ a) (σ b) hsa_10 hlt hsb_lt hadj
      · have hng : ¬(σ a ≤ σ b) := by omega
        simp only [hng, ↓reduceIte]
        exact hdst_all (σ b) (σ a) hsb_10 hgt hsa_lt hadj.symm
    obtain ⟨e, he, hne_eq⟩ := hbwd _ hmem_dst
    have hv := hsrc_valid e he
    rcases normEdge_eq_iff hne_eq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · unfold normEdge at e1 e2; dsimp only at e1 e2; split_ifs at e1 e2
      · have := hinj e.1 (by omega) a (by omega) e1
        have := hinj e.2 hv.2.2 b hb e2
        have : e = (a, b) := Prod.ext (by omega) (by omega); rwa [← this]
      · have := hinj e.1 (by omega) b hb e1
        have := hinj e.2 hv.2.2 a (by omega) e2; omega
    · unfold normEdge at e1 e2; dsimp only at e1 e2; split_ifs at e1 e2
      · have := hinj e.1 (by omega) b hb e1
        have := hinj e.2 hv.2.2 a (by omega) e2; omega
      · have := hinj e.1 (by omega) a (by omega) e1
        have := hinj e.2 hv.2.2 b hb e2
        have : e = (a, b) := Prod.ext (by omega) (by omega); rwa [← this]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Transfer a merged-tree fold list `rlist` under `IsMAut σ`. -/
theorem mfold_transfer {x : V} {f : ℕ → V} (_hM : IsMTree G x f) {σ : ℕ → ℕ}
    (hσ : SingleHubHex41.IsMAut σ) {src : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hsrc_valid : ∀ e ∈ src, 11 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 21)
    (hr_nodup : (rlist.map Prod.fst).Nodup)
    (hr_valid : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 11 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 21 ∧
      G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
    (hmap : mapsEdgeSet σ src (rlist.map Prod.snd) = true)
    (hsrc_nodup : src.Nodup) :
    ∃ rlist' : List (V × ℕ × ℕ), rlist'.map Prod.snd = src ∧
      (rlist'.map Prod.fst).Nodup ∧
      (∀ t ∈ rlist', G.dist x t.1 = 4 ∧ 11 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 21 ∧
        G.Adj t.1 ((f ∘ σ) t.2.1) ∧ G.Adj t.1 ((f ∘ σ) t.2.2)) := by
  classical
  simp only [mapsEdgeSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hmap
  obtain ⟨hfwd, -⟩ := hmap
  obtain ⟨-, -, -, -, hi, -, -⟩ := hσ
  have hinj : ∀ i < 21, ∀ j < 21, σ i = σ j → i = j :=
    fun i h1 j h2 e => hi i (List.mem_range.mpr h1) j (List.mem_range.mpr h2) e
  have hpick : ∀ e : ℕ × ℕ, ∃ v : V,
      e ∈ src → ∃ t ∈ rlist, t.1 = v ∧ t.2 = normEdge σ e := by
    intro e
    by_cases he : e ∈ src
    · obtain ⟨t, ht, hte⟩ := List.mem_map.mp (hfwd e he)
      exact ⟨t.1, fun _ => ⟨t, ht, rfl, hte⟩⟩
    · exact ⟨x, fun h => (he h).elim⟩
  choose pick hpick_spec using hpick
  let rlist' : List (V × ℕ × ℕ) := src.map fun e => (pick e, e)
  have hmap_snd : rlist'.map Prod.snd = src := by simp [rlist', Function.comp_def]
  have hnorm_inj : ∀ e₁ ∈ src, ∀ e₂ ∈ src, normEdge σ e₁ = normEdge σ e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ heq
    have v1 := hsrc_valid e₁ he₁; have v2 := hsrc_valid e₂ he₂
    rcases normEdge_eq_iff heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · unfold normEdge at h1 h2; dsimp only at h1 h2; split_ifs at h1 h2
      · exact Prod.ext (hinj _ (by omega) _ (by omega) h1) (hinj _ v1.2.2 _ v2.2.2 h2)
      · have := hinj _ (by omega) _ v2.2.2 h1; have := hinj _ v1.2.2 _ (by omega) h2; omega
    · unfold normEdge at h1 h2; dsimp only at h1 h2; split_ifs at h1 h2
      · have := hinj _ (by omega) _ v2.2.2 h1; have := hinj _ v1.2.2 _ (by omega) h2; omega
      · exact Prod.ext (hinj _ (by omega) _ (by omega) h1) (hinj _ v1.2.2 _ v2.2.2 h2)
  have hpick_nodup : (rlist'.map Prod.fst).Nodup := by
    simp only [rlist', List.map_map, Function.comp_def]
    refine hsrc_nodup.map_on ?_
    intro e₁ he₁ e₂ he₂ hpeq
    obtain ⟨t₁, ht₁, h1v, h1e⟩ := hpick_spec e₁ he₁
    obtain ⟨t₂, ht₂, h2v, h2e⟩ := hpick_spec e₂ he₂
    have ht12 : t₁ = t₂ := by
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem ht₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem ht₂
      have hfv : (rlist.map Prod.fst)[i₁]'(by simpa using hi₁) =
          (rlist.map Prod.fst)[i₂]'(by simpa using hi₂) := by simp [h1v, h2v, hpeq]
      have hieq : i₁ = i₂ :=
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hr_nodup)
          (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩) hfv)
      subst hieq; rfl
    rw [ht12] at h1e
    exact hnorm_inj e₁ he₁ e₂ he₂ (h1e.symm.trans h2e)
  refine ⟨rlist', hmap_snd, hpick_nodup, ?_⟩
  intro t ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  obtain ⟨t₀, ht₀, htv, hte⟩ := hpick_spec e he
  have hv := hsrc_valid e he
  have hv0 := hr_valid t₀ ht₀
  refine ⟨htv ▸ hv0.1, hv.1, hv.2.1, hv.2.2, ?_, ?_⟩
  · rcases normEdge_eq_iff hte.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change G.Adj (pick e) (f (σ e.1)); rw [← htv, h1]; exact hv0.2.2.2.2.1
    · change G.Adj (pick e) (f (σ e.1)); rw [← htv, h1]; exact hv0.2.2.2.2.2
  · rcases normEdge_eq_iff hte.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · change G.Adj (pick e) (f (σ e.2)); rw [← htv, h2]; exact hv0.2.2.2.2.2
    · change G.Adj (pick e) (f (σ e.2)); rw [← htv, h2]; exact hv0.2.2.2.2.1

/-! ### Hypotheses of `MixedHub43` -/

/-- The hypotheses of Claim M at order `43` with the negation of `C₄` and `C₈`. -/
structure Hyp (G : SimpleGraph V) [DecidableRel G.Adj] (h k : V) : Prop where
  diam : DiamLE G 4
  dh : G.degree h = 4
  dk : G.degree k = 5
  cubic : ∀ v, v ≠ h → v ≠ k → G.degree v = 3
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8
  card : Fintype.card V = 43

variable {h k : V}

namespace Hyp

variable (H : Hyp G h k)
include H

theorem conn : G.Connected := H.diam.1

theorem ne : h ≠ k := by
  rintro rfl; have := H.dh; have := H.dk; omega

theorem excess_eq (w : V) :
    ∑ u ∈ layer G w 3, (G.degree u - 3) =
      (if G.dist w h = 3 then 1 else 0) + (if G.dist w k = 3 then 2 else 0) := by
  classical
  have hsum : ∑ u ∈ layer G w 3, (G.degree u - 3) =
      ∑ u ∈ (layer G w 3).filter (fun u => u = h ∨ u = k), (G.degree u - 3) := by
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u = h ∨ u = k
    · simp [hu]
    · rw [not_or] at hu; simp [hu.1, hu.2, H.cubic u hu.1 hu.2]
  rw [hsum]
  by_cases hh : G.dist w h = 3 <;> by_cases hk : G.dist w k = 3
  · have heq : (layer G w 3).filter (fun u => u = h ∨ u = k) = {h, k} := by
      ext u; simp only [mem_filter, mem_layer, mem_insert, mem_singleton]
      exact ⟨fun ⟨_, hu⟩ => hu, fun hu => by rcases hu with rfl | rfl; exact ⟨hh, Or.inl rfl⟩; exact ⟨hk, Or.inr rfl⟩⟩
    rw [heq, sum_pair H.ne, H.dh, H.dk]; simp [hh, hk]
  · have heq : (layer G w 3).filter (fun u => u = h ∨ u = k) = {h} := by
      ext u; simp only [mem_filter, mem_layer, mem_singleton]
      exact ⟨fun ⟨du, hu⟩ => by rcases hu with rfl | rfl; rfl; exact absurd du hk,
        fun hu => by subst hu; exact ⟨hh, Or.inl rfl⟩⟩
    rw [heq, sum_singleton, H.dh]; simp [hh, hk]
  · have heq : (layer G w 3).filter (fun u => u = h ∨ u = k) = {k} := by
      ext u; simp only [mem_filter, mem_layer, mem_singleton]
      exact ⟨fun ⟨du, hu⟩ => by rcases hu with rfl | rfl; exact absurd du hh; rfl,
        fun hu => by subst hu; exact ⟨hk, Or.inr rfl⟩⟩
    rw [heq, sum_singleton, H.dk]; simp [hh, hk]
  · have heq : (layer G w 3).filter (fun u => u = h ∨ u = k) = ∅ := by
      ext u; simp only [mem_filter, mem_layer, notMem_empty, iff_false]
      rintro ⟨du, rfl | rfl⟩; exact hh du; exact hk du
    rw [heq, sum_empty]; simp [hh, hk]

theorem excess_le (w : V) : ∑ u ∈ layer G w 3, (G.degree u - 3) ≤ 3 := by
  rw [H.excess_eq w]; split_ifs <;> omega

/-- At any W-root at order `43`, the deficits add up to `3 + t`. -/
theorem identity {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    7 * horiz G w 1 + 3 * horiz G w 2 + horiz G w 3 + 10 * surplus G w 2 +
        4 * surplus G w 3 + surplus G w 4 = 3 + ∑ u ∈ layer G w 3, (G.degree u - 3) := by
  have hmin := min_degree_of_two_hubs (by rw [H.dh]; omega) (by rw [H.dk]; omega) H.cubic
  have := wroot_identity H.diam hmin H.cubic hw hw'
  have := H.card
  omega

theorem horiz_one_eq_zero {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    horiz G w 1 = 0 := by
  have := H.identity hw hw'; have := H.excess_le w; omega

theorem surplus_two_eq_zero {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    surplus G w 2 = 0 := by
  have := H.identity hw hw'; have := H.excess_le w; omega

theorem surplus_three_le_one {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) :
    surplus G w 3 ≤ 1 := by
  have := H.identity hw hw'; have := H.excess_le w; omega

/-- A W-vertex exists at order `43`: `|B₂(h)| ≤ 15` and `|B₂(k)| ≤ 17`, so `|W| ≥ 11`. -/
theorem exists_w_root : ∃ x : V, 3 ≤ G.dist h x ∧ 3 ≤ G.dist k x := by
  classical
  have hc := H.conn
  have b2_h : #(ball G h 2) ≤ 15 := by
    have h2 : #(layer G h 2) ≤ ∑ u ∈ G.neighborFinset h, (G.degree u - 1) := by
      simpa [layer_one] using card_layer_succ_le hc h (i := 1) le_rfl
    have hsum : ∑ u ∈ G.neighborFinset h, (G.degree u - 1) ≤ 10 := by
      have h1 : ∀ u ∈ G.neighborFinset h,
          G.degree u - 1 ≤ 2 + if u = k then 2 else 0 := by
        intro u hu
        rw [mem_neighborFinset] at hu
        by_cases huk : u = k
        · subst huk; rw [H.dk]; simp
        · rw [H.cubic u hu.ne.symm huk]; simp [huk]
      calc ∑ u ∈ G.neighborFinset h, (G.degree u - 1)
          ≤ ∑ u ∈ G.neighborFinset h, (2 + if u = k then 2 else 0) := sum_le_sum h1
        _ = ∑ _u ∈ G.neighborFinset h, 2 + ∑ u ∈ G.neighborFinset h, (if u = k then 2 else 0) :=
            sum_add_distrib
        _ ≤ 4 * 2 + 2 := by
            rw [sum_const, card_neighborFinset_eq_degree, H.dh, smul_eq_mul, sum_ite_eq']
            split_ifs <;> omega
        _ = 10 := by omega
    have hb := card_le_card (ball_two_subset (G := G) h)
    have u1 := card_union_le (layer G h 0 ∪ layer G h 1) (layer G h 2)
    have u2 := card_union_le (layer G h 0) (layer G h 1)
    have l0 : #(layer G h 0) = 1 := by rw [layer_zero hc, card_singleton]
    have l1 : #(layer G h 1) = 4 := by rw [layer_one, card_neighborFinset_eq_degree, H.dh]
    omega
  have b2_k : #(ball G k 2) ≤ 17 := by
    have h2 : #(layer G k 2) ≤ ∑ u ∈ G.neighborFinset k, (G.degree u - 1) := by
      simpa [layer_one] using card_layer_succ_le hc k (i := 1) le_rfl
    have hsum : ∑ u ∈ G.neighborFinset k, (G.degree u - 1) ≤ 11 := by
      have h1 : ∀ u ∈ G.neighborFinset k,
          G.degree u - 1 ≤ 2 + if u = h then 1 else 0 := by
        intro u hu
        rw [mem_neighborFinset] at hu
        by_cases huh : u = h
        · subst huh; rw [H.dh]; simp
        · rw [H.cubic u huh hu.ne.symm]; simp [huh]
      calc ∑ u ∈ G.neighborFinset k, (G.degree u - 1)
          ≤ ∑ u ∈ G.neighborFinset k, (2 + if u = h then 1 else 0) := sum_le_sum h1
        _ = ∑ _u ∈ G.neighborFinset k, 2 + ∑ u ∈ G.neighborFinset k, (if u = h then 1 else 0) :=
            sum_add_distrib
        _ ≤ 5 * 2 + 1 := by
            rw [sum_const, card_neighborFinset_eq_degree, H.dk, smul_eq_mul, sum_ite_eq']
            split_ifs <;> omega
        _ = 11 := by omega
    have hb := card_le_card (ball_two_subset (G := G) k)
    have u1 := card_union_le (layer G k 0 ∪ layer G k 1) (layer G k 2)
    have u2 := card_union_le (layer G k 0) (layer G k 1)
    have l0 : #(layer G k 0) = 1 := by rw [layer_zero hc, card_singleton]
    have l1 : #(layer G k 1) = 5 := by rw [layer_one, card_neighborFinset_eq_degree, H.dk]
    omega
  by_contra hno
  push Not at hno
  have hsub : (univ : Finset V) ⊆ ball G h 2 ∪ ball G k 2 := by
    intro w _
    rw [mem_union, mem_ball, mem_ball]
    by_cases h1 : 3 ≤ G.dist h w
    · have := hno w h1; omega
    · omega
  have c := card_le_card hsub
  rw [card_univ, H.card] at c
  have := card_union_le (ball G h 2) (ball G k 2)
  omega

/-- **Refuting a chart using `init 43 E cl 0 0` with `[(p, 4), (q, 5)]`.** -/
theorem false_of_chart_labels_init0 (g : ℕ → V) {E : List (ℕ × ℕ)} {cl : List ℕ}
    (hErange : ∀ e ∈ E, e.1 < 43 ∧ e.2 < 43) (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < 43, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p q : ℕ} (hp : p < 43) (hq : q < 43)
    (hgp : g p = h) (hgq : g q = k)
    (href : Completion.Refuted 43 [(p, 4), (q, 5)] (Completion.init 43 E cl 0 0)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 43 → j < 43 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  have hpq : p ≠ q := fun e => H.ne (by rw [← hgp, ← hgq, e])
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) H.card
    (by omega : 0 < 43) (by omega : 0 < 43) G.irrefl (fun i hi => ?_) H.no4 H.no8
    H.diam href
  rw [Completion.degOf_two_gen p q 4 5 i hpq]
  split_ifs with h1 h2
  · rw [h1, hgp, H.dh]
  · rw [h2, hgq, H.dk]
  · exact H.cubic _ (fun e => h1 (inj hi hp (e.trans hgp.symm)))
      (fun e => h2 (inj hi hq (e.trans hgq.symm)))

/-- **Refuting a chart using `init 43 E cl 0 0` with `[(q, 5), (p, 4)]`.** -/
theorem false_of_chart_labels_init0_swap (g : ℕ → V) {E : List (ℕ × ℕ)} {cl : List ℕ}
    (hErange : ∀ e ∈ E, e.1 < 43 ∧ e.2 < 43) (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < 43, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p q : ℕ} (hp : p < 43) (hq : q < 43)
    (hgp : g p = h) (hgq : g q = k)
    (href : Completion.Refuted 43 [(q, 5), (p, 4)] (Completion.init 43 E cl 0 0)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) H.diam H.card
  have inj : ∀ {i j}, i < 43 → j < 43 → g i = g j → i = j := fun {i j} hi hj e =>
    congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)
  have hqp : q ≠ p := fun e => H.ne (by rw [← hgp, ← hgq, e])
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) H.card
    (by omega : 0 < 43) (by omega : 0 < 43) G.irrefl (fun i hi => ?_) H.no4 H.no8
    H.diam href
  rw [Completion.degOf_two_gen q p 5 4 i hqp]
  split_ifs with h1 h2
  · rw [h1, hgq, H.dk]
  · rw [h2, hgp, H.dh]
  · exact H.cubic _ (fun e => h2 (inj hi hp (e.trans hgp.symm)))
      (fun e => h1 (inj hi hq (e.trans hgq.symm)))

/-! ### Shared branch-distance and `C₈` lemmas -/

/-- In a rooted tree with `horiz₁ = horiz₂ = 0`, two distinct branch roots `f b₁ ≠ f b₂` cannot both
see the same layer-three vertex `f lu` at distance three (`C₈` through `x`). -/
theorem no_both_see_l3_tree {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0)
    {b₁ b₂ lu : ℕ} (hb₁ : 0 < b₁) (hb₁' : b₁ < 4) (hb₂ : 0 < b₂) (hb₂' : b₂ < 4)
    (hbb : b₁ ≠ b₂) (hlu : 10 ≤ lu) (hlu' : lu < 22) (ha1 : anc lu ≠ b₁) (ha2 : anc lu ≠ b₂)
    (d1 : G.dist (f b₁) (f lu) = 3) (d2 : G.dist (f b₂) (f lu) = 3) : False := by
  have hc := H.conn
  obtain ⟨u₁, hu₁, hu₁', hau₁, h1u⟩ :=
    exists_horiz_of_dist_three hc hT h1 h2 hb₁ hb₁' hlu hlu' d1
  obtain ⟨u₂, hu₂, hu₂', hau₂, h2u⟩ :=
    exists_horiz_of_dist_three hc hT h1 h2 hb₂ hb₂' hlu hlu' d2
  obtain ⟨hdu1, hdp1, hda1⟩ := hT.dists_three hu₁ hu₁'
  obtain ⟨hdu2, hdp2, hda2⟩ := hT.dists_three hu₂ hu₂'
  obtain ⟨hdlu, -, -⟩ := hT.dists_three hlu hlu'
  obtain ⟨xa1, ap1, au1⟩ := hT.path_three hu₁ hu₁'
  obtain ⟨xa2, ap2, au2⟩ := hT.path_three hu₂ hu₂'
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have h12 : f (anc u₁) ≠ f (anc u₂) := fun e => by
    have := hT.inj _ (by omega) _ (by omega) e; omega
  have hp12 : f (par u₁) ≠ f (par u₂) := fun e => by
    have hp1 := (anc_of_three u₁ hu₁' hu₁).2.2.2.2.1
    have hp2 := (anc_of_three u₂ hu₂' hu₂).2.2.2.2.1
    have heq := hT.inj _ (by omega) _ (by omega) e
    have hpa := par_par_eq_anc u₁ hu₁' hu₁
    have hpb := par_par_eq_anc u₂ hu₂' hu₂
    rw [heq] at hpa; omega
  have nu12 : f u₁ ≠ f u₂ := fun e => by
    have := hT.inj u₁ hu₁' u₂ hu₂' e; rw [this] at hau₁; omega
  have nu1l : f u₁ ≠ f lu := fun e => by
    have := hT.inj u₁ hu₁' lu hlu' e; rw [this] at hau₁; omega
  have nu2l : f u₂ ≠ f lu := fun e => by
    have := hT.inj u₂ hu₂' lu hlu' e; rw [this] at hau₂; omega
  exact H.no8 (hasCycleOfLength_eight xa1 ap1 au1 h1u h2u.symm au2.symm ap2.symm xa2.symm
    (by nodup_by neq_at (G.dist x)))

/-- In a rooted tree (`b₂ = b₃ = 0`), two distinct branch roots `f b₁ ≠ f b₂` cannot both see the
same rim vertex `w` at distance three (`C₈` through `x`). -/
theorem no_both_see_rim_tree {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₁' : b₁ < 4) (hb₂ : 0 < b₂) (hb₂' : b₂ < 4) (hbb : b₁ ≠ b₂)
    {w : V} (dw : G.dist x w = 4)
    (d1 : G.dist (f b₁) w = 3) (d2 : G.dist (f b₂) w = 3) : False := by
  have hc := H.conn
  have df1 : G.dist x (f b₁) = 1 := by rw [hT.dist b₁ (by omega)]; interval_cases b₁ <;> decide
  have df2 : G.dist x (f b₂) = 1 := by rw [hT.dist b₂ (by omega)]; interval_cases b₂ <;> decide
  have ax1 : G.Adj x (f b₁) := by
    have h := hT.adj b₁ hb₁ (by omega)
    have hp : par b₁ = 0 := by interval_cases b₁ <;> decide
    rwa [hp, hT.root] at h
  have ax2 : G.Adj x (f b₂) := by
    have h := hT.adj b₂ hb₂ (by omega)
    have hp : par b₂ = 0 := by interval_cases b₂ <;> decide
    rwa [hp, hT.root] at h
  obtain ⟨p₁, q₁, hp₁, hq₁, hw₁, dp₁, dq₁⟩ := dist_three_step_layer4 hc df1 dw d1
  obtain ⟨p₂, q₂, hp₂, hq₂, hw₂, dp₂, dq₂⟩ := dist_three_step_layer4 hc df2 dw d2
  have h12 : f b₁ ≠ f b₂ := fun e => hbb (hT.inj b₁ (by omega) b₂ (by omega) e)
  have hp12 : p₁ ≠ p₂ := ne_of_parent_ne rfl b2 dp₁ df1 df2 hp₁ hp₂ h12
  have hq12 : q₁ ≠ q₂ := ne_of_parent_ne rfl b3 dq₁ dp₁ dp₂ hq₁ hq₂ hp12
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  exact H.no8 (hasCycleOfLength_eight ax1 hp₁ hq₁ hw₁ hw₂.symm hq₂.symm hp₂.symm ax2.symm
    (by nodup_by neq_at (G.dist x)))

/-- In a rooted tree with `horiz₁ = 0`, a layer-three vertex `f lu` outside branch `b` is at
distance at least `3` from `f b`. -/
theorem dist_ge_three_of_anc_ne {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (h1 : horiz G x 1 = 0) {b lu : ℕ} (hb : 0 < b) (hb' : b < 4)
    (hlu : 10 ≤ lu) (hlu' : lu < 22) (hne : anc lu ≠ b) : 3 ≤ G.dist (f lu) (f b) := by
  have hc := H.conn
  have db : G.dist x (f b) = 1 := by rw [hT.dist b (by omega)]; interval_cases b <;> decide
  have dlu : G.dist x (f lu) = 3 := (hT.dists_three hlu hlu').1
  rw [SimpleGraph.dist_comm]
  by_contra hlt
  have hge2 : 2 ≤ G.dist (f b) (f lu) := by
    have := dist_le_dist_add hc x (f b) (f lu); omega
  have hd2 : G.dist (f b) (f lu) = 2 := by omega
  obtain ⟨p, hplu, hbp⟩ := exists_parent hc (f b) (by omega : 0 < G.dist (f b) (f lu))
  have hbp' : G.Adj (f b) p := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have dxp : G.dist x p = 2 := by
    have t1 := dist_adj_le hc x hbp'
    have t2 := dist_adj_le hc x hplu.symm
    have hp1 : G.dist x p ≠ 1 := fun e => not_adj_of_horiz_eq_zero h1 db e hbp'
    omega
  have hp_eq : p = f (par lu) := hT.up lu hlu hlu' p hplu.symm dxp
  subst hp_eq
  have hlt10 : par lu < 10 := par_lt_ten lu hlu'
  obtain ⟨j, hj, hmj, heqb⟩ := hT.nbr (par lu) hlt10 (f b) hbp'.symm
  have hj_eq : j = b := hT.inj j hj b (by omega) heqb.symm
  rw [hj_eq] at hmj
  rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
  · rw [par_par_eq_anc lu hlu' hlu] at h; exact hne h.symm
  · have := lay_par b (by omega) hb
    have hdb : chartLayer b = 1 := by interval_cases b <;> decide
    have hp4 : 4 ≤ par lu := (anc_of_three lu hlu' hlu).2.2.2.1
    have h23 := lay_two_three (par lu) (by omega) hp4
    rw [← h] at h23; omega

/-- If `f b` is a branch root in `IsTree G x f` and `r` is a rim fold in branch `b` (`b₂ = b₃ = 0`),
then `1 ≤ surplus G (f b) 3`. -/
theorem one_le_surplus_of_fold {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {r : V} (dr : G.dist x r = 4) {u v : ℕ}
    (hu : 10 ≤ u) (huv : u < v) (hv : v < 22)
    (aru : G.Adj r (f u)) (arv : G.Adj r (f v)) : 1 ≤ surplus G (f (anc u)) 3 := by
  have hc := H.conn
  have nuv : f u ≠ f v := fun e => by have := hT.inj u (by omega) v hv e; omega
  obtain ⟨y, hy, hyr, dyu, dyv⟩ := fold hc b2 H.no8 dr
    (hT.dists_three hu (by omega)).1 (hT.dists_three (by omega) hv).1 nuv aru.symm arv.symm
  have ey : y = f (anc u) :=
    eq_of_dist_le_two hc b2 b3 (SimpleGraph.dist_eq_one_iff_adj.mpr hy)
      (hT.dists_three hu (by omega)).2.2 (hT.dists_three hu (by omega)).1
      (by omega) (by rw [hT.dist_anc hc hu (by omega)])
  subst ey
  have h2 : 2 ≤ nbrAt G (f (anc u)) r 2 := two_le_nbrAt dyu dyv aru arv nuv
  have hle := sub_one_le_surplus (G := G) (y := f (anc u)) (i := 2) (j := 3) rfl hyr
  omega

/-- At a W-root with `t(x) = 0` (`G.dist x h = 4, G.dist x k = 4`), any branch `b` containing a
rim fold has `f b ∈ W` and `1 ≤ t(f b)`. -/
theorem c6_fold_forces_t_pos {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (hxh : G.dist x h = 4) (hxk : G.dist x k = 4)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {r : V} (dr : G.dist x r = 4) {u v : ℕ}
    (hu : 10 ≤ u) (huv : u < v) (hv : v < 22)
    (aru : G.Adj r (f u)) (arv : G.Adj r (f v)) :
    (3 ≤ G.dist h (f (anc u)) ∧ 3 ≤ G.dist k (f (anc u))) ∧
    1 ≤ ∑ w ∈ layer G (f (anc u)) 3, (G.degree w - 3) := by
  have hc := H.conn
  have ha := (hT.path_three hu (by omega)).1
  have wh : 3 ≤ G.dist h (f (anc u)) := by
    have t := dist_le_dist_add hc x (f (anc u)) h
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at t
    rw [SimpleGraph.dist_comm (u := h)]; omega
  have wk : 3 ≤ G.dist k (f (anc u)) := by
    have t := dist_le_dist_add hc x (f (anc u)) k
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at t
    rw [SimpleGraph.dist_comm (u := k)]; omega
  have hs := H.one_le_surplus_of_fold hT b2 b3 dr hu huv hv aru arv
  have hid := H.identity wh wk
  exact ⟨⟨wh, wk⟩, by omega⟩

/-! ### Analytical exclusion 1: `no_a2` (`horiz₂ = 0` from `no_t0`) -/

/-- **Analytical exclusion 1 (`a₂ = 0`).** Assuming no W-root has `t = 0`, every W-root `x` has
`horiz G x 2 = 0`. -/
theorem no_a2 (no_t0 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    {x : V} (hx : 3 ≤ G.dist h x) (hx' : 3 ≤ G.dist k x) : horiz G x 2 = 0 := by
  classical
  by_contra hne
  have hc := H.conn
  have hid := H.identity hx hx'
  have hle := H.excess_le x
  obtain ⟨m, hm⟩ := even_horiz (G := G) x 2
  have h2 : horiz G x 2 = 2 := by omega
  have ht3 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 3 := by omega
  have h1z : horiz G x 1 = 0 := by omega
  have h3z : horiz G x 3 = 0 := by omega
  have hb2 : surplus G x 2 = 0 := by omega
  have hb3 : surplus G x 3 = 0 := by omega
  rw [H.excess_eq x] at ht3
  have dxh : G.dist x h = 3 := by
    by_contra h'; by_cases hk : G.dist x k = 3 <;> simp [h', hk] at ht3
  have dxk : G.dist x k = 3 := by
    by_contra h'; by_cases hh : G.dist x h = 3 <;> simp [hh, h'] at ht3
  have par2 : ∀ {z}, G.dist x z = 2 → ∃! a, G.dist x a = 1 ∧ G.Adj a z := by
    intro z dz
    obtain ⟨a, haz, ha⟩ := exists_parent hc x (by omega : 0 < G.dist x z)
    refine ⟨a, ⟨by omega, haz⟩, fun b ⟨db, hbz⟩ => ?_⟩
    exact eq_of_surplus_eq_zero rfl hb2 dz db (by omega) hbz haz
  have par3 : ∀ {z}, G.dist x z = 3 → ∃! p, G.dist x p = 2 ∧ G.Adj p z := by
    intro z dz
    obtain ⟨p, hpz, hp⟩ := exists_parent hc x (by omega : 0 < G.dist x z)
    refine ⟨p, ⟨by omega, hpz⟩, fun q ⟨dq, hqz⟩ => ?_⟩
    exact eq_of_surplus_eq_zero rfl hb3 dz dq (by omega) hqz hpz
  have nh1 : ∀ {a b}, G.dist x a = 1 → G.dist x b = 1 → ¬G.Adj a b := fun da db hab =>
    not_adj_of_horiz_eq_zero h1z da db hab
  have nh3 : ∀ {a b}, G.dist x a = 3 → G.dist x b = 3 → ¬G.Adj a b := fun da db hab =>
    not_adj_of_horiz_eq_zero h3z da db hab
  -- Extract the unique undirected edge {u0, w0} in layer 2
  have hex2 : ∃ u0 w0, G.dist x u0 = 2 ∧ G.dist x w0 = 2 ∧ G.Adj u0 w0 := by
    have hpos : 0 < horiz G x 2 := by omega
    unfold horiz at hpos
    obtain ⟨u0, hu0, hu0pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu0pos)
    rw [mem_layer] at hu0; rw [mem_filter, mem_layer] at hw0
    exact ⟨u0, w0, hu0, hw0.1, hw0.2⟩
  obtain ⟨u0, w0, du0, dw0, hu0w0⟩ := hex2
  obtain ⟨ph, ⟨dph, hph⟩, hph_u⟩ := par3 dxh
  obtain ⟨pk, ⟨dpk, hpk⟩, hpk_u⟩ := par3 dxk
  obtain ⟨bh, ⟨dbh, hbh⟩, hbh_u⟩ := par2 dph
  obtain ⟨bk, ⟨dbk, hbk⟩, hbk_u⟩ := par2 dpk
  have w_of_l1 : ∀ v, G.dist x v = 1 → v ≠ bh → v ≠ bk → 3 ≤ G.dist h v ∧ 3 ≤ G.dist k v := by
    intro v dv hvb hvk
    have aux : ∀ z pz bz, G.dist x z = 3 → G.dist x pz = 2 → G.Adj pz z →
        (∀ q, G.dist x q = 2 → G.Adj q z → q = pz) →
        G.dist x bz = 1 → G.Adj bz pz →
        (∀ b, G.dist x b = 1 → G.Adj b pz → b = bz) →
        v ≠ bz → 3 ≤ G.dist z v := by
      intro z pz bz dz dpz hpz hpzu dbz hbz hbzu hvne
      by_contra hlt
      have hdvz : G.dist v z ≤ 2 := by rw [SimpleGraph.dist_comm]; omega
      have hge2 : 2 ≤ G.dist v z := by
        have := dist_le_dist_add hc x v z; omega
      have hd2 : G.dist v z = 2 := by omega
      obtain ⟨q, hqz, hqv⟩ := exists_parent hc v (by omega : 0 < G.dist v z)
      have hvq : G.Adj v q := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have dxq : G.dist x q = 2 := by
        have t1 := dist_adj_le hc x hvq
        have t2 := dist_adj_le hc x hqz.symm
        have hq1 : G.dist x q ≠ 1 := fun e => nh1 dv e hvq
        omega
      have hqpz : q = pz := hpzu q dxq hqz
      subst hqpz
      exact hvne (hbzu v dv hvq)
    exact ⟨aux h ph bh dxh dph hph (fun q dq hq => hph_u q ⟨dq, hq⟩) dbh hbh (fun b db hb => hbh_u b ⟨db, hb⟩) hvb,
           aux k pk bk dxk dpk hpk (fun q dq hq => hpk_u q ⟨dq, hq⟩) dbk hbk (fun b db hb => hbk_u b ⟨db, hb⟩) hvk⟩
  have reach3 : ∀ v z pz, G.dist x v = 1 → G.dist x z = 3 → G.dist x pz = 2 → G.Adj pz z →
      (∀ q, G.dist x q = 2 → G.Adj q z → q = pz) → G.dist v z = 3 →
      ∃ a, G.dist x a = 2 ∧ G.Adj v a ∧ G.Adj a pz := by
    intro v z pz dv dz dpz hpz hpzu hvz
    obtain ⟨a, b, hva, hab, hbz, dxa, dxb⟩ := dist_three_step_layer3 hc h1z dv dz hvz
    have dxb2 : G.dist x b = 2 := dxb.resolve_right fun e => nh3 e dz hbz
    have hbpz : b = pz := hpzu b dxb2 hbz
    exact ⟨a, dxa, hva, hbpz ▸ hab⟩
  have horiz2_at_v : ∀ v a pz bz, G.dist x v = 1 → G.dist x a = 2 → G.Adj v a →
      G.dist x pz = 2 → G.Adj a pz → G.dist x bz = 1 → G.Adj bz pz → v ≠ bz →
      2 ≤ horiz G v 2 := by
    intro v a pz bz dv da hva dpz hapz dbz hbz hvb
    have hxv : G.Adj x v := SimpleGraph.dist_eq_one_iff_adj.mp dv
    have hxbz : G.Adj x bz := SimpleGraph.dist_eq_one_iff_adj.mp dbz
    have dvbz : G.dist v bz = 2 := by
      have tle : G.dist v bz ≤ 2 := by
        have := dist_le_dist_add hc v x bz
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxv.symm,
            SimpleGraph.dist_eq_one_iff_adj.mpr hxbz] at this; omega
      have hne1 : G.dist v bz ≠ 1 := fun e => nh1 dv dbz (SimpleGraph.dist_eq_one_iff_adj.mp e)
      have hne0 : G.dist v bz ≠ 0 := fun e => hvb ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right fun h => h (hc v bz))
      omega
    have dvpz : G.dist v pz = 2 := by
      have tle : G.dist v pz ≤ 2 := by
        have := dist_le_dist_add hc v a pz
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hva,
            SimpleGraph.dist_eq_one_iff_adj.mpr hapz] at this; omega
      have hne0 : G.dist v pz ≠ 0 := fun e => by
        have hvz := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right fun h => h (hc v pz)
        subst hvz; omega
      have hne1 : G.dist v pz ≠ 1 := fun e => hvb (by
        obtain ⟨_, _, hu⟩ := par2 dpz
        have hv' := hu v ⟨dv, SimpleGraph.dist_eq_one_iff_adj.mp e⟩
        have hb' := hu bz ⟨dbz, hbz⟩
        exact hv'.trans hb'.symm)
      omega
    have hne : bz ≠ pz := fun e => by subst e; omega
    have h1 : 1 ≤ nbrAt G v bz 2 := Finset.card_pos.mpr ⟨pz, mem_filter.mpr ⟨mem_layer.mpr dvpz, hbz⟩⟩
    have h2 : 1 ≤ nbrAt G v pz 2 := Finset.card_pos.mpr ⟨bz, mem_filter.mpr ⟨mem_layer.mpr dvbz, hbz.symm⟩⟩
    have hsub : ({bz, pz} : Finset V) ⊆ layer G v 2 := by
      intro q hq; simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl <;> exact mem_layer.mpr ‹_›
    calc 2 ≤ nbrAt G v bz 2 + nbrAt G v pz 2 := by omega
      _ = ∑ q ∈ ({bz, pz} : Finset V), nbrAt G v q 2 := (sum_pair (f := fun q => nbrAt G v q 2) hne).symm
      _ ≤ ∑ q ∈ layer G v 2, nbrAt G v q 2 := sum_le_sum_of_subset hsub
  have dx_cub : G.degree x = 3 :=
    H.cubic x (fun e => by subst e; simp at hx) (fun e => by subst e; simp at hx')
  have cardL1 : #(layer G x 1) = 3 := by
    rw [layer_one, card_neighborFinset_eq_degree, dx_cub]
  by_cases hsame : bh = bk
  · have hcard_rem : #((layer G x 1).erase bh) = 2 := by
      rw [card_erase_of_mem (mem_layer.mpr dbh), cardL1]
    obtain ⟨v1, hv1, v2, hv2, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < #((layer G x 1).erase bh))
    rw [mem_erase, mem_layer] at hv1 hv2
    have w1 := w_of_l1 v1 hv1.2 hv1.1 (hsame ▸ hv1.1)
    have w2 := w_of_l1 v2 hv2.2 hv2.1 (hsame ▸ hv2.1)
    have t1 := no_t0 v1 w1.1 w1.2
    have t2 := no_t0 v2 w2.1 w2.2
    rw [H.excess_eq v1] at t1; rw [H.excess_eq v2] at t2
    have child_of : ∀ v, G.dist x v = 1 →
        ((if G.dist v h = 3 then 1 else 0) + (if G.dist v k = 3 then 2 else 0) ≥ 1) →
        ∃ a p, G.dist x a = 2 ∧ G.Adj v a ∧ G.dist x p = 2 ∧ G.Adj bh p ∧ G.Adj a p := by
      intro v dv ht
      by_cases vh : G.dist v h = 3
      · obtain ⟨a, da, hva, hap⟩ := reach3 v h ph dv dxh dph hph (fun q dq hq => hph_u q ⟨dq, hq⟩) vh
        exact ⟨a, ph, da, hva, dph, hbh, hap⟩
      · have vk : G.dist v k = 3 := by by_contra h'; simp [vh, h'] at ht
        obtain ⟨a, da, hva, hap⟩ := reach3 v k pk dv dxk dpk hpk (fun q dq hq => hpk_u q ⟨dq, hq⟩) vk
        exact ⟨a, pk, da, hva, dpk, hsame ▸ hbk, hap⟩
    obtain ⟨a1, p1, da1, hva1, dp1, hbp1, ha1p1⟩ := child_of v1 hv1.2 t1
    obtain ⟨a2, p2, da2, hva2, dp2, hbp2, ha2p2⟩ := child_of v2 hv2.2 t2
    have ne1 : a2 ≠ a1 := fun e => hv12 (by
      obtain ⟨_, _, hu⟩ := par2 da1
      have h1 := hu v1 ⟨hv1.2, hva1⟩; have h2 := hu v2 ⟨hv2.2, e ▸ hva2⟩; exact h1.trans h2.symm)
    have ne2p : a2 ≠ p1 := fun e => hv2.1 (by
      obtain ⟨_, _, hu⟩ := par2 dp1
      have h1 := hu v2 ⟨hv2.2, e ▸ hva2⟩; have h2 := hu bh ⟨dbh, hbp1⟩; exact h1.trans h2.symm)
    rcases eq_or_eq_of_horiz_le_two (by omega : horiz G x 2 ≤ 2) da1 dp1 da2 dp2 ha1p1 ha2p2 with h | h
    · exact ne1 h
    · exact ne2p h
  · have hcard_rem : #(((layer G x 1).erase bh).erase bk) = 1 := by
      have c1 : #((layer G x 1).erase bh) = 2 := by rw [card_erase_of_mem (mem_layer.mpr dbh), cardL1]
      have hbk' : bk ∈ (layer G x 1).erase bh := mem_erase.mpr ⟨Ne.symm hsame, mem_layer.mpr dbk⟩
      rw [card_erase_of_mem hbk', c1]
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #(((layer G x 1).erase bh).erase bk))
    rw [mem_erase, mem_erase, mem_layer] at hv
    have wv := w_of_l1 v hv.2.2 hv.2.1 hv.1
    have tv := no_t0 v wv.1 wv.2
    have idv := H.identity wv.1 wv.2
    have hpne : pk ≠ ph := fun e => hsame (by
      obtain ⟨_, _, hu⟩ := par2 dph
      have h1 := hu bh ⟨dbh, hbh⟩; have h2 := hu bk ⟨dbk, e ▸ hbk⟩; exact h1.trans h2.symm)
    have not_both : ¬(G.dist v h = 3 ∧ G.dist v k = 3) := by
      rintro ⟨vh, vk⟩
      obtain ⟨a1, da1, hva1, ha1ph⟩ := reach3 v h ph hv.2.2 dxh dph hph (fun q dq hq => hph_u q ⟨dq, hq⟩) vh
      obtain ⟨a2, da2, hva2, ha2pk⟩ := reach3 v k pk hv.2.2 dxk dpk hpk (fun q dq hq => hpk_u q ⟨dq, hq⟩) vk
      have ne_pk_a1 : pk ≠ a1 := fun e => hv.1 (by
        obtain ⟨_, _, hu⟩ := par2 dpk
        have h1 := hu v ⟨hv.2.2, e.symm ▸ hva1⟩; have h2 := hu bk ⟨dbk, hbk⟩; exact h1.trans h2.symm)
      rcases eq_or_eq_of_horiz_le_two (by omega : horiz G x 2 ≤ 2) dph da1 dpk da2 ha1ph.symm ha2pk.symm with h | h
      · exact hpne h
      · exact ne_pk_a1 h
    have htle2 : ∑ u ∈ layer G v 3, (G.degree u - 3) ≤ 2 := by
      rw [H.excess_eq v]
      by_cases vh : G.dist v h = 3 <;> by_cases vk : G.dist v k = 3
      · exact absurd ⟨vh, vk⟩ not_both
      · simp [vh, vk]
      · simp [vh, vk]
      · simp [vh, vk]
    have h2v : 2 ≤ horiz G v 2 := by
      rw [H.excess_eq v] at tv
      by_cases vh : G.dist v h = 3
      · obtain ⟨a, da, hva, hap⟩ := reach3 v h ph hv.2.2 dxh dph hph (fun q dq hq => hph_u q ⟨dq, hq⟩) vh
        exact horiz2_at_v v a ph bh hv.2.2 da hva dph hap dbh hbh hv.2.1
      · have vk : G.dist v k = 3 := by by_contra h'; simp [vh, h'] at tv
        obtain ⟨a, da, hva, hap⟩ := reach3 v k pk hv.2.2 dxk dpk hpk (fun q dq hq => hpk_u q ⟨dq, hq⟩) vk
        exact horiz2_at_v v a pk bk hv.2.2 da hva dpk hap dbk hbk hv.1
    omega

/-! ### Consequence of `no_t0` + `no_t2` -/

/-- Once `t = 0` and `t = 2` are excluded, every W-vertex `w` lies at distance exactly `3` from `h`. -/
theorem dist_h_eq_three_of_no_t0_no_t2
    (no_t0 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_t2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {w : V} (hw : 3 ≤ G.dist h w) (hw' : 3 ≤ G.dist k w) : G.dist w h = 3 := by
  have h1 := no_t0 w hw hw'
  have h2 := no_t2 w hw hw'
  rw [H.excess_eq w] at h1 h2
  by_contra hne
  simp only [hne, ↓reduceIte, zero_add] at h1 h2
  split_ifs at h1 h2 <;> omega

/-! ### Analytical exclusion 2: `no_b3_t1` (`b₃ = 1, t = 1` from `no_t0 + no_a2 + no_t2`) -/

/-- **Analytical exclusion 2 (`b₃ = 1, t = 1`).** Assuming `no_t0`, `no_a2`, and `no_t2`, no
W-root `x` has `surplus G x 3 = 1` and `t(x) = 1`. -/
theorem no_b3_t1
    (no_t0 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w → horiz G w 2 = 0)
    (no_t2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {x : V} (hx : 3 ≤ G.dist h x) (hx' : 3 ≤ G.dist k x)
    (hb3 : surplus G x 3 = 1) (ht1 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 1) : False := by
  have hc := H.conn
  have hid := H.identity hx hx'
  have ha2 := no_a2 x hx hx'
  have h1z : horiz G x 1 = 0 := by omega
  have h3z : horiz G x 3 = 0 := by omega
  have hb2 : surplus G x 2 = 0 := by omega
  rw [H.excess_eq x] at ht1
  have dxh : G.dist x h = 3 := by
    by_contra h'; by_cases hk : G.dist x k = 3 <;> simp [h', hk] at ht1
  have dxk : G.dist x k = 4 := by
    have le4 := H.diam.2 x k
    have ne3 : G.dist x k ≠ 3 := by intro h'; simp [dxh, h'] at ht1
    rw [SimpleGraph.dist_comm] at hx'; omega
  have hcub : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  obtain ⟨f, hM⟩ := MergedTree.exists_mtree hc hcub h1z ha2 hb2 H.no4 hb3
  obtain ⟨lh, hlh1, hlh2, hfh⟩ := hM.cover₃ hc dxh
  let b : ℕ := if lh < 17 then 3 else 1
  have hb_lt : b < 4 := by dsimp [b]; split_ifs <;> omega
  have hb_pos : 0 < b := by dsimp [b]; split_ifs <;> omega
  have db : G.dist x (f b) = 1 := by
    rw [hM.dist b (by omega)]; exact MergedTree.lay_one b (by omega) hb_pos hb_lt
  have hxb : G.Adj x (f b) := SimpleGraph.dist_eq_one_iff_adj.mp db
  -- `f b` is at distance ≥ 3 from `k` (since `dist x k = 4`) and ≥ 3 from `h`, yet cannot have dist 3 to `h`!
  have wbk : 3 ≤ G.dist k (f b) := by
    have t := dist_le_dist_add hc x (f b) k
    rw [db] at t; rw [SimpleGraph.dist_comm (u := k)]; omega
  have hreach_no : ¬(G.dist (f b) h ≤ 3) := by
    intro hle
    have hge2 : 2 ≤ G.dist (f b) h := by
      have := dist_le_dist_add hc x (f b) h; omega
    rcases Nat.eq_or_lt_of_le hge2 with hd2 | hgt2
    · obtain ⟨p, hph, hbp⟩ := exists_parent hc (f b) (by omega : 0 < G.dist (f b) h)
      have hbp' : G.Adj (f b) p := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
      have dxp : G.dist x p = 2 := by
        have t1 := dist_adj_le hc x hbp'
        have t2 := dist_adj_le hc x hph.symm
        have hp1 : G.dist x p ≠ 1 := fun e => not_adj_of_horiz_eq_zero h1z db e hbp'
        omega
      obtain ⟨lp, hlp1, hlp2, rfl⟩ := hM.cover₂ hc dxp
      obtain ⟨j1, hj1, hm1, heq1⟩ := hM.nbr b (by omega) (f lp) hbp'
      have ej1 : j1 = lp := hM.inj j1 hj1 lp (by omega) heq1.symm
      rw [ej1] at hm1
      obtain ⟨j2, hj2, hm2, heq2⟩ := hM.nbr lp hlp2 (f lh) (hfh ▸ hph)
      have ej2 : j2 = lh := hM.inj j2 hj2 lh hlh2 heq2.symm
      rw [ej2] at hm2
      have hfin : ∀ u ∈ List.range 21, 10 ≤ u →
          let br := if u < 17 then 3 else 1
          ∀ p ∈ List.range 10, 4 ≤ p →
            ¬(((br, p) ∈ mtree ∨ (p, br) ∈ mtree) ∧ ((p, u) ∈ mtree ∨ (u, p) ∈ mtree)) := by
        decide +kernel
      exact hfin lh (List.mem_range.mpr hlh2) hlh1 lp (List.mem_range.mpr hlp2) hlp1 ⟨hm1, hm2⟩
    · have hd3 : G.dist (f b) h = 3 := by omega
      obtain ⟨p, q, _, hpq, hqh, dp, dq⟩ := dist_three_step_layer3 hc h1z db dxh hd3
      rcases dq with dq2 | dq3
      · exact not_adj_of_horiz_eq_zero ha2 dp dq2 hpq
      · exact not_adj_of_horiz_eq_zero h3z dq3 dxh hqh
  have wbh : 3 ≤ G.dist h (f b) := by rw [SimpleGraph.dist_comm]; omega
  have h3 := H.dist_h_eq_three_of_no_t0_no_t2 no_t0 no_t2 wbh wbk
  exact hreach_no (by omega)

/-! ### Analytical exclusions 3 & 4: `no_t1_b3_eq_0` and `no_t3_same_branch` -/

/-- **Analytical exclusion 3 (`b₃ = 0, t = 1`).** Assuming `no_t0`, `no_a2`, and `no_t2`, no
W-root `x` has `surplus G x 3 = 0` and `t(x) = 1`. -/
theorem no_t1_b3_eq_0
    (no_t0 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_a2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w → horiz G w 2 = 0)
    (no_t2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {x : V} (hx : 3 ≤ G.dist h x) (hx' : 3 ≤ G.dist k x)
    (hb3 : surplus G x 3 = 0) (ht1 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 1) : False := by
  have hc := H.conn
  have ha2 := no_a2 x hx hx'
  have h1z := H.horiz_one_eq_zero hx hx'
  have hb2 := H.surplus_two_eq_zero hx hx'
  rw [H.excess_eq x] at ht1
  have dxh : G.dist x h = 3 := by
    by_contra h'; by_cases hk : G.dist x k = 3 <;> simp [h', hk] at ht1
  have dxk : G.dist x k = 4 := by
    have le4 := H.diam.2 x k
    have ne3 : G.dist x k ≠ 3 := by intro h'; simp [dxh, h'] at ht1
    rw [SimpleGraph.dist_comm] at hx'; omega
  have hcub : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3 := fun {v} dv =>
    H.cubic v (fun e => by subst e; omega) (fun e => by subst e; omega)
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc', -⟩ :=
    exists_three_nbrs (hcub (by rw [SimpleGraph.dist_self]; omega))
  obtain ⟨f, hT, -, -, -⟩ := exists_isTree hc hcub h1z ha2 hb2 hb3 ha hb hc' hab hac hbc
  obtain ⟨lh, hlh1, hlh2, hfh⟩ := hT.cover₃ hc dxh
  have hanc_rng : 1 ≤ anc lh ∧ anc lh ≤ 3 := by
    have := anc_of_three lh hlh2 hlh1; omega
  let b1 : ℕ := if anc lh = 1 then 2 else 1
  let b2 : ℕ := if anc lh = 3 then 2 else 3
  have hb1 : 0 < b1 ∧ b1 < 4 ∧ anc lh ≠ b1 := by dsimp [b1]; split_ifs <;> omega
  have hb2' : 0 < b2 ∧ b2 < 4 ∧ anc lh ≠ b2 := by dsimp [b2]; split_ifs <;> omega
  have hbb : b1 ≠ b2 := by dsimp [b1, b2]; split_ifs <;> omega
  have mk_d3 : ∀ br, 0 < br → br < 4 → anc lh ≠ br → G.dist (f br) (f lh) = 3 := by
    intro br h1 h2 hne
    have dbr : G.dist x (f br) = 1 := by rw [hT.dist br (by omega)]; interval_cases br <;> decide
    have wbh : 3 ≤ G.dist h (f br) := hfh ▸ H.dist_ge_three_of_anc_ne hT h1z h1 h2 hlh1 hlh2 hne
    have wbk : 3 ≤ G.dist k (f br) := by
      have t := dist_le_dist_add hc x (f br) k
      rw [dbr] at t; rw [SimpleGraph.dist_comm (u := k)]; omega
    rw [hfh]
    exact H.dist_h_eq_three_of_no_t0_no_t2 no_t0 no_t2 wbh wbk
  exact H.no_both_see_l3_tree hT h1z ha2 hb1.1 hb1.2.1 hb2'.1 hb2'.2.1 hbb hlh1 hlh2 hb1.2.2 hb2'.2.2
    (mk_d3 b1 hb1.1 hb1.2.1 hb1.2.2) (mk_d3 b2 hb2'.1 hb2'.2.1 hb2'.2.2)

/-- **Analytical exclusion 4 (`b₃ = 0, t = 3`, same branch).** Assuming `no_t0`, `no_a2`, and `no_t2`,
at a rooted tree with `h = f lh` and `k = f lk`, the two hubs must lie in distinct branches. -/
theorem no_t3_same_branch
    (no_t0 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      1 ≤ ∑ u ∈ layer G w 3, (G.degree u - 3))
    (no_t2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w →
      ∑ u ∈ layer G w 3, (G.degree u - 3) ≠ 2)
    {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (h1z : horiz G x 1 = 0) (ha2 : horiz G x 2 = 0)
    {lh lk : ℕ} (hlh1 : 10 ≤ lh) (hlh2 : lh < 22) (hlk1 : 10 ≤ lk) (hlk2 : lk < 22)
    (hfh : f lh = h) (hfk : f lk = k) (hsame : anc lh = anc lk) : False := by
  have hanc_rng : 1 ≤ anc lh ∧ anc lh ≤ 3 := by
    have := anc_of_three lh hlh2 hlh1; omega
  let b1 : ℕ := if anc lh = 1 then 2 else 1
  let b2 : ℕ := if anc lh = 3 then 2 else 3
  have hb1 : 0 < b1 ∧ b1 < 4 ∧ anc lh ≠ b1 := by dsimp [b1]; split_ifs <;> omega
  have hb2' : 0 < b2 ∧ b2 < 4 ∧ anc lh ≠ b2 := by dsimp [b2]; split_ifs <;> omega
  have hbb : b1 ≠ b2 := by dsimp [b1, b2]; split_ifs <;> omega
  have mk_d3 : ∀ br, 0 < br → br < 4 → anc lh ≠ br → G.dist (f br) (f lh) = 3 := by
    intro br h1 h2 hne
    have wbh : 3 ≤ G.dist h (f br) := hfh ▸ H.dist_ge_three_of_anc_ne hT h1z h1 h2 hlh1 hlh2 hne
    have wbk : 3 ≤ G.dist k (f br) :=
      hfk ▸ H.dist_ge_three_of_anc_ne hT h1z h1 h2 hlk1 hlk2 (hsame ▸ hne)
    rw [hfh]
    exact H.dist_h_eq_three_of_no_t0_no_t2 no_t0 no_t2 wbh wbk
  exact H.no_both_see_l3_tree hT h1z ha2 hb1.1 hb1.2.1 hb2'.1 hb2'.2.1 hbb hlh1 hlh2 hb1.2.2 hb2'.2.2
    (mk_d3 b1 hb1.1 hb1.2.1 hb1.2.2) (mk_d3 b2 hb2'.1 hb2'.2.1 hb2'.2.2)

/-! ### Local branch exclusions for `CaseT3` -/

/-- No non-sibling layer-three horizontal edge can lie inside a W-branch (it would create a
layer-two horizontal edge at the branch root, contradicting `no_a2`). -/
theorem no_l3_edge_in_w_branch
    (no_a2 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w → horiz G w 2 = 0)
    {x : V} {f : ℕ → V} (hT : IsTree G x f)
    {u v : ℕ} (hu : 10 ≤ u) (huv : u < v) (hv : v < 22)
    (hanc : anc u = anc v) (huv_adj : G.Adj (f u) (f v))
    (wh : 3 ≤ G.dist h (f (anc u))) (wk : 3 ≤ G.dist k (f (anc u))) : False := by
  have hc := H.conn
  have du : G.dist (f (anc u)) (f u) = 2 := hT.dist_anc hc hu (by omega)
  have dv : G.dist (f (anc u)) (f v) = 2 := hanc ▸ hT.dist_anc hc (by omega) hv
  exact not_adj_of_horiz_eq_zero (no_a2 (f (anc u)) wh wk) du dv huv_adj

/-- No rim fold can lie inside a W-branch once `b₃ = 0` holds at every W-root. -/
theorem no_fold_in_w_branch
    (no_b3 : ∀ w : V, 3 ≤ G.dist h w → 3 ≤ G.dist k w → surplus G w 3 = 0)
    {x : V} {f : ℕ → V} (hT : IsTree G x f)
    (b2 : surplus G x 2 = 0) (b3 : surplus G x 3 = 0)
    {r : V} (dr : G.dist x r = 4) {u v : ℕ}
    (hu : 10 ≤ u) (huv : u < v) (hv : v < 22)
    (aru : G.Adj r (f u)) (arv : G.Adj r (f v))
    (wh : 3 ≤ G.dist h (f (anc u))) (wk : 3 ≤ G.dist k (f (anc u))) : False := by
  have hs := H.one_le_surplus_of_fold hT b2 b3 dr hu huv hv aru arv
  have hz := no_b3 (f (anc u)) wh wk
  omega

end Hyp

end MathProofs.ErdosGyarfas.DiameterFour.MixedHub43
