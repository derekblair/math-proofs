import MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41.Chart

/-!
# A single hub at order 41, far `C₆`: fold normalization and chart labelling

In a merged tree (`MergedTree.IsMTree`) at order `41`, the unique rim fold `r` (`b₄ = 1`) has two
distinct parents `f i, f j` in layer three (`10 ≤ i, j < 21`). Neither parent can be the merged
vertex `10` (otherwise a prefix of `10` in a branch different from `j` closes a `C₈`), and the
parents must lie in the same first branch below different vertices of layer two (otherwise a `C₈`
or a `C₄`). Under the merged-tree automorphisms (`mswap12`, `mswap5`, `mswap8`, `mswap9`), any
such pair normalizes to `(11, 12)` or `(17, 19)`. `exists_labels` then builds the chart labelling
`g : ℕ → V` for `E u v`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41

open SimpleGraph Finset MergedTree

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Automorphisms of the merged tree -/

/-- An automorphism of the merged tree `mtree` on labels `0, …, 20`: it fixes `0` and `10`,
preserves `{4, 6}`, layers, and `mtree` edges (as unordered pairs), and is a bijection on
`0, …, 20`. -/
def IsMAut (σ : ℕ → ℕ) : Prop :=
  σ 0 = 0 ∧ σ 10 = 10 ∧
  ((σ 4 = 4 ∧ σ 6 = 6) ∨ (σ 4 = 6 ∧ σ 6 = 4)) ∧
  (∀ i ∈ List.range 21, σ i < 21 ∧ mlayer (σ i) = mlayer i) ∧
  (∀ i ∈ List.range 21, ∀ j ∈ List.range 21, σ i = σ j → i = j) ∧
  (∀ j ∈ List.range 21, ∃ i ∈ List.range 21, σ i = j) ∧
  (∀ i ∈ List.range 21, ∀ j ∈ List.range 21,
    ((i, j) ∈ mtree ∨ (j, i) ∈ mtree) ↔ ((σ i, σ j) ∈ mtree ∨ (σ j, σ i) ∈ mtree))

instance (σ : ℕ → ℕ) : Decidable (IsMAut σ) := by unfold IsMAut; infer_instance

/-- Swap branches `1` and `2` of the merged tree (fixing `0, 3, 8, 9, 10, 17..20`). -/
def mswap12 (i : ℕ) : ℕ :=
  match i with
  | 1 => 2 | 2 => 1
  | 4 => 6 | 6 => 4
  | 5 => 7 | 7 => 5
  | 11 => 14 | 14 => 11
  | 12 => 15 | 15 => 12
  | 13 => 16 | 16 => 13
  | k => k

/-- Swap the two children `12` and `13` of `5`. -/
def mswap5 (i : ℕ) : ℕ := if i = 12 then 13 else if i = 13 then 12 else i

/-- Swap the two children `17` and `18` of `8`. -/
def mswap8 (i : ℕ) : ℕ := if i = 17 then 18 else if i = 18 then 17 else i

/-- Swap the two children `19` and `20` of `9`. -/
def mswap9 (i : ℕ) : ℕ := if i = 19 then 20 else if i = 20 then 19 else i

theorem isMAut_id : IsMAut id := by decide +kernel
theorem isMAut_mswap12 : IsMAut mswap12 := by decide +kernel
theorem isMAut_mswap5 : IsMAut mswap5 := by decide +kernel
theorem isMAut_mswap8 : IsMAut mswap8 := by decide +kernel
theorem isMAut_mswap9 : IsMAut mswap9 := by decide +kernel

theorem isMAut_comp {σ τ : ℕ → ℕ} (hσ : IsMAut σ) (hτ : IsMAut τ) : IsMAut (σ ∘ τ) := by
  obtain ⟨s0, s10, s46, sl, si, ss, se⟩ := hσ
  obtain ⟨t0, t10, t46, tl, ti, ts, te⟩ := hτ
  have mem21 : ∀ {k}, k < 21 → k ∈ List.range 21 := fun h => List.mem_range.mpr h
  refine ⟨by simp [t0, s0], by simp [t10, s10], ?_, fun i hi => ?_, fun i hi j hj e => ?_,
    fun j hj => ?_, fun i hi j hj => ?_⟩
  · rcases t46 with ⟨e4, e6⟩ | ⟨e4, e6⟩ <;> rcases s46 with ⟨f4, f6⟩ | ⟨f4, f6⟩
    · exact Or.inl ⟨by simp [e4, f4], by simp [e6, f6]⟩
    · exact Or.inr ⟨by simp [e4, f4], by simp [e6, f6]⟩
    · exact Or.inr ⟨by simp [e4, f6], by simp [e6, f4]⟩
    · exact Or.inl ⟨by simp [e4, f6], by simp [e6, f4]⟩
  · obtain ⟨h1, h2⟩ := tl i hi
    obtain ⟨k1, k2⟩ := sl (τ i) (mem21 h1)
    exact ⟨k1, k2.trans h2⟩
  · exact ti i hi j hj (si _ (mem21 (tl i hi).1) _ (mem21 (tl j hj).1) e)
  · obtain ⟨k, hk, rfl⟩ := ss j hj
    obtain ⟨i, hi, rfl⟩ := ts k hk
    exact ⟨i, hi, rfl⟩
  · exact (te i hi j hj).trans (se _ (mem21 (tl i hi).1) _ (mem21 (tl j hj).1))

omit [Fintype V] [DecidableRel G.Adj] in
/-- Composing a merged-tree labelling with a merged-tree automorphism yields another merged-tree
labelling. -/
theorem isMTree_comp {x : V} {f : ℕ → V} (hM : IsMTree G x f) {σ : ℕ → ℕ} (hσ : IsMAut σ) :
    IsMTree G x (f ∘ σ) := by
  obtain ⟨s0, s10, s46, sl, si, ss, se⟩ := hσ
  have mem21 : ∀ {k}, k < 21 → k ∈ List.range 21 := fun h => List.mem_range.mpr h
  have sl' : ∀ i < 21, σ i < 21 ∧ mlayer (σ i) = mlayer i := fun i hi => sl i (mem21 hi)
  have si' : ∀ i < 21, ∀ j < 21, σ i = σ j → i = j :=
    fun i hi j hj e => si i (mem21 hi) j (mem21 hj) e
  have ss' : ∀ j < 21, ∃ i < 21, σ i = j := fun j hj => by
    obtain ⟨i, hi, e⟩ := ss j (mem21 hj)
    exact ⟨i, List.mem_range.mp hi, e⟩
  have se' : ∀ i < 21, ∀ j < 21, ((i, j) ∈ mtree ∨ (j, i) ∈ mtree) ↔
      ((σ i, σ j) ∈ mtree ∨ (σ j, σ i) ∈ mtree) :=
    fun i hi j hj => se i (mem21 hi) j (mem21 hj)
  have hadj_mtree : ∀ a < 21, ∀ b < 21, ((a, b) ∈ mtree ∨ (b, a) ∈ mtree) → G.Adj (f a) (f b) := by
    intro a ha b hb h
    rcases h with h | h
    · obtain ⟨-, -, hp⟩ := mtree_spec (a, b) h
      rcases hp with e | hp
      · rcases Prod.mk.inj e with ⟨rfl, rfl⟩; exact hM.adj₂
      · change a = mpar b at hp; rw [hp]; exact hM.adj b (mtree_pos (a, b) h) hb
    · obtain ⟨-, -, hp⟩ := mtree_spec (b, a) h
      rcases hp with e | hp
      · rcases Prod.mk.inj e with ⟨rfl, rfl⟩; exact hM.adj₂.symm
      · change b = mpar a at hp; rw [hp]; exact (hM.adj a (mtree_pos (b, a) h) ha).symm
  refine ⟨by simp [s0, hM.root], fun i h0 hi => ?_, ?_, fun i hi => ?_, fun i hi w hw => ?_,
    fun i hi j hj e => ?_, fun i hi hi' w hw hw2 => ?_, fun w hw hw2 => ?_⟩
  · have hmp : mpar i < 21 := by have := mpar_lt i hi h0; omega
    have hm := (se' (mpar i) hmp i hi).mp (Or.inl (mem_mtree i hi h0))
    exact hadj_mtree _ (sl' _ hmp).1 _ (sl' i hi).1 hm
  · have hm := (se' 6 (by decide) 10 (by decide)).mp (Or.inl mem_mtree_six_ten)
    exact hadj_mtree _ (sl' 6 (by decide)).1 _ (sl' 10 (by decide)).1 hm
  · change G.dist x (f (σ i)) = mlayer i
    rw [hM.dist (σ i) (sl' i hi).1, (sl' i hi).2]
  · have hsi : σ i < 10 := by
      have h1 := (sl' i (by omega)).1
      have h2 := (sl' i (by omega)).2
      have h3 : mlayer i ≤ 2 := by interval_cases i <;> decide
      by_contra hge
      have h4 := lay_three (σ i) h1 (by omega)
      omega
    obtain ⟨k, hk, hmk, hw'⟩ := hM.nbr (σ i) hsi w hw
    obtain ⟨j, hj, rfl⟩ := ss' k hk
    exact ⟨j, hj, (se' i (by omega) j hj).mpr hmk, hw'⟩
  · exact si' i hi j hj (hM.inj _ (sl' i hi).1 _ (sl' j hj).1 e)
  · have hsi11 : 11 ≤ σ i := by
      have h1 := (sl' i hi').1
      have h2 := (sl' i hi').2
      have h3 := lay_three i hi' (by omega)
      have h10 : 10 ≤ σ i := (lay_three_iff (σ i) h1).mp (h2.trans h3)
      have hne10 : σ i ≠ 10 := fun e => by
        have := si' i hi' 10 (by decide) (e.trans s10.symm); omega
      omega
    have hw' := hM.up (σ i) hsi11 (sl' i hi').1 w hw hw2
    have hmp : mpar i < 21 := by have := mpar_lt i hi' (by omega); omega
    have hm := (se' (mpar i) hmp i hi').mp (Or.inl (mem_mtree i hi' (by omega)))
    have hpar_eq : σ (mpar i) = mpar (σ i) := by
      rcases hm with hm | hm
      · obtain ⟨-, -, hp⟩ := mtree_spec _ hm
        rcases hp with e | hp
        · have : σ i = 10 := congrArg Prod.snd e; omega
        · exact hp
      · have h1 := (mtree_spec _ hm).1
        have h3 := (sl' (mpar i) hmp).2
        have h4 := mlayer_par i hi' (by omega)
        have h5 := lay_three i hi' (by omega)
        have h6 : σ (mpar i) < 10 := by
          by_contra hge; have := lay_three (σ (mpar i)) (sl' (mpar i) hmp).1 (by omega); omega
        omega
    exact hw'.trans (congrArg f hpar_eq.symm)
  · change G.Adj (f (σ 10)) w at hw
    rw [s10] at hw
    rcases hM.two w hw hw2 with rfl | rfl <;> rcases s46 with ⟨e4, e6⟩ | ⟨e4, e6⟩
    · exact Or.inl (by change f 4 = f (σ 4); rw [e4])
    · exact Or.inr (by change f 4 = f (σ 6); rw [e6])
    · exact Or.inr (by change f 6 = f (σ 6); rw [e6])
    · exact Or.inl (by change f 6 = f (σ 4); rw [e4])

/-! ### Fold parent constraints and normalization -/

private theorem manc_props : ∀ k < 21, 11 ≤ k → 0 < manc k ∧ manc k < 4 ∧ mpar (manc k) = 0 := by
  decide

omit [Fintype V] [DecidableRel G.Adj] in
private theorem adj_root_manc {x : V} {f : ℕ → V} (hM : IsMTree G x f) {k : ℕ}
    (hk : 11 ≤ k) (hk' : k < 21) : G.Adj x (f (manc k)) := by
  obtain ⟨hpos, hlt, hp0⟩ := manc_props k hk' hk
  have h := hM.adj (manc k) hpos (by omega)
  rw [hp0, hM.root] at h
  exact h

/-- The merged vertex `10` cannot be a parent of a rim fold: using its prefix in the branch
not containing the other parent closes a `C₈`. -/
theorem fold_ne_ten {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h) (hM : IsMTree G x f)
    {r : V} (dr : G.dist x r = 4) {j : ℕ} (hj : 11 ≤ j) (hj' : j < 21)
    (a10 : G.Adj r (f 10)) (aj : G.Adj r (f j)) : False := by
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have d1 : G.dist x (f 1) = 1 := hM.dist 1 (by decide)
  have d2 : G.dist x (f 2) = 1 := hM.dist 2 (by decide)
  have d4 : G.dist x (f 4) = 2 := hM.dist 4 (by decide)
  have d6 : G.dist x (f 6) = 2 := hM.dist 6 (by decide)
  have d10 : G.dist x (f 10) = 3 := hM.dist_three (by decide) (by decide)
  have dj : G.dist x (f j) = 3 := hM.dist_three (by omega) hj'
  have dpj : G.dist x (f (mpar j)) = 2 := hM.dist_par hj hj'
  have daj : G.dist x (f (manc j)) = 1 := hM.dist_anc hj hj'
  have x1 : G.Adj x (f 1) := hM.root ▸ hM.adj 1 (by decide) (by decide)
  have x2 : G.Adj x (f 2) := hM.root ▸ hM.adj 2 (by decide) (by decide)
  have a14 : G.Adj (f 1) (f 4) := hM.adj 4 (by decide) (by decide)
  have a26 : G.Adj (f 2) (f 6) := hM.adj 6 (by decide) (by decide)
  have a410 : G.Adj (f 4) (f 10) := hM.adj 10 (by decide) (by decide)
  have a610 : G.Adj (f 6) (f 10) := hM.adj₂
  have xaj : G.Adj x (f (manc j)) := adj_root_manc hM hj hj'
  have aaj : G.Adj (f (manc j)) (f (mpar j)) := hM.adj_anc hj hj'
  have apj : G.Adj (f (mpar j)) (f j) := hM.adj_par (by omega) hj'
  have h10j : f 10 ≠ f j := hM.ne (by decide) hj' (by omega)
  have hmpj : mpar j < 10 := mpar_lt j hj' (by omega)
  have hajlt : manc j < 4 := anc_lt j hj'
  by_cases hb1 : manc j = 1
  · have n2a : f 2 ≠ f (manc j) := hM.ne (by decide) (by omega) (by omega)
    have n6p : f 6 ≠ f (mpar j) := hM.ne (by decide) (by omega) (by
      have := par_anc j hj' hj; intro e; rw [← e] at this; rw [hb1] at this; simp [mpar] at this)
    exact C.no8 (hasCycleOfLength_eight x2 a26 a610 a10.symm aj apj.symm aaj.symm xaj.symm
      (by nodup_by neq_at (G.dist x)))
  · have n1a : f 1 ≠ f (manc j) := hM.ne (by decide) (by omega) (by omega)
    have n4p : f 4 ≠ f (mpar j) := hM.ne (by decide) (by omega) (by
      have := par_anc j hj' hj; intro e; rw [← e] at this; simp [mpar] at this; omega)
    exact C.no8 (hasCycleOfLength_eight x1 a14 a410 a10.symm aj apj.symm aaj.symm xaj.symm
      (by nodup_by neq_at (G.dist x)))

/-- The two parents of a rim fold in a merged tree are ordinary layer-three labels in the same
first branch below different vertices of layer two. -/
theorem fold_labels_mtree {h x : V} {f : ℕ → V} (C : SingleHubCore.Core G h) (hM : IsMTree G x f)
    {r : V} (dr : G.dist x r = 4) {i j : ℕ} (hi : 10 ≤ i) (hi' : i < 21) (hj : 10 ≤ j)
    (hj' : j < 21) (hij : i ≠ j) (ai : G.Adj r (f i)) (aj : G.Adj r (f j)) :
    11 ≤ i ∧ 11 ≤ j ∧ manc i = manc j ∧ mpar i ≠ mpar j := by
  have hi11 : 11 ≤ i := by
    by_contra h10; have : i = 10 := by omega
    subst this; exact fold_ne_ten C hM dr (by omega) hj' ai aj
  have hj11 : 11 ≤ j := by
    by_contra h10; have : j = 10 := by omega
    subst this; exact fold_ne_ten C hM dr hi11 hi' aj ai
  refine ⟨hi11, hj11, ?_, ?_⟩
  · by_contra hne
    have dx : G.dist x x = 0 := SimpleGraph.dist_self
    have di : G.dist x (f i) = 3 := hM.dist_three (by omega) hi'
    have dj : G.dist x (f j) = 3 := hM.dist_three (by omega) hj'
    have dpi : G.dist x (f (mpar i)) = 2 := hM.dist_par hi11 hi'
    have dpj : G.dist x (f (mpar j)) = 2 := hM.dist_par hj11 hj'
    have dai : G.dist x (f (manc i)) = 1 := hM.dist_anc hi11 hi'
    have daj : G.dist x (f (manc j)) = 1 := hM.dist_anc hj11 hj'
    have xai := adj_root_manc hM hi11 hi'
    have xaj := adj_root_manc hM hj11 hj'
    have aai := hM.adj_anc hi11 hi'
    have aaj := hM.adj_anc hj11 hj'
    have api := hM.adj_par (by omega) hi'
    have apj := hM.adj_par (by omega) hj'
    have nij : f i ≠ f j := hM.ne hi' hj' hij
    have npp : f (mpar i) ≠ f (mpar j) := hM.ne (by have := mpar_lt i hi' (by omega); omega)
      (by have := mpar_lt j hj' (by omega); omega) (fun e => by
        have h1 := par_anc i hi' hi11; have h2 := par_anc j hj' hj11; rw [e] at h1; omega)
    have naa : f (manc i) ≠ f (manc j) :=
      hM.ne (by have := anc_lt i hi'; omega) (by have := anc_lt j hj'; omega) hne
    exact C.no8 (hasCycleOfLength_eight xai aai api ai.symm aj apj.symm aaj.symm xaj.symm
      (by nodup_by neq_at (G.dist x)))
  · intro hp
    have api := hM.adj_par (by omega) hi'
    have apj := hM.adj_par (by omega) hj'
    rw [← hp] at apj
    have dpi := hM.dist_par hi11 hi'
    exact C.no4 (hasCycleOfLength_four ai api.symm apj aj.symm
      (ne_of_apply_ne (G.dist x) (by omega)) (hM.ne hi' hj' hij))

/-- Normalize any valid fold parent pair `(i, j)` in the merged tree to `(11, 12)` or `(17, 19)`. -/
theorem normalize_mfold {i j : ℕ} (hi : 11 ≤ i) (hi' : i < 21) (hj : 11 ≤ j) (hj' : j < 21)
    (ha : manc i = manc j) (hp : mpar i ≠ mpar j) :
    ∃ σ : ℕ → ℕ, IsMAut σ ∧
      (((σ 11 = i ∧ σ 12 = j) ∨ (σ 11 = j ∧ σ 12 = i)) ∨
        ((σ 17 = i ∧ σ 19 = j) ∨ (σ 17 = j ∧ σ 19 = i))) := by
  interval_cases i <;> interval_cases j
  all_goals first
    | (exfalso; revert ha hp; decide)
    | exact ⟨id, isMAut_id, by decide⟩
    | exact ⟨mswap5, isMAut_mswap5, by decide⟩
    | exact ⟨mswap12, isMAut_mswap12, by decide⟩
    | exact ⟨mswap12 ∘ mswap5, isMAut_comp isMAut_mswap12 isMAut_mswap5, by decide⟩
    | exact ⟨mswap8, isMAut_mswap8, by decide⟩
    | exact ⟨mswap9, isMAut_mswap9, by decide⟩
    | exact ⟨mswap8 ∘ mswap9, isMAut_comp isMAut_mswap8 isMAut_mswap9, by decide⟩

/-! ### Chart labelling -/

/-- Label the order-41 merged-tree chart `E u v` (for `(u, v) = (11, 12)` or `(17, 19)`) given
the merged tree `hM`, `horiz₃ = 0`, and a rim vertex `r` adjacent to `f u` and `f v`. -/
theorem exists_labels {h x : V} (C : SingleHubCore.Core G h) (hx : G.dist h x = 4)
    {f : ℕ → V} (hM : IsMTree G x f) (h3 : horiz G x 3 = 0)
    {u v : ℕ} (huv : (u = 11 ∧ v = 12) ∨ (u = 17 ∧ v = 19))
    {r : V} (dr : G.dist x r = 4) (aru : G.Adj r (f u)) (arv : G.Adj r (f v)) :
    ∃ g : ℕ → V, (∀ i < 21, g i = f i) ∧ (∀ e ∈ E u v, e.1 < 41 ∧ e.2 < 41) ∧
      (∀ e ∈ E u v, G.Adj (g e.1) (g e.2)) ∧
      (∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E u v ∨ (j, i) ∈ E u v) ∧ w = g j) ∧
      (∀ i < 41, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) ∧
      (∀ w, G.dist x w = 4 → ∃ i, 21 ≤ i ∧ i < 41 ∧ g i = w) := by
  classical
  have hc := C.conn
  have cub : ∀ l < 21, G.degree (f l) = 3 := fun l hl => hM.cubic C hx hl
  have huv_info : 11 ≤ u ∧ u < 21 ∧ 11 ≤ v ∧ v < 21 ∧ u ≠ v := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hlen : (freshSlots v).length = 20 := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact length_freshSlots_12
    · exact length_freshSlots_19
  have rim_exists (l : ℕ) : ∃ q : ℕ → V,
      (10 ≤ l → l < 21 → ∀ j < slotCount l, G.Adj (f l) (q j) ∧ G.dist x (q j) = 4) ∧
      (10 ≤ l → l < 21 → ∀ w, G.Adj (f l) w → G.dist x w = 4 →
        ∃ j < slotCount l, w = q j) ∧
      ((l = u ∨ l = v) → q 0 = r) := by
    by_cases hl : 10 ≤ l ∧ l < 21
    · obtain ⟨hl, hl'⟩ := hl
      by_cases h10 : l = 10
      · subst h10
        obtain ⟨s, as, ds, cl10⟩ := hM.rim_ten hc (cub 10 (by decide)) h3
        refine ⟨fun _ => s, fun _ _ j hj => ?_, fun _ _ w hw hw4 => ?_, fun h => by omega⟩
        · have : j = 0 := by simp [slotCount] at hj; omega
          subst this; exact ⟨as, ds⟩
        · rcases cl10 w hw with e | e | e
          · rw [e] at hw4
            have := (hM.dist 4 (by decide)).trans (lay_two 4 (by decide) (by decide) (by decide))
            omega
          · rw [e] at hw4
            have := (hM.dist 6 (by decide)).trans (lay_two 6 (by decide) (by decide) (by decide))
            omega
          · exact ⟨0, by simp [slotCount], e⟩
      · obtain ⟨s, s', as, as', ds, ds', cll⟩ := hM.rim_two hc (by omega) hl' (cub l hl') h3
        have hs : slotCount l = 2 := by simp [slotCount, h10]
        by_cases hfold : l = u ∨ l = v
        · have arl : G.Adj (f l) r := by
            rcases hfold with rfl | rfl
            · exact aru.symm
            · exact arv.symm
          have hr_in : r = s ∨ r = s' := by
            rcases cll r arl with e | e | e
            · rw [e] at dr; have := hM.dist_par (by omega) hl'; omega
            · exact Or.inl e
            · exact Or.inr e
          rcases hr_in with rfl | rfl
          · refine ⟨fun j => if j = 0 then r else s', fun _ _ j hj => ?_, fun _ _ w hw hw4 => ?_,
              fun _ => rfl⟩
            · rw [hs] at hj; interval_cases j
              · exact ⟨as, ds⟩
              · exact ⟨as', ds'⟩
            · rcases cll w hw with e | e | e
              · rw [e] at hw4; have := hM.dist_par (by omega) hl'; omega
              · exact ⟨0, by simp [slotCount, h10], e⟩
              · exact ⟨1, by simp [slotCount, h10], e⟩
          · refine ⟨fun j => if j = 0 then r else s, fun _ _ j hj => ?_, fun _ _ w hw hw4 => ?_,
              fun _ => rfl⟩
            · rw [hs] at hj; interval_cases j
              · exact ⟨as', ds'⟩
              · exact ⟨as, ds⟩
            · rcases cll w hw with e | e | e
              · rw [e] at hw4; have := hM.dist_par (by omega) hl'; omega
              · exact ⟨1, by simp [slotCount, h10], e⟩
              · exact ⟨0, by simp [slotCount, h10], e⟩
        · refine ⟨fun j => if j = 0 then s else s', fun _ _ j hj => ?_, fun _ _ w hw hw4 => ?_,
            fun h => (hfold h).elim⟩
          · rw [hs] at hj; interval_cases j
            · exact ⟨as, ds⟩
            · exact ⟨as', ds'⟩
          · rcases cll w hw with e | e | e
            · rw [e] at hw4; have := hM.dist_par (by omega) hl'; omega
            · exact ⟨0, by simp [slotCount, h10], e⟩
            · exact ⟨1, by simp [slotCount, h10], e⟩
    · exact ⟨fun _ => r, fun h1 h2 => (hl ⟨h1, h2⟩).elim, fun h1 h2 => (hl ⟨h1, h2⟩).elim,
        fun _ => rfl⟩
  choose R hRadj hRcl hRfold using rim_exists
  have hRu : R u 0 = r := hRfold u (Or.inl rfl)
  have hRv : R v 0 = r := hRfold v (Or.inr rfl)
  let g : ℕ → V := fun k =>
    if k < 21 then f k else
      let s := (freshSlots v).getD (k - 21) (10, 0)
      R s.1 s.2
  have hg_tree : ∀ i < 21, g i = f i := fun i hi => by simp [g, hi]
  have hg_slot {s : ℕ × ℕ} (hs : s ∈ freshSlots v) :
      g (21 + (freshSlots v).idxOf s) = R s.1 s.2 := by
    simp [g, List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]
  have hg_rim {l j : ℕ} (hl : 10 ≤ l) (hl' : l < 21) (hj : j < slotCount l) :
      g (rimLabel u v l j) = R l j := by
    have hs := rimSource_mem (by omega) huv_info.2.1 huv_info.2.2.2.2 hl hl' hj
    unfold rimLabel
    rw [hg_slot hs]
    by_cases hre : l = v ∧ j = 0
    · obtain ⟨hlv, hj0⟩ := hre
      rw [hlv, hj0]
      simp only [rimSource, and_self, ↓reduceIte]
      rw [hRu, hRv]
    · simp [rimSource, hre]
  have hErange : ∀ e ∈ E u v, e.1 < 41 ∧ e.2 < 41 := by
    intro e he
    rcases List.mem_append.mp he with ht | hx'
    · obtain ⟨h12, h21, -⟩ := mtree_spec e ht
      exact ⟨by omega, by omega⟩
    · obtain ⟨l, hl, hx'⟩ := List.mem_flatMap.mp hx'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨h1, h2⟩ := mem_parents_iff.mp hl
      exact ⟨by omega, rimLabel_lt huv h1 h2 (List.mem_range.mp hj)⟩
  have hE : ∀ e ∈ E u v, G.Adj (g e.1) (g e.2) := by
    intro e he
    rcases List.mem_append.mp he with ht | hx'
    · obtain ⟨-, h21, hp⟩ := mtree_spec e ht
      have h0 : 0 < e.2 := mtree_pos e ht
      have hmp : mpar e.2 < 21 := by have := mpar_lt e.2 h21 h0; omega
      rcases hp with rfl | hp
      · rw [hg_tree 6 (by decide), hg_tree 10 (by decide)]; exact hM.adj₂
      · rw [hp, hg_tree e.2 h21, hg_tree _ hmp]; exact hM.adj e.2 h0 h21
    · obtain ⟨l, hl, hx'⟩ := List.mem_flatMap.mp hx'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨h1, h2⟩ := mem_parents_iff.mp hl
      rw [hg_tree l h2, hg_rim h1 h2 (List.mem_range.mp hj)]
      exact (hRadj l h1 h2 j (List.mem_range.mp hj)).1
  have hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w →
      ∃ j, ((i, j) ∈ E u v ∨ (j, i) ∈ E u v) ∧ w = g j := by
    intro i hi w hw
    simp only [cl, List.mem_range] at hi
    by_cases hi10 : i < 10
    · rw [hg_tree i (by omega)] at hw
      obtain ⟨j, hj, hp, hw'⟩ := hM.nbr i hi10 w hw
      refine ⟨j, hp.imp (fun h => List.mem_append_left _ h) (fun h => List.mem_append_left _ h), ?_⟩
      rw [hg_tree j hj]; exact hw'
    · rw [hg_tree i hi] at hw
      have hi3 : G.dist x (f i) = 3 := hM.dist_three (by omega) hi
      by_cases hd2 : G.dist x w = 2
      · by_cases hi10' : i = 10
        · subst hi10'
          rcases hM.two w hw hd2 with e | e
          · refine ⟨4, Or.inr (List.mem_append_left _ (mem_mtree 10 (by decide) (by decide))), ?_⟩
            rw [hg_tree 4 (by decide)]; exact e
          · refine ⟨6, Or.inr (List.mem_append_left _ mem_mtree_six_ten), ?_⟩
            rw [hg_tree 6 (by decide)]; exact e
        · have hmp : mpar i < 21 := by have := mpar_lt i hi (by omega); omega
          refine ⟨mpar i, Or.inr (List.mem_append_left _ (mem_mtree i hi (by omega))), ?_⟩
          rw [hg_tree _ hmp]; exact hM.up i (by omega) hi w hw hd2
      · have hd3 : G.dist x w ≠ 3 := fun hd3 => not_adj_of_horiz_eq_zero h3 hi3 hd3 hw
        have hd4 : G.dist x w = 4 := by
          have e0 := dist_adj_le hc x hw.symm
          have e1 := dist_adj_le hc x hw
          omega
        obtain ⟨j, hj, hw'⟩ := hRcl i (by omega) hi w hw hd4
        refine ⟨rimLabel u v i j, Or.inl (List.mem_append_right _ (mem_X (by omega) hi hj)), ?_⟩
        rw [hg_rim (by omega) hi hj]; exact hw'
  have hfar : ∀ i < 41, i ∉ cl → 4 ≤ G.dist (g 0) (g i) := by
    intro i hi hni
    simp only [cl, List.mem_range, not_lt] at hni
    have hg0 : g 0 = x := by rw [hg_tree 0 (by decide), hM.root]
    rw [hg0]
    simp only [g, show ¬ i < 21 by omega, ↓reduceIte]
    have hk : i - 21 < (freshSlots v).length := by rw [hlen]; omega
    have he := List.getElem?_eq_getElem hk
    have hsd : (freshSlots v).getD (i - 21) (10, 0) = (freshSlots v)[i - 21] := by
      simp [List.getD_eq_getElem?_getD, he]
    rw [hsd]
    have hs : (freshSlots v)[i - 21] ∈ freshSlots v := List.getElem_mem hk
    rcases hpair : (freshSlots v)[i - 21] with ⟨l', j'⟩
    rw [hpair] at hs
    obtain ⟨h1, h2, hj, -⟩ := mem_freshSlots_iff.mp hs
    rw [(hRadj l' h1 h2 j' hj).2]
  have hsurj : ∀ w, G.dist x w = 4 → ∃ i, 21 ≤ i ∧ i < 41 ∧ g i = w := by
    intro w hw
    obtain ⟨p, hpw, hp⟩ := exists_parent hc x (by omega : 0 < G.dist x w)
    obtain ⟨l, hl, hl', rfl⟩ := hM.cover₃ hc (by omega : G.dist x p = 3)
    obtain ⟨j, hj, hw'⟩ := hRcl l hl hl' w hpw hw
    exact ⟨rimLabel u v l j, rimLabel_ge u v l j, rimLabel_lt huv hl hl' hj,
      by rw [hg_rim hl hl' hj]; exact hw'.symm⟩
  exact ⟨g, hg_tree, hErange, hE, hCl, hfar, hsurj⟩

end MathProofs.ErdosGyarfas.DiameterFour.SingleHubHex41
