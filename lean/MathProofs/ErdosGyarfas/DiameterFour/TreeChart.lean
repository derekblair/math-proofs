import MathProofs.ErdosGyarfas.DiameterFour.RootedTree

/-!
# Generic rooted-tree charts with arbitrary layer-three excess, horizontal edges, and rim folds

Given a rooted tree `IsTree G x f` on labels `0..21` (`RootedTree`), any specification of:

* `near : List (ℕ × ℕ)`: degree excess `(l, d - 3)` on layer-three labels `10..21`;
* `hor : List (ℕ × ℕ)`: unordered horizontal edges `(a, b)` with `10 ≤ a < b < 22`;
* `folds : List (ℕ × ℕ)`: unordered rim-fold parent pairs `(u, v)` with `10 ≤ u < v < 22`,
  `anc u = anc v`, and `par u ≠ par v`;

defines a concrete chart edge list `TreeChart.E near hor folds` on `n` vertices where:

* `0..21` are the closed labels (`cl := List.range 22`),
* `22..22 + folds.length - 1` are the fold rim vertices (one per entry of `folds`),
* `22 + folds.length..n - 1` are the unique-parent rim vertices (`freshSlots`).

`exists_labels` builds the labelling `g : ℕ → V` satisfying the hypotheses of
`Completion.false_of_labelling` and tracking the branch `rimBranch` of every rim vertex.
This single chart engine serves both `TwoDegreeFour42` (`n = 42`) and `MixedHub45` (`n = 45`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.TreeChart

open SimpleGraph Finset RootedTree

universe u

/-- Layer-three labels `10..21`. -/
def parents : List ℕ := (List.range 12).map (· + 10)

/-- The closed labels `0..21`. -/
def cl : List ℕ := List.range 22

/-- Total declared degree excess at label `l` from `near`. -/
def excessOf (near : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  ((near.filter fun e => e.1 = l).map Prod.snd).sum

/-- Number of pairs in `es` incident to `l` (for pairs with `e.1 < e.2`). -/
def pairDeg (es : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  (es.filter fun e => e.1 = l ∨ e.2 = l).length

/-- Number of unique-parent rim children of layer-three label `l`. -/
def freshCap (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  2 + excessOf near l - pairDeg hor l - pairDeg folds l

/-- Ordered list of `(parent, slotIndex)` pairs for unique-parent rim vertices. -/
def freshSlots (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  parents.flatMap fun l => (List.range (freshCap near hor folds l)).map (l, ·)

/-- Rim edges from fold vertices `22..22 + folds.length - 1`. -/
def foldEdges (folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  folds.zipIdx.flatMap fun ⟨(u, v), k⟩ => [(u, 22 + k), (v, 22 + k)]

/-- Rim edges from fresh (unique-parent) vertices `22 + folds.length..`. -/
def freshEdges (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (freshSlots near hor folds).zipIdx.map fun ⟨(l, _), k⟩ => (l, 22 + folds.length + k)

/-- Full chart edge list. -/
def E (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  tree ++ hor ++ foldEdges folds ++ freshEdges near hor folds

/-- The first-neighbor branch (`1`, `2`, or `3`) of a vertex label `k`. -/
def rimBranch (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  if k < 22 then anc k
  else if k - 22 < folds.length then anc (folds.getD (k - 22) (10, 10)).1
  else anc ((freshSlots near hor folds).getD (k - 22 - folds.length) (10, 0)).1

/-- All rim labels `22..n-1`. -/
def allRim (n : ℕ) : List ℕ := (List.range (n - 22)).map (· + 22)

/-- Rim labels `22..n-1` belonging to branch `b ∈ {1, 2, 3}`. -/
def branchRim (n : ℕ) (near : List (ℕ × ℕ)) (hor folds : List (ℕ × ℕ)) (b : ℕ) : List ℕ :=
  (allRim n).filter fun k => rimBranch near hor folds k = b

theorem mem_parents_iff {l : ℕ} : l ∈ parents ↔ 10 ≤ l ∧ l < 22 := by
  simp only [parents, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨l - 10, by omega, by omega⟩

theorem mem_freshSlots_iff {near hor folds : List (ℕ × ℕ)} {l j : ℕ} :
    (l, j) ∈ freshSlots near hor folds ↔ 10 ≤ l ∧ l < 22 ∧ j < freshCap near hor folds l := by
  simp only [freshSlots, List.mem_flatMap, List.mem_map, List.mem_range, mem_parents_iff]
  constructor
  · rintro ⟨l', ⟨h1, h2⟩, j', hj', h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨h1, h2, hj'⟩
  · rintro ⟨h1, h2, hj⟩
    exact ⟨l, ⟨h1, h2⟩, j, hj, rfl⟩

theorem nodup_freshSlots (near hor folds : List (ℕ × ℕ)) :
    (freshSlots near hor folds).Nodup := by
  unfold freshSlots
  rw [List.nodup_flatMap]
  refine ⟨fun l _ => (List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  have hp : parents.Nodup := List.nodup_range.map (fun _ _ h => by omega)
  refine hp.imp_of_mem fun {a b} _ _ hab s hsa hsb => ?_
  simp only [List.mem_map] at hsa hsb
  obtain ⟨_, _, rfl⟩ := hsa
  obtain ⟨_, _, h⟩ := hsb
  exact hab (Prod.mk.inj h).1.symm

private theorem sum_pairDeg_parents {es : List (ℕ × ℕ)}
    (hvalid : ∀ e ∈ es, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22) :
    (parents.map (pairDeg es)).sum = 2 * es.length := by
  induction es with
  | nil => decide
  | cons e rest ih =>
    have he := hvalid e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, 10 ≤ e'.1 ∧ e'.1 < e'.2 ∧ e'.2 < 22 :=
      fun e' he' => hvalid e' (List.mem_cons_of_mem e he')
    have hstep : ∀ l, pairDeg (e :: rest) l =
        (if e.1 = l ∨ e.2 = l then 1 else 0) + pairDeg rest l := by
      intro l
      simp only [pairDeg, List.filter_cons]
      by_cases h : e.1 = l ∨ e.2 = l <;> simp [h, Nat.add_comm]
    have hsum : (parents.map (pairDeg (e :: rest))).sum =
        (parents.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum +
        (parents.map (pairDeg rest)).sum := by
      have : ∀ xs : List ℕ, (xs.map (pairDeg (e :: rest))).sum =
          (xs.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum +
          (xs.map (pairDeg rest)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ihx => simp [hstep x, ihx]; omega
      exact this parents
    rw [hsum, ih hrest]
    have htwo : (parents.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum = 2 := by
      have h1 : ∀ l, (if e.1 = l ∨ e.2 = l then 1 else 0) =
          (if e.1 = l then 1 else 0) + (if e.2 = l then 1 else 0) := by
        intro l; split_ifs <;> omega
      have hsplit : ∀ xs : List ℕ,
          (xs.map fun l => if e.1 = l ∨ e.2 = l then 1 else 0).sum =
          (xs.map fun l => if e.1 = l then 1 else 0).sum +
          (xs.map fun l => if e.2 = l then 1 else 0).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ihx => simp [h1 x, ihx]; omega
      rw [hsplit]
      have hcount : ∀ a, 10 ≤ a → a < 22 →
          (parents.map fun l => if a = l then 1 else 0).sum = 1 := by
        intro a ha1 ha2; interval_cases a <;> decide
      rw [hcount e.1 he.1 (by omega), hcount e.2 (by omega) he.2.2]
    simp [htwo]; omega

theorem length_freshSlots {near hor folds : List (ℕ × ℕ)}
    (hhor : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22)
    (hfolds : ∀ e ∈ folds, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22)
    (hcap : ∀ l, 10 ≤ l → l < 22 → pairDeg hor l + pairDeg folds l ≤ 2 + excessOf near l) :
    (freshSlots near hor folds).length + 2 * hor.length + 2 * folds.length =
      24 + (parents.map (excessOf near)).sum := by
  have hlen : (freshSlots near hor folds).length =
      (parents.map (freshCap near hor folds)).sum := by
    simp [freshSlots, List.length_flatMap]
  rw [hlen, ← sum_pairDeg_parents hhor, ← sum_pairDeg_parents hfolds]
  have hpt : ∀ l ∈ parents,
      freshCap near hor folds l + pairDeg hor l + pairDeg folds l = 2 + excessOf near l := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_parents_iff.mp hl
    have := hcap l h1 h2
    unfold freshCap; omega
  have hagg : ∀ xs : List ℕ, (∀ l ∈ xs, freshCap near hor folds l + pairDeg hor l + pairDeg folds l =
      2 + excessOf near l) →
      (xs.map (freshCap near hor folds)).sum + (xs.map (pairDeg hor)).sum +
        (xs.map (pairDeg folds)).sum =
      2 * xs.length + (xs.map (excessOf near)).sum := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := hxs x List.mem_cons_self
      have ih' := ih fun l hl => hxs l (List.mem_cons_of_mem x hl)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have := hagg parents hpt
  have hplen : parents.length = 12 := by decide
  omega

/-- Every rim vertex in a rooted tree with no `C₄` and no `C₈` has parents lying in one branch
below distinct layer-two vertices, hence at most two parents in layer three. -/
theorem fold_parents_of_tree {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} {f : ℕ → V} (hT : IsTree G x f) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) {r : V} (hr : G.dist x r = 4) {i j : ℕ}
    (hi : 10 ≤ i) (hi' : i < 22) (hj : 10 ≤ j) (hj' : j < 22) (hij : i ≠ j)
    (ai : G.Adj r (f i)) (aj : G.Adj r (f j)) : anc i = anc j ∧ par i ≠ par j := by
  obtain ⟨-, ai4, -, pi4, pi10, -⟩ := anc_of_three i hi' hi
  obtain ⟨-, aj4, -, pj4, pj10, -⟩ := anc_of_three j hj' hj
  obtain ⟨di, dpi, dai⟩ := hT.dists_three hi hi'
  obtain ⟨dj, dpj, daj⟩ := hT.dists_three hj hj'
  obtain ⟨xai, aai, api⟩ := hT.path_three hi hi'
  obtain ⟨xaj, aaj, apj⟩ := hT.path_three hj hj'
  have nij : f i ≠ f j := fun e => hij (hT.inj i hi' j hj' e)
  by_cases hp : par i = par j
  · rw [← hp] at apj
    exact absurd (hasCycleOfLength_four ai api.symm apj aj.symm
      (ne_of_apply_ne (G.dist x) (by omega)) nij) no4
  by_cases ha : anc i = anc j
  · exact ⟨ha, hp⟩
  · have npp : f (par i) ≠ f (par j) := fun e => hp (hT.inj _ (by omega) _ (by omega) e)
    have naa : f (anc i) ≠ f (anc j) := fun e => ha (hT.inj _ (by omega) _ (by omega) e)
    have dx : G.dist x x = 0 := SimpleGraph.dist_self
    exact absurd (hasCycleOfLength_eight xai aai api ai.symm aj apj.symm aaj.symm xaj.symm
      (by nodup_by neq_at (G.dist x))) no8

/-- At most two parents in layer three for any vertex of layer four in a rooted tree. -/
theorem nbrAt_le_two_of_tree {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    (no4 : ¬HasCycleOfLength G 4) (no8 : ¬HasCycleOfLength G 8)
    {r : V} (hr : G.dist x r = 4) : nbrAt G x r 3 ≤ 2 := by
  by_contra hgt
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, d₁, d₂, d₃, a₁, a₂, a₃⟩ :=
    exists_three_nbrAt (by omega : 3 ≤ nbrAt G x r 3)
  obtain ⟨i₁, hi₁, hi₁', rfl⟩ := hT.cover₃ hc d₁
  obtain ⟨i₂, hi₂, hi₂', rfl⟩ := hT.cover₃ hc d₂
  obtain ⟨i₃, hi₃, hi₃', rfl⟩ := hT.cover₃ hc d₃
  have n12 : i₁ ≠ i₂ := fun e => h12 (congrArg f e)
  have n13 : i₁ ≠ i₃ := fun e => h13 (congrArg f e)
  have n23 : i₂ ≠ i₃ := fun e => h23 (congrArg f e)
  have f12 := fold_parents_of_tree hT no4 no8 hr hi₁ hi₁' hi₂ hi₂' n12 a₁ a₂
  have f13 := fold_parents_of_tree hT no4 no8 hr hi₁ hi₁' hi₃ hi₃' n13 a₁ a₃
  have f23 := fold_parents_of_tree hT no4 no8 hr hi₂ hi₂' hi₃ hi₃' n23 a₂ a₃
  have par_two : ∀ a < 22, ∀ b < 22, ∀ c < 22, 10 ≤ a → 10 ≤ b → 10 ≤ c →
      anc a = anc b → anc a = anc c → par a ≠ par b → par a ≠ par c → par b ≠ par c → False := by
    intro a ha b hb c hc' ha1 hb1 hc1 hab hac p1 p2 p3
    unfold anc at hab hac
    unfold par at p1 p2 p3
    split_ifs at hab hac p1 p2 p3 <;> omega
  exact par_two i₁ hi₁' i₂ hi₂' i₃ hi₃' hi₁ hi₂ hi₃ f12.1 f13.1 f12.2 f13.2 f23.2

/-- Two distinct fold vertices cannot share the same pair of layer-three parents (`C₄`). -/
theorem fold_pair_ne {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} {f : ℕ → V} (hT : IsTree G x f) (no4 : ¬HasCycleOfLength G 4)
    {r₁ r₂ : V} (hr : r₁ ≠ r₂) {u v : ℕ} (hu : u < 22) (hv : v < 22) (huv : u ≠ v)
    (a₁ : G.Adj r₁ (f u)) (a₂ : G.Adj r₁ (f v)) (b₁ : G.Adj r₂ (f u)) (b₂ : G.Adj r₂ (f v)) :
    False :=
  no4 (hasCycleOfLength_four a₁ b₁.symm b₂ a₂.symm hr fun e => huv (hT.inj u hu v hv e))

/-- **Generic chart labelling.** Given a rooted tree `f`, complete lists of layer-three horizontal
edges `hor` and rim folds `rlist` (whose parent pairs form `folds := rlist.map Prod.snd`), builds a
chart labelling `g : ℕ → V` for `E near hor folds` of order `n = 22 + folds.length + (freshSlots).length`,
tracking the branch of every rim vertex. -/
theorem exists_labels {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    {n : ℕ} {near hor : List (ℕ × ℕ)} {rlist : List (V × ℕ × ℕ)}
    (hdeg : ∀ l, 10 ≤ l → l < 22 → G.degree (f l) = 3 + excessOf near l)
    (hhor_nodup : hor.Nodup)
    (hhor_valid : ∀ e ∈ hor, 10 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 < 22)
    (hhor_adj : ∀ e ∈ hor, G.Adj (f e.1) (f e.2))
    (hhor_all : ∀ a b, 10 ≤ a → a < b → b < 22 → G.Adj (f a) (f b) → (a, b) ∈ hor)
    (hr_nodup : (rlist.map Prod.fst).Nodup)
    (hr_valid : ∀ t ∈ rlist, G.dist x t.1 = 4 ∧ 10 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < 22 ∧
      anc t.2.1 = anc t.2.2 ∧ G.Adj t.1 (f t.2.1) ∧ G.Adj t.1 (f t.2.2))
    (hr_le2 : ∀ r, G.dist x r = 4 → nbrAt G x r 3 ≤ 2)
    (hr_all : ∀ r, G.dist x r = 4 → 2 ≤ nbrAt G x r 3 → r ∈ rlist.map Prod.fst)
    (hn : 22 + rlist.length + (freshSlots near hor (rlist.map Prod.snd)).length = n) :
    let folds := rlist.map Prod.snd
    (∀ l, 10 ≤ l → l < 22 → pairDeg hor l + pairDeg folds l ≤ 2 + excessOf near l) ∧
    ∃ g : ℕ → V, (∀ i < 22, g i = f i) ∧
      (∀ e ∈ E near hor folds, e.1 < n ∧ e.2 < n) ∧
      (∀ e ∈ E near hor folds, G.Adj (g e.1) (g e.2)) ∧
      (∀ i ∈ cl, ∀ w, G.Adj (g i) w →
        ∃ j, ((i, j) ∈ E near hor folds ∨ (j, i) ∈ E near hor folds) ∧ w = g j) ∧
      (∀ i < n, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) ∧
      (∀ w, G.dist x w = 4 → ∃ i, 22 ≤ i ∧ i < n ∧ g i = w ∧
        ∀ l, 10 ≤ l → l < 22 → G.Adj (f l) w → rimBranch near hor folds i = anc l) := by
  classical
  set folds := rlist.map Prod.snd
  have hflen : folds.length = rlist.length := List.length_map ..
  -- For any `r` in `rlist`, its only layer-three neighbours are its two listed parents.
  have hr_parents : ∀ t ∈ rlist, ∀ l, 10 ≤ l → l < 22 → G.Adj t.1 (f l) →
      l = t.2.1 ∨ l = t.2.2 := by
    intro t ht l hl hl' hal
    obtain ⟨dr, hu1, huv, hv2, -, au, av⟩ := hr_valid t ht
    have hle := hr_le2 t.1 dr
    by_contra hne
    rw [not_or] at hne
    have d1 : G.dist x (f t.2.1) = 3 := (hT.dists_three hu1 (by omega)).1
    have d2 : G.dist x (f t.2.2) = 3 := (hT.dists_three (by omega) hv2).1
    have dl : G.dist x (f l) = 3 := (hT.dists_three hl hl').1
    have n12 : f t.2.1 ≠ f t.2.2 := fun e => by have := hT.inj _ (by omega) _ hv2 e; omega
    have n1l : f t.2.1 ≠ f l := fun e => hne.1 (hT.inj _ (by omega) _ hl' e).symm
    have n2l : f t.2.2 ≠ f l := fun e => hne.2 (hT.inj _ hv2 _ hl' e).symm
    have h3 := three_le_nbrAt d1 d2 dl au av hal n12 n1l n2l
    omega
  -- Partition `G.neighborFinset (f l)` for `10 ≤ l < 22` into parent, horizontal, fold, fresh.
  let Fset : Finset V := (rlist.map Prod.fst).toFinset
  let HorN (l : ℕ) : Finset V :=
    ((hor.filter fun e => e.1 = l ∨ e.2 = l).map fun e => if e.1 = l then f e.2 else f e.1).toFinset
  let FoldN (l : ℕ) : Finset V :=
    ((rlist.filter fun t => t.2.1 = l ∨ t.2.2 = l).map Prod.fst).toFinset
  let Fresh (l : ℕ) : Finset V := (G.neighborFinset (f l)).filter fun w => G.dist x w = 4 ∧ w ∉ Fset
  have hHor_card : ∀ l, 10 ≤ l → l < 22 → #(HorN l) = pairDeg hor l := by
    intro l hl hl'
    unfold HorN pairDeg
    rw [List.toFinset_card_of_nodup]
    · exact List.length_map ..
    · refine (hhor_nodup.filter _).map_on ?_
      intro e₁ he₁ e₂ he₂ heq
      rw [List.mem_filter] at he₁ he₂
      have hv1 := hhor_valid e₁ he₁.1
      have hv2 := hhor_valid e₂ he₂.1
      have h1 : e₁.1 = l ∨ e₁.2 = l := by simpa using he₁.2
      have h2 : e₂.1 = l ∨ e₂.2 = l := by simpa using he₂.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at heq
        exact Prod.ext (h1.trans h2.symm) (hT.inj _ hv1.2.2 _ hv2.2.2 heq)
      · have hne2 : e₂.1 ≠ l := by omega
        simp only [h1, hne2, ↓reduceIte] at heq
        have := hT.inj _ hv1.2.2 _ (by omega) heq; omega
      · have hne1 : e₁.1 ≠ l := by omega
        simp only [hne1, h2, ↓reduceIte] at heq
        have := hT.inj _ (by omega) _ hv2.2.2 heq; omega
      · have hne1 : e₁.1 ≠ l := by omega
        have hne2 : e₂.1 ≠ l := by omega
        simp only [hne1, hne2, ↓reduceIte] at heq
        exact Prod.ext (hT.inj _ (by omega) _ (by omega) heq) (h1.trans h2.symm)
  have hFold_card : ∀ l, #(FoldN l) = pairDeg folds l := by
    intro l
    unfold FoldN pairDeg folds
    have hnd : ((rlist.filter fun t => t.2.1 = l ∨ t.2.2 = l).map Prod.fst).Nodup :=
      hr_nodup.sublist ((List.filter_sublist).map Prod.fst)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.filter_map]
    simp [Function.comp_def]
  have hHor_mem : ∀ {l}, 10 ≤ l → l < 22 → ∀ {w},
      w ∈ HorN l ↔ G.Adj (f l) w ∧ G.dist x w = 3 := by
    intro l hl hl' w
    simp only [HorN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, h1 | h1⟩, rfl⟩
      · have hv := hhor_valid e he
        simp only [h1, ↓reduceIte]
        exact ⟨h1 ▸ hhor_adj e he, (hT.dists_three (by omega) hv.2.2).1⟩
      · have hv := hhor_valid e he
        have hne : e.1 ≠ l := by omega
        simp only [hne, ↓reduceIte]
        exact ⟨(h1 ▸ hhor_adj e he).symm, (hT.dists_three hv.1 (by omega)).1⟩
    · rintro ⟨hadj, dw⟩
      obtain ⟨j, hj, hj', rfl⟩ := hT.cover₃ hc dw
      have hlj : l ≠ j := fun e => G.irrefl (e ▸ hadj)
      rcases lt_or_gt_of_ne hlj with hlt | hgt
      · exact ⟨(l, j), ⟨hhor_all l j hl hlt hj' hadj, Or.inl rfl⟩, by simp⟩
      · exact ⟨(j, l), ⟨hhor_all j l hj hgt hl' hadj.symm, Or.inr rfl⟩,
          by simp [Nat.ne_of_lt hgt]⟩
  have hFold_mem : ∀ {l}, 10 ≤ l → l < 22 → ∀ {w},
      w ∈ FoldN l ↔ G.Adj (f l) w ∧ G.dist x w = 4 ∧ w ∈ Fset := by
    intro l hl hl' w
    simp only [FoldN, Fset, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨t, ⟨ht, h1 | h1⟩, rfl⟩
      · obtain ⟨dr, -, -, -, -, au, -⟩ := hr_valid t ht
        exact ⟨h1 ▸ au.symm, dr, ⟨t, ht, rfl⟩⟩
      · obtain ⟨dr, -, -, -, -, -, av⟩ := hr_valid t ht
        exact ⟨h1 ▸ av.symm, dr, ⟨t, ht, rfl⟩⟩
    · rintro ⟨hadj, -, t, ht, rfl⟩
      exact ⟨t, ⟨ht, (hr_parents t ht l hl hl' hadj.symm).imp Eq.symm Eq.symm⟩, rfl⟩
  have hpart : ∀ l, 10 ≤ l → l < 22 →
      G.degree (f l) = 1 + pairDeg hor l + pairDeg folds l + #(Fresh l) := by
    intro l hl hl'
    have hpar_mem : f (par l) ∈ G.neighborFinset (f l) :=
      (mem_neighborFinset ..).mpr (hT.adj l (by omega) hl').symm
    have hdp : G.dist x (f (par l)) = 2 := (hT.dists_three hl hl').2.1
    have hdl : G.dist x (f l) = 3 := (hT.dists_three hl hl').1
    have hunion : G.neighborFinset (f l) =
        ({f (par l)} ∪ HorN l) ∪ (FoldN l ∪ Fresh l) := by
      ext w
      simp only [mem_neighborFinset, mem_union, mem_singleton, hHor_mem hl hl',
        hFold_mem hl hl', Fresh, mem_filter]
      constructor
      · intro hw
        have hd := dist_adj_le hc x hw
        by_cases h2 : G.dist x w = 2
        · exact Or.inl (Or.inl (hT.up l hl hl' w hw h2))
        by_cases h3 : G.dist x w = 3
        · exact Or.inl (Or.inr ⟨hw, h3⟩)
        · have h4 : G.dist x w = 4 := by omega
          by_cases hf : w ∈ Fset
          · exact Or.inr (Or.inl ⟨hw, h4, hf⟩)
          · exact Or.inr (Or.inr ⟨hw, h4, hf⟩)
      · rintro ((rfl | ⟨hw, -⟩) | (⟨hw, -⟩ | ⟨hw, -⟩))
        · exact (hT.adj l (by omega) hl').symm
        · exact hw
        · exact hw
        · exact hw
    have hd1 : Disjoint ({f (par l)} : Finset V) (HorN l) := by
      rw [disjoint_singleton_left, hHor_mem hl hl']; omega
    have hd2 : Disjoint (FoldN l) (Fresh l) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [hFold_mem hl hl'] at hw1; simp only [Fresh, mem_filter] at hw2
      exact hw2.2.2 hw1.2.2
    have hd3 : Disjoint ({f (par l)} ∪ HorN l) (FoldN l ∪ Fresh l) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [mem_union, mem_singleton, hHor_mem hl hl', hFold_mem hl hl', Fresh, mem_filter] at hw1 hw2
      rcases hw1 with rfl | ⟨-, h3⟩ <;> rcases hw2 with ⟨-, h4, -⟩ | ⟨-, h4, -⟩ <;> omega
    rw [← card_neighborFinset_eq_degree, hunion, card_union_of_disjoint hd3,
      card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_singleton,
      hHor_card l hl hl', hFold_card l]
    omega
  have hcap : ∀ l, 10 ≤ l → l < 22 → pairDeg hor l + pairDeg folds l ≤ 2 + excessOf near l := by
    intro l hl hl'
    have := hpart l hl hl'
    have := hdeg l hl hl'
    omega
  have hFresh_card : ∀ l, 10 ≤ l → l < 22 → #(Fresh l) = freshCap near hor folds l := by
    intro l hl hl'
    have := hpart l hl hl'
    have := hdeg l hl hl'
    unfold freshCap; omega
  -- Enumerate each `Fresh l` as `Fin (freshCap l) → V`
  have enum_ex : ∀ l, ∃ R : ℕ → V,
      (∀ j, 10 ≤ l → l < 22 → j < freshCap near hor folds l → R j ∈ Fresh l) ∧
      (∀ w, 10 ≤ l → l < 22 → w ∈ Fresh l → ∃ j < freshCap near hor folds l, R j = w) := by
    intro l
    by_cases hl : 10 ≤ l ∧ l < 22
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq
        ((Fintype.card_coe (Fresh l)).trans (hFresh_card l hl.1 hl.2))
      refine ⟨fun j => if h : j < freshCap near hor folds l then (e.symm ⟨j, h⟩).1 else x, ?_, ?_⟩
      · intro j _ _ hj; simp only [hj, ↓reduceDIte]; exact (e.symm ⟨j, hj⟩).2
      · intro w _ _ hw
        refine ⟨(e ⟨w, hw⟩).1, (e ⟨w, hw⟩).2, ?_⟩
        simp only [(e ⟨w, hw⟩).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · exact ⟨fun _ => x, fun _ h1 h2 _ => (hl ⟨h1, h2⟩).elim, fun _ h1 h2 _ => (hl ⟨h1, h2⟩).elim⟩
  choose R hRmem hRsurj using enum_ex
  let g : ℕ → V := fun k =>
    if k < 22 then f k
    else if k - 22 < folds.length then (rlist.getD (k - 22) (x, (10, 10))).1
    else
      let s := (freshSlots near hor folds).getD (k - 22 - folds.length) (10, 0)
      R s.1 s.2
  have hg_tree : ∀ i < 22, g i = f i := fun i hi => by simp [g, hi]
  have hg_fold : ∀ {k} (hk : k < rlist.length), g (22 + k) = (rlist[k]).1 := by
    intro k hk
    have h1 : ¬(22 + k < 22) := by omega
    have h2 : k < folds.length := by omega
    simp only [g, h1, ↓reduceIte, Nat.add_sub_cancel_left, h2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  have hg_fresh : ∀ {s : ℕ × ℕ} (hs : s ∈ freshSlots near hor folds),
      g (22 + folds.length + (freshSlots near hor folds).idxOf s) = R s.1 s.2 := by
    intro s hs
    have h1 : ¬(22 + folds.length + (freshSlots near hor folds).idxOf s < 22) := by omega
    have h2 : ¬(22 + folds.length + (freshSlots near hor folds).idxOf s - 22 < folds.length) := by omega
    have hsub : 22 + folds.length + (freshSlots near hor folds).idxOf s - 22 - folds.length =
        (freshSlots near hor folds).idxOf s := by omega
    simp only [g, h1, h2, ↓reduceIte, hsub, List.getD_eq_getElem?_getD, List.getElem?_idxOf hs,
      Option.getD_some]
  refine ⟨hcap, g, hg_tree, ?_, ?_, ?_, ?_, ?_⟩
  · -- hErange
    intro e he
    simp only [E, List.mem_append] at he
    rcases he with ((ht | hh) | hf) | hfr
    · obtain ⟨-, h22, hp⟩ := tree_spec e ht
      have := par_lt e.2 h22; rw [← hp]; exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := hhor_valid e hh
      exact ⟨by omega, by omega⟩
    · simp only [foldEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
        List.mem_cons, List.mem_nil_iff, or_false] at hf
      obtain ⟨⟨⟨u, v⟩, k⟩, hget, rfl | rfl⟩ := hf <;> (
        dsimp only at hget ⊢
        rw [List.getElem?_eq_some_iff] at hget
        obtain ⟨hlt, hv_eq⟩ := hget
        have hm := hr_valid rlist[k] (List.getElem_mem (by omega))
        have heq : (rlist[k]'(by omega)).2 = (u, v) := by simpa [folds] using hv_eq
        rw [heq] at hm; exact ⟨by omega, by omega⟩)
    · simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?] at hfr
      obtain ⟨⟨⟨l, j⟩, k⟩, hget, rfl⟩ := hfr
      dsimp only at hget ⊢
      rw [List.getElem?_eq_some_iff] at hget
      obtain ⟨hlt, hv_eq⟩ := hget
      have hmem : (l, j) ∈ freshSlots near hor folds := hv_eq ▸ List.getElem_mem hlt
      obtain ⟨h1, h2, -⟩ := mem_freshSlots_iff.mp hmem
      exact ⟨by omega, by omega⟩
  · -- hE
    intro e he
    simp only [E, List.mem_append] at he
    rcases he with ((ht | hh) | hf) | hfr
    · exact hT.tree_adj hg_tree e ht
    · obtain ⟨h1, h2, h3⟩ := hhor_valid e hh
      rw [hg_tree e.1 (by omega), hg_tree e.2 h3]
      exact hhor_adj e hh
    · simp only [foldEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
        List.mem_cons, List.mem_nil_iff, or_false] at hf
      obtain ⟨⟨⟨u, v⟩, k⟩, hget, rfl | rfl⟩ := hf <;> (
        dsimp only at hget ⊢
        rw [List.getElem?_eq_some_iff] at hget
        obtain ⟨hlt, hv_eq⟩ := hget
        have hlt' : k < rlist.length := by omega
        have hm := hr_valid rlist[k] (List.getElem_mem hlt')
        have heq : (rlist[k]).2 = (u, v) := by simpa [folds] using hv_eq
        rw [heq] at hm
        rw [hg_tree _ (by omega), hg_fold hlt'])
      · exact hm.2.2.2.2.2.1.symm
      · exact hm.2.2.2.2.2.2.symm
    · simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?] at hfr
      obtain ⟨⟨⟨l, j⟩, k⟩, hget, rfl⟩ := hfr
      dsimp only at hget ⊢
      rw [List.getElem?_eq_some_iff] at hget
      obtain ⟨hlt, hv_eq⟩ := hget
      have hmem : (l, j) ∈ freshSlots near hor folds := hv_eq ▸ List.getElem_mem hlt
      obtain ⟨h1, h2, hj⟩ := mem_freshSlots_iff.mp hmem
      have hg_k : g (22 + folds.length + k) = R l j := by
        have h1' : ¬(22 + folds.length + k < 22) := by omega
        have h2' : ¬(22 + folds.length + k - 22 < folds.length) := by omega
        have hsub : 22 + folds.length + k - 22 - folds.length = k := by omega
        simp only [g, h1', h2', ↓reduceIte, hsub, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, hv_eq, Option.getD_some]
      rw [hg_tree l h2, hg_k]
      exact (mem_neighborFinset ..).mp (mem_filter.mp (hRmem l j h1 h2 hj)).1
  · -- hCl
    intro i hi w hw
    have hi22 : i < 22 := List.mem_range.mp hi
    by_cases hi10 : i < 10
    · exact hT.closed hg_tree (fun j hj hpos => by simp [E, mem_tree j hj hpos]) i hi10 w hw
    · have hi10' : 10 ≤ i := by omega
      rw [hg_tree i hi22] at hw
      have hd := dist_adj_le hc x hw
      have hdi : G.dist x (f i) = 3 := (hT.dists_three hi10' hi22).1
      by_cases h2 : G.dist x w = 2
      · refine ⟨par i, Or.inr ?_, (hT.up i hi10' hi22 w hw h2).trans (hg_tree _ (par_lt i hi22)).symm⟩
        simp only [E, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (mem_tree i hi22 (by omega))))
      by_cases h3 : G.dist x w = 3
      · obtain ⟨j, hj, hj', rfl⟩ := hT.cover₃ hc h3
        have hij : i ≠ j := fun e => G.irrefl (e ▸ hw)
        refine ⟨j, ?_, (hg_tree j hj').symm⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · left; simp only [E, List.mem_append]
          exact Or.inl (Or.inl (Or.inr (hhor_all i j hi10' hlt hj' hw)))
        · right; simp only [E, List.mem_append]
          exact Or.inl (Or.inl (Or.inr (hhor_all j i hj hgt hi22 hw.symm)))
      · have h4 : G.dist x w = 4 := by omega
        by_cases hf : w ∈ Fset
        · have hmemF : w ∈ FoldN i := (hFold_mem hi10' hi22).mpr ⟨hw, h4, hf⟩
          simp only [FoldN, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmemF
          obtain ⟨t, ⟨ht, ht_inc⟩, rfl⟩ := hmemF
          obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
          refine ⟨22 + k, Or.inl ?_, ?_⟩
          · simp only [E, List.mem_append]
            refine Or.inl (Or.inr ?_)
            simp only [foldEdges, List.mem_flatMap, List.mem_zipIdx_iff_getElem?,
              List.mem_cons, List.mem_nil_iff, or_false]
            refine ⟨(t.2, k), ?_, ?_⟩
            · simp [folds, List.getElem?_eq_getElem (by omega : k < rlist.length), htk]
            · rcases ht_inc with h1 | h2
              · simp [h1]
              · simp [h2]
          · rw [hg_fold hk, htk]
        · have hmemFr : w ∈ Fresh i := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr hw, h4, hf⟩
          obtain ⟨j, hj, hRj⟩ := hRsurj i w hi10' hi22 hmemFr
          have hs : (i, j) ∈ freshSlots near hor folds := mem_freshSlots_iff.mpr ⟨hi10', hi22, hj⟩
          let k := (freshSlots near hor folds).idxOf (i, j)
          have hk : k < (freshSlots near hor folds).length := List.idxOf_lt_length_of_mem hs
          refine ⟨22 + folds.length + k, Or.inl ?_, ?_⟩
          · simp only [E, List.mem_append]
            refine Or.inr ?_
            simp only [freshEdges, List.mem_map, List.mem_zipIdx_iff_getElem?]
            exact ⟨((i, j), k), by simp [k, List.getElem?_idxOf hs], rfl⟩
          · rw [hg_fresh hs, hRj]
  · -- hfar
    intro i hi hni
    have hi22 : 22 ≤ i := by
      by_contra hlt
      exact hni (List.mem_range.mpr (by omega))
    rw [hg_tree 0 (by decide), hT.root]
    have h1 : ¬(i < 22) := by omega
    by_cases h2 : i - 22 < folds.length
    · have hk : i - 22 < rlist.length := by omega
      have hgi : g i = (rlist[i - 22]).1 := by
        have := hg_fold hk; simpa [Nat.add_sub_of_le hi22] using this
      rw [hgi]
      exact (hr_valid rlist[i - 22] (List.getElem_mem hk)).1.ge
    · have hk : i - 22 - folds.length < (freshSlots near hor folds).length := by omega
      let s := (freshSlots near hor folds)[i - 22 - folds.length]
      have hs : s ∈ freshSlots near hor folds := List.getElem_mem hk
      obtain ⟨h1', h2', hj⟩ := mem_freshSlots_iff.mp hs
      have hgi : g i = R s.1 s.2 := by
        simp only [g, h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, Option.getD_some, s]
      rw [hgi]
      exact (mem_filter.mp (hRmem s.1 s.2 h1' h2' hj)).2.1.ge
  · -- hRim (surjectivity onto layer 4 + branch tracking)
    intro w hw
    by_cases hf : w ∈ Fset
    · have hmem : w ∈ rlist.map Prod.fst := List.mem_toFinset.mp hf
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨k, hk, htk⟩ := List.getElem_of_mem ht
      refine ⟨22 + k, by omega, by omega, by rw [hg_fold hk, htk], ?_⟩
      intro l hl hl' hlw
      have h1 : ¬(22 + k < 22) := by omega
      have h2 : k < folds.length := by omega
      simp only [rimBranch, h1, ↓reduceIte, Nat.add_sub_cancel_left, h2,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
        Option.getD_some, folds, List.getElem_map, htk]
      obtain ⟨-, -, -, -, hanc, -, -⟩ := hr_valid t ht
      rcases hr_parents t ht l hl hl' hlw.symm with rfl | rfl
      · rfl
      · exact hanc
    · obtain ⟨p, hpw, hp⟩ := exists_parent hc x (v := w) (by omega)
      obtain ⟨l₀, hl₀, hl₀', rfl⟩ := hT.cover₃ hc (by omega : G.dist x p = 3)
      have hmemFr : w ∈ Fresh l₀ := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr hpw, hw, hf⟩
      obtain ⟨j, hj, hRj⟩ := hRsurj l₀ w hl₀ hl₀' hmemFr
      have hs : (l₀, j) ∈ freshSlots near hor folds := mem_freshSlots_iff.mpr ⟨hl₀, hl₀', hj⟩
      let k := (freshSlots near hor folds).idxOf (l₀, j)
      have hk : k < (freshSlots near hor folds).length := List.idxOf_lt_length_of_mem hs
      refine ⟨22 + folds.length + k, by omega, by omega, by rw [hg_fresh hs, hRj], ?_⟩
      intro l hl hl' hlw
      have h1 : ¬(22 + folds.length + k < 22) := by omega
      have h2 : ¬(22 + folds.length + k - 22 < folds.length) := by omega
      have hsub : 22 + folds.length + k - 22 - folds.length = k := by omega
      have hget : (freshSlots near hor folds).getD k (10, 0) = (l₀, j) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf hs]; rfl
      simp only [rimBranch, h1, h2, ↓reduceIte, hsub, hget]
      by_cases hll : l = l₀
      · rw [hll]
      · exfalso
        have hnb2 : 2 ≤ nbrAt G x w 3 :=
          two_le_nbrAt (hT.dists_three hl hl').1 (hT.dists_three hl₀ hl₀').1 hlw.symm hpw.symm
            (fun e => hll (hT.inj l hl' l₀ hl₀' e))
        exact hf (List.mem_toFinset.mpr (hr_all w hw hnb2))

/-! ### Full rooted-tree automorphism group (`S₃ × 512`) and length-three steps -/

/-- Swap the two layer-two subtrees of branch `b + 1` (`b ∈ {0, 1, 2}`). -/
def swapSub (b i : ℕ) : ℕ :=
  if i = 4 + 2 * b then 5 + 2 * b
  else if i = 5 + 2 * b then 4 + 2 * b
  else if 10 + 4 * b ≤ i ∧ i < 12 + 4 * b then i + 2
  else if 12 + 4 * b ≤ i ∧ i < 14 + 4 * b then i - 2
  else i

/-- Swap branches `2` and `3` (`B ↔ C`). -/
def swapBC (i : ℕ) : ℕ :=
  if i = 2 then 3 else if i = 3 then 2
  else if 6 ≤ i ∧ i < 8 then i + 2
  else if 8 ≤ i ∧ i < 10 then i - 2
  else if 14 ≤ i ∧ i < 18 then i + 4
  else if 18 ≤ i ∧ i < 22 then i - 4
  else i

theorem isAut_swapSub : ∀ b < 3, IsAut (swapSub b) := by decide +kernel
theorem isAut_swapBC : IsAut swapBC := by decide +kernel
theorem isAut_id : IsAut id := by decide +kernel

theorem isAut_comp {σ τ : ℕ → ℕ} (hσ : IsAut σ) (hτ : IsAut τ) : IsAut (σ ∘ τ) := by
  obtain ⟨hσ0, hσm, hσi, hσs⟩ := hσ
  obtain ⟨hτ0, hτm, hτi, hτs⟩ := hτ
  refine ⟨by simp [hτ0, hσ0], fun i hi => ?_, fun i hi j hj he => ?_, fun j hj => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hτm i hi
    obtain ⟨k1, k2, k3⟩ := hσm (τ i) h1
    exact ⟨k1, k2.trans h2, by simp [Function.comp_apply, k3, h3]⟩
  · exact hτi i hi j hj (hσi _ (hτm i hi).1 _ (hτm j hj).1 he)
  · obtain ⟨k, hk, rfl⟩ := hσs j hj
    obtain ⟨i, hi, rfl⟩ := hτs k hk
    exact ⟨i, hi, rfl⟩

/-- Apply `f` conditionally on bit `k` of `code`. -/
def optAut (code k : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  if (code >>> k) % 2 = 1 then f else id

private theorem isAut_opt {code k : ℕ} {f : ℕ → ℕ} (hf : IsAut f) : IsAut (optAut code k f) := by
  unfold optAut; split_ifs; exact hf; exact isAut_id

/-- The `512`-element subgroup fixing branches `1`, `2`, `3` individually (`code < 512`). -/
def leafAut (code : ℕ) : ℕ → ℕ :=
  optAut code 8 (swapLeaves 9) ∘
  optAut code 7 (swapLeaves 8) ∘
  optAut code 6 (swapSub 2) ∘
  optAut code 5 (swapLeaves 7) ∘
  optAut code 4 (swapLeaves 6) ∘
  optAut code 3 (swapSub 1) ∘
  optAut code 2 (swapLeaves 5) ∘
  optAut code 1 (swapLeaves 4) ∘
  optAut code 0 (swapSub 0)

theorem isAut_leafAut (code : ℕ) : IsAut (leafAut code) :=
  isAut_comp (isAut_opt (isAut_swapLeaves 9 (by decide) (by decide))) <|
  isAut_comp (isAut_opt (isAut_swapLeaves 8 (by decide) (by decide))) <|
  isAut_comp (isAut_opt (isAut_swapSub 2 (by decide))) <|
  isAut_comp (isAut_opt (isAut_swapLeaves 7 (by decide) (by decide))) <|
  isAut_comp (isAut_opt (isAut_swapLeaves 6 (by decide) (by decide))) <|
  isAut_comp (isAut_opt (isAut_swapSub 1 (by decide))) <|
  isAut_comp (isAut_opt (isAut_swapLeaves 5 (by decide) (by decide))) <|
  isAut_comp (isAut_opt (isAut_swapLeaves 4 (by decide) (by decide))) <|
  isAut_opt (isAut_swapSub 0 (by decide))

private theorem optAut_fix {code k : ℕ} {f : ℕ → ℕ} {i : ℕ} (h : f i = i) :
    optAut code k f i = i := by
  unfold optAut; split_ifs; exact h; rfl

theorem leafAut_fix_one (code : ℕ) : leafAut code 1 = 1 := by
  simp only [leafAut, Function.comp_apply]
  rw [optAut_fix (i := 1) (by decide), optAut_fix (i := 1) (by decide),
    optAut_fix (i := 1) (by decide), optAut_fix (i := 1) (by decide),
    optAut_fix (i := 1) (by decide), optAut_fix (i := 1) (by decide),
    optAut_fix (i := 1) (by decide), optAut_fix (i := 1) (by decide),
    optAut_fix (i := 1) (by decide)]

theorem leafAut_fix_two (code : ℕ) : leafAut code 2 = 2 := by
  simp only [leafAut, Function.comp_apply]
  rw [optAut_fix (i := 2) (by decide), optAut_fix (i := 2) (by decide),
    optAut_fix (i := 2) (by decide), optAut_fix (i := 2) (by decide),
    optAut_fix (i := 2) (by decide), optAut_fix (i := 2) (by decide),
    optAut_fix (i := 2) (by decide), optAut_fix (i := 2) (by decide),
    optAut_fix (i := 2) (by decide)]

theorem leafAut_fix_three (code : ℕ) : leafAut code 3 = 3 := by
  simp only [leafAut, Function.comp_apply]
  rw [optAut_fix (i := 3) (by decide), optAut_fix (i := 3) (by decide),
    optAut_fix (i := 3) (by decide), optAut_fix (i := 3) (by decide),
    optAut_fix (i := 3) (by decide), optAut_fix (i := 3) (by decide),
    optAut_fix (i := 3) (by decide), optAut_fix (i := 3) (by decide),
    optAut_fix (i := 3) (by decide)]

/-- The `6` permutations of branches `{1, 2, 3}` (`p = 0, 1` fix branch `3`). -/
def branchPerm (p : ℕ) : ℕ → ℕ :=
  match p % 6 with
  | 0 => id
  | 1 => swapAB
  | 2 => swapBC
  | 3 => swapAB ∘ swapBC
  | 4 => swapBC ∘ swapAB
  | _ => swapAB ∘ swapBC ∘ swapAB

theorem isAut_branchPerm (p : ℕ) : IsAut (branchPerm p) := by
  unfold branchPerm
  match h : p % 6 with
  | 0 => exact isAut_id
  | 1 => exact isAut_swapAB
  | 2 => exact isAut_swapBC
  | 3 => exact isAut_comp isAut_swapAB isAut_swapBC
  | 4 => exact isAut_comp isAut_swapBC isAut_swapAB
  | _ + 5 => exact isAut_comp isAut_swapAB (isAut_comp isAut_swapBC isAut_swapAB)

/-- The full `3072`-element automorphism group of the `22`-vertex rooted tree:
`code < 512` fixes all three branches; `code < 1024` fixes branch `3`; `code < 3072` is all of
`S₃ × 512`. -/
def fullAut (code : ℕ) : ℕ → ℕ :=
  branchPerm (code / 512) ∘ leafAut (code % 512)

theorem isAut_fullAut (code : ℕ) : IsAut (fullAut code) :=
  isAut_comp (isAut_branchPerm _) (isAut_leafAut _)

theorem fullAut_fix_all {code : ℕ} (h : code < 512) :
    fullAut code 1 = 1 ∧ fullAut code 2 = 2 ∧ fullAut code 3 = 3 := by
  have hd : code / 512 = 0 := Nat.div_eq_of_lt h
  simp [fullAut, hd, branchPerm, leafAut_fix_one, leafAut_fix_two, leafAut_fix_three]

theorem fullAut_fix_three {code : ℕ} (h : code < 1024) :
    fullAut code 3 = 3 ∧
      ((fullAut code 1 = 1 ∧ fullAut code 2 = 2) ∨ (fullAut code 1 = 2 ∧ fullAut code 2 = 1)) := by
  have hd : code / 512 = 0 ∨ code / 512 = 1 := by omega
  rcases hd with hd | hd
  · simp [fullAut, hd, branchPerm, leafAut_fix_one, leafAut_fix_two, leafAut_fix_three]
  · simp [fullAut, hd, branchPerm, swapAB, leafAut_fix_one, leafAut_fix_two, leafAut_fix_three]

/-- **Length-three step from layer one to layer three.** With `horiz₁ = 0`, any length-three
geodesic from `y` (layer 1) to `v` (layer 3) goes `y - p - q - v` where `p` is in layer 2
(adjacent to `y`) and `q` is in layer 2 or layer 3. -/
theorem dist_three_step_layer3 {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected) {x y v : V} (h1 : horiz G x 1 = 0) (dy : G.dist x y = 1)
    (dv : G.dist x v = 3) (dyv : G.dist y v = 3) :
    ∃ p q, G.Adj y p ∧ G.Adj p q ∧ G.Adj q v ∧ G.dist x p = 2 ∧
      (G.dist x q = 2 ∨ G.dist x q = 3) := by
  obtain ⟨q, hqv, eq⟩ := exists_parent hc y (v := v) (by omega)
  obtain ⟨p, hpq, ep⟩ := exists_parent hc y (v := q) (by omega)
  have hyp : G.Adj y p := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have dxp_le := dist_adj_le hc x hyp
  have dxp_ge : 1 ≤ G.dist x p := by
    by_contra h0
    have hpx : x = p := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp (by omega)).resolve_right
      (fun h => h (hc x p))
    subst hpx
    have t1 := dist_le_dist_add hc x q v
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hpq, SimpleGraph.dist_eq_one_iff_adj.mpr hqv] at t1
    omega
  have dxp_ne1 : G.dist x p ≠ 1 := fun h => not_adj_of_horiz_eq_zero h1 dy h hyp
  have dxp : G.dist x p = 2 := by omega
  have dxq_le := dist_adj_le hc x hpq
  have dxq_ge := dist_adj_le hc x hqv.symm
  have dxq_ne1 : G.dist x q ≠ 1 := by
    intro h1q
    have t := dist_le_dist_add hc x q v
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hqv] at t
    omega
  exact ⟨p, q, hyp, hpq, hqv, dxp, by omega⟩

/-- **Length-three step from layer one to layer four.** Any length-three path from `y` (layer 1)
to `v` (layer 4) moves strictly outward `y - p - q - v` through layers `2` and `3`. -/
theorem dist_three_step_layer4 {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected) {x y v : V} (dy : G.dist x y = 1) (dv : G.dist x v = 4)
    (dyv : G.dist y v = 3) :
    ∃ p q, G.Adj y p ∧ G.Adj p q ∧ G.Adj q v ∧ G.dist x p = 2 ∧ G.dist x q = 3 := by
  obtain ⟨q, hqv, eq⟩ := exists_parent hc y (v := v) (by omega)
  obtain ⟨p, hpq, ep⟩ := exists_parent hc y (v := q) (by omega)
  have hyp : G.Adj y p := SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  have d1 := dist_adj_le hc x hyp
  have d2 := dist_adj_le hc x hpq
  have d3 := dist_adj_le hc x hqv
  have d4 := dist_adj_le hc x hqv.symm
  have d5 := dist_adj_le hc x hpq.symm
  exact ⟨p, q, hyp, hpq, hqv, by omega, by omega⟩

/-- In a rooted tree with `horiz₁ = horiz₂ = 0`, if a layer-one vertex `f b` sees a layer-three
vertex `f c` at distance three, then some layer-three vertex `f u` in branch `b` is adjacent to
`f c`. -/
theorem exists_horiz_of_dist_three {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} {f : ℕ → V} (hc : G.Connected) (hT : IsTree G x f)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0)
    {b c : ℕ} (hb : 0 < b) (hb' : b < 4) (hc10 : 10 ≤ c) (hc' : c < 22)
    (hd : G.dist (f b) (f c) = 3) :
    ∃ u, 10 ≤ u ∧ u < 22 ∧ anc u = b ∧ G.Adj (f u) (f c) := by
  have db : G.dist x (f b) = 1 := by
    rw [hT.dist b (by omega)]; interval_cases b <;> decide
  have dc : G.dist x (f c) = 3 := (hT.dists_three hc10 hc').1
  obtain ⟨p, q, hbp, hpq, hqc, dp, dq⟩ := dist_three_step_layer3 hc h1 db dc hd
  have dq3 : G.dist x q = 3 := dq.resolve_left (fun dq2 => not_adj_of_horiz_eq_zero h2 dp dq2 hpq)
  obtain ⟨u, hu, hu', rfl⟩ := hT.cover₃ hc dq3
  have hpu : p = f (par u) := hT.up u hu hu' p hpq.symm dp
  have hp_lt : par u < 10 := par_lt_ten u hu'
  have hp4 : 4 ≤ par u := (anc_of_three u hu' hu).2.2.2.1
  have hbp' : G.Adj (f (par u)) (f b) := by rw [← hpu]; exact hbp.symm
  obtain ⟨j, hj, hmj, heqb⟩ := hT.nbr (par u) hp_lt (f b) hbp'
  have hj_eq : j = b := hT.inj j hj b (by omega) heqb.symm
  rw [hj_eq] at hmj
  have hpar2 : b = par (par u) := by
    rcases hmj with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · have := lay_par b (by omega) hb; rw [h] at this
      have := lay_two_three (par u) (by omega) hp4
      have hdb : chartLayer b = 1 := by interval_cases b <;> decide
      omega
  rw [par_par_eq_anc u hu' hu] at hpar2
  exact ⟨u, hu, hu', hpar2.symm, hqc⟩

end MathProofs.ErdosGyarfas.DiameterFour.TreeChart
