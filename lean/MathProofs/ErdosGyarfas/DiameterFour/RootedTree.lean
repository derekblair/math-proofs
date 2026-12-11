import MathProofs.ErdosGyarfas.DiameterFour.ChartTree
import MathProofs.ErdosGyarfas.DiameterFour.Climb
import Mathlib.Tactic.IntervalCases

/-!
# Labelled trees of radius three (PR #140)

Let `x` be a root with no edge inside layers one and two and unique parents in layers two and
three (`horiz G x 1 = horiz G x 2 = 0`, `surplus G x 2 = surplus G x 3 = 0`), and let every vertex
within distance two of `x` be cubic. The vertices within distance three of `x` then form a binary
tree below three branches: `x`, its three neighbours, six vertices of layer two (two below each
neighbour) and twelve of layer three (two below each vertex of layer two). `IsTree G x f` says
that `f : ℕ → V` labels this tree as in `ChartTree`: label `0` is `x`, labels `1–3` are layer one,
`4–9` layer two and `10–21` layer three, and each label `i > 0` hangs from `par i` (the edges of
`tree`, `mem_tree`).

* `exists_isTree`: a labelling exists, for any order of the three neighbours of `x`.
* `IsTree.comp`: a labelling composed with an automorphism of the labelled tree (`IsAut`, checked
  by `decide`) is again a labelling. The case analyses of the chart arguments use the
  automorphisms `toLeaf`, `swapAB` and `swapLeaves` to move the edges they find near `x` into the
  positions of a fixed chart.
* `IsTree.cover₁`, `IsTree.cover₂`, `IsTree.cover₃`: every vertex of layers one to three is
  labelled.
* `IsTree.rim_two`, `IsTree.rim_one`, `IsTree.rim_three`: the neighbours of a vertex of layer
  three other than its parent, when none, one or two of them are known.
* `IsTree.closed`: a chart that contains the tree edges covers the neighbours of the labels
  `0–9`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph

universe u

namespace RootedTree

/-- The parent of a label of the tree: `1–3` hang from `0`, `4–9` from `1–3` in pairs and
`10–21` from `4–9` in pairs. -/
def par (i : ℕ) : ℕ := if i < 4 then 0 else if i < 10 then (i - 4) / 2 + 1 else (i - 10) / 2 + 4

/-- The sibling of a label `i ≥ 4`: the other label with the same parent. -/
def sib (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

theorem par_lt : ∀ i < 22, par i < 22 := by decide

/-- The tree edges of the charts are the edges from a label to its parent. -/
theorem mem_tree : ∀ j < 22, 0 < j → (par j, j) ∈ tree := by decide

theorem tree_spec : ∀ e ∈ tree, 0 < e.2 ∧ e.2 < 22 ∧ par e.2 = e.1 := by decide

theorem lay_le_three : ∀ i < 22, chartLayer i ≤ 3 := by decide

theorem lay_par : ∀ i < 22, 0 < i → chartLayer (par i) + 1 = chartLayer i := by decide

theorem par_eq_sib : ∀ i < 22, ∀ j < 22, 4 ≤ i ∧ chartLayer i = chartLayer j ∧ par i = par j →
    j = i ∨ j = sib i := by decide

theorem lay_le_one : ∀ i < 4, chartLayer i ≤ 1 := by decide

theorem lay_le_two : ∀ i < 10, chartLayer i ≤ 2 := by decide

theorem lay_two_three : ∀ i < 22, 4 ≤ i → chartLayer i = 2 ∨ chartLayer i = 3 := by decide

theorem lay_three : ∀ i < 22, 10 ≤ i → chartLayer i = 3 := by decide

theorem lt_ten_of_lay : ∀ m < 22, chartLayer m ≤ 2 → m < 10 := by decide

theorem ten_le_of_lay : ∀ m < 22, chartLayer m = 3 → 10 ≤ m := by decide

theorem par_lt_four : ∀ i < 10, par i < 4 := by decide

theorem par_lt_ten : ∀ i < 22, par i < 10 := by decide

theorem lt_four_of_par : ∀ j < 22, par j = 0 → 0 < j → j < 4 := by decide

theorem lay_par_zero : ∀ i < 4, 0 < i → chartLayer (par i) = 0 := by decide

theorem lay_par_one : ∀ i < 10, 4 ≤ i → chartLayer (par i) = 1 := by decide

theorem layer_two_of_par : ∀ j < 22, ∀ i < 4, 0 < i → par j = i → 4 ≤ j ∧ j < 10 := by decide

theorem layer_three_of_par : ∀ j < 22, ∀ i < 10, 4 ≤ i → par j = i → 10 ≤ j := by decide

/-- The branch of a label: its ancestor in layer one (`0` for the root). -/
def anc (i : ℕ) : ℕ := if i < 4 then i else if i < 10 then (i - 4) / 2 + 1 else (i - 10) / 4 + 1

theorem par_eq_anc : ∀ i < 10, 4 ≤ i → par i = anc i := by decide

theorem par_par_eq_anc : ∀ i < 22, 10 ≤ i → par (par i) = anc i := by decide

theorem anc_of_three : ∀ i < 22, 10 ≤ i → 0 < anc i ∧ anc i < 4 ∧ chartLayer (anc i) = 1 ∧
    4 ≤ par i ∧ par i < 10 ∧ par (anc i) = 0 ∧ chartLayer (par i) = 2 := by decide

/-- An automorphism of the labelled tree: it fixes `0`, maps `0–21` bijectively to itself,
preserves layers and commutes with `par`. -/
def IsAut (σ : ℕ → ℕ) : Prop :=
  σ 0 = 0 ∧ (∀ i < 22, σ i < 22 ∧ chartLayer (σ i) = chartLayer i ∧ par (σ i) = σ (par i)) ∧
    (∀ i < 22, ∀ j < 22, σ i = σ j → i = j) ∧ ∀ j < 22, ∃ i < 22, σ i = j

instance (σ : ℕ → ℕ) : Decidable (IsAut σ) := by unfold IsAut; infer_instance

/-- The automorphism of the branch of a label `l` of layer three that moves the first label of
layer three of that branch (`10`, `14` or `18`) to `l` and fixes the other branches: it swaps
the two vertices of layer two of the branch if `l` lies below the second one, and the children of
the image of the first one if `l` is a second child. -/
def toLeaf (l i : ℕ) : ℕ :=
  if 4 ≤ i ∧ i < 10 ∧ (i - 4) / 2 = (l - 10) / 4 then
    4 + 2 * ((l - 10) / 4) + ((i - 4) % 2 + (l - 10) / 2 % 2) % 2
  else if 10 ≤ i ∧ i < 22 ∧ (i - 10) / 4 = (l - 10) / 4 then
    10 + 4 * ((l - 10) / 4) + 2 * (((i - 10) / 2 % 2 + (l - 10) / 2 % 2) % 2) +
      (if (i - 10) / 2 % 2 = 0 then ((i - 10) % 2 + (l - 10) % 2) % 2 else (i - 10) % 2)
  else i

/-- The automorphism swapping the branches of `1` and `2`. -/
def swapAB (i : ℕ) : ℕ :=
  if i = 1 then 2 else if i = 2 then 1 else if 4 ≤ i ∧ i < 6 then i + 2
  else if 6 ≤ i ∧ i < 8 then i - 2 else if 10 ≤ i ∧ i < 14 then i + 4
  else if 14 ≤ i ∧ i < 18 then i - 4 else i

/-- The automorphism swapping the two children of a label `m` of layer two. -/
def swapLeaves (m i : ℕ) : ℕ :=
  if i = 2 * m + 2 then 2 * m + 3 else if i = 2 * m + 3 then 2 * m + 2 else i

theorem isAut_toLeaf : ∀ l < 22, 10 ≤ l → IsAut (toLeaf l) := by decide +kernel

theorem isAut_swapAB : IsAut swapAB := by decide +kernel

theorem isAut_swapLeaves : ∀ m < 10, 4 ≤ m → IsAut (swapLeaves m) := by decide +kernel

/-- `toLeaf l` moves the first label of layer three of the branch of `l` to `l`. -/
theorem toLeaf_first : ∀ l < 22, 10 ≤ l → toLeaf l (10 + 4 * ((l - 10) / 4)) = l := by decide

/-- `toLeaf l` fixes `0–3` and the labels of the other branches. -/
theorem toLeaf_of_anc_ne : ∀ l < 22, 10 ≤ l → ∀ i < 22, anc i ≠ anc l → toLeaf l i = i := by
  decide +kernel

variable {V : Type u} {G : SimpleGraph V}

/-- `f` labels the tree of radius three at `x`: the root, the tree edges, the layers, the
neighbours of the labels `0–9`, injectivity on `0–21`, and unique parents of `10–21`. -/
structure IsTree (G : SimpleGraph V) (x : V) (f : ℕ → V) : Prop where
  root : f 0 = x
  adj : ∀ i, 0 < i → i < 22 → G.Adj (f (par i)) (f i)
  dist : ∀ i < 22, G.dist x (f i) = chartLayer i
  nbr : ∀ i < 10, ∀ w, G.Adj (f i) w →
    ∃ j < 22, (j = par i ∧ 0 < i ∨ par j = i ∧ 0 < j) ∧ w = f j
  inj : ∀ i < 22, ∀ j < 22, f i = f j → i = j
  up : ∀ i, 10 ≤ i → i < 22 → ∀ w, G.Adj (f i) w → G.dist x w = 2 → w = f (par i)

section Exists

variable [Fintype V] [DecidableRel G.Adj]

/-- **Existence.** At a root with no edge inside layers one and two, unique parents in layers
two and three and cubic vertices within distance two, the tree of radius three has a labelling
with the neighbours `a, b, c` of the root at `1, 2, 3`. -/
theorem exists_isTree (hc : G.Connected) {x : V} (cub : ∀ {v}, G.dist x v ≤ 2 → G.degree v = 3)
    (h1 : horiz G x 1 = 0) (h2 : horiz G x 2 = 0) (b2 : surplus G x 2 = 0)
    (b3 : surplus G x 3 = 0) {a b c : V} (ha : G.Adj x a) (hb : G.Adj x b) (hcx : G.Adj x c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ f, IsTree G x f ∧ f 1 = a ∧ f 2 = b ∧ f 3 = c := by
  have dx : G.dist x x = 0 := SimpleGraph.dist_self
  have da : G.dist x a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr ha
  have db : G.dist x b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hb
  have dc : G.dist x c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hcx
  have cl0 := nbrs_eq_of_three (cub (by omega)) ha hb hcx hab hac hbc
  -- layer two
  obtain ⟨v4, v5, n45, n4, n5, a4, a5, cl1⟩ := exists_other_nbrs (cub (by omega)) ha.symm
  obtain ⟨v6, v7, n67, n6, n7, a6, a7, cl2⟩ := exists_other_nbrs (cub (by omega)) hb.symm
  obtain ⟨v8, v9, n89, n8, n9, a8, a9, cl3⟩ := exists_other_nbrs (cub (by omega)) hcx.symm
  have d4 := dist_two_of_adj hc h1 da a4 n4
  have d5 := dist_two_of_adj hc h1 da a5 n5
  have d6 := dist_two_of_adj hc h1 db a6 n6
  have d7 := dist_two_of_adj hc h1 db a7 n7
  have d8 := dist_two_of_adj hc h1 dc a8 n8
  have d9 := dist_two_of_adj hc h1 dc a9 n9
  -- layer three
  obtain ⟨v10, v11, n1011, n10, n11, a10, a11, cl4⟩ := exists_other_nbrs (cub (by omega)) a4.symm
  obtain ⟨v12, v13, n1213, n12, n13, a12, a13, cl5⟩ := exists_other_nbrs (cub (by omega)) a5.symm
  obtain ⟨v14, v15, n1415, n14, n15, a14, a15, cl6⟩ := exists_other_nbrs (cub (by omega)) a6.symm
  obtain ⟨v16, v17, n1617, n16, n17, a16, a17, cl7⟩ := exists_other_nbrs (cub (by omega)) a7.symm
  obtain ⟨v18, v19, n1819, n18, n19, a18, a19, cl8⟩ := exists_other_nbrs (cub (by omega)) a8.symm
  obtain ⟨v20, v21, n2021, n20, n21, a20, a21, cl9⟩ := exists_other_nbrs (cub (by omega)) a9.symm
  have d10 := dist_three_of_adj hc h2 b2 da d4 a4 a10 n10
  have d11 := dist_three_of_adj hc h2 b2 da d4 a4 a11 n11
  have d12 := dist_three_of_adj hc h2 b2 da d5 a5 a12 n12
  have d13 := dist_three_of_adj hc h2 b2 da d5 a5 a13 n13
  have d14 := dist_three_of_adj hc h2 b2 db d6 a6 a14 n14
  have d15 := dist_three_of_adj hc h2 b2 db d6 a6 a15 n15
  have d16 := dist_three_of_adj hc h2 b2 db d7 a7 a16 n16
  have d17 := dist_three_of_adj hc h2 b2 db d7 a7 a17 n17
  have d18 := dist_three_of_adj hc h2 b2 dc d8 a8 a18 n18
  have d19 := dist_three_of_adj hc h2 b2 dc d8 a8 a19 n19
  have d20 := dist_three_of_adj hc h2 b2 dc d9 a9 a20 n20
  have d21 := dist_three_of_adj hc h2 b2 dc d9 a9 a21 n21
  let f : ℕ → V := fun i => [x, a, b, c, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21].getD i x
  have hdist : ∀ i < 22, G.dist x (f i) = chartLayer i := by
    intro i hi
    interval_cases i
    exacts [dx, da, db, dc, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18,
      d19, d20, d21]
  have hadj : ∀ i, 0 < i → i < 22 → G.Adj (f (par i)) (f i) := by
    intro i h0 hi
    interval_cases i
    exacts [ha, hb, hcx, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, a20, a21]
  have hnbr : ∀ i < 10, ∀ w, G.Adj (f i) w →
      ∃ j < 22, (j = par i ∧ 0 < i ∨ par j = i ∧ 0 < j) ∧ w = f j := by
    intro i hi w hw
    interval_cases i
    · rcases cl0 w hw with rfl | rfl | rfl
      exacts [⟨1, by decide, by decide, rfl⟩, ⟨2, by decide, by decide, rfl⟩,
        ⟨3, by decide, by decide, rfl⟩]
    · rcases cl1 w hw with rfl | rfl | rfl
      exacts [⟨0, by decide, by decide, rfl⟩, ⟨4, by decide, by decide, rfl⟩,
        ⟨5, by decide, by decide, rfl⟩]
    · rcases cl2 w hw with rfl | rfl | rfl
      exacts [⟨0, by decide, by decide, rfl⟩, ⟨6, by decide, by decide, rfl⟩,
        ⟨7, by decide, by decide, rfl⟩]
    · rcases cl3 w hw with rfl | rfl | rfl
      exacts [⟨0, by decide, by decide, rfl⟩, ⟨8, by decide, by decide, rfl⟩,
        ⟨9, by decide, by decide, rfl⟩]
    · rcases cl4 w hw with rfl | rfl | rfl
      exacts [⟨1, by decide, by decide, rfl⟩, ⟨10, by decide, by decide, rfl⟩,
        ⟨11, by decide, by decide, rfl⟩]
    · rcases cl5 w hw with rfl | rfl | rfl
      exacts [⟨1, by decide, by decide, rfl⟩, ⟨12, by decide, by decide, rfl⟩,
        ⟨13, by decide, by decide, rfl⟩]
    · rcases cl6 w hw with rfl | rfl | rfl
      exacts [⟨2, by decide, by decide, rfl⟩, ⟨14, by decide, by decide, rfl⟩,
        ⟨15, by decide, by decide, rfl⟩]
    · rcases cl7 w hw with rfl | rfl | rfl
      exacts [⟨2, by decide, by decide, rfl⟩, ⟨16, by decide, by decide, rfl⟩,
        ⟨17, by decide, by decide, rfl⟩]
    · rcases cl8 w hw with rfl | rfl | rfl
      exacts [⟨3, by decide, by decide, rfl⟩, ⟨18, by decide, by decide, rfl⟩,
        ⟨19, by decide, by decide, rfl⟩]
    · rcases cl9 w hw with rfl | rfl | rfl
      exacts [⟨3, by decide, by decide, rfl⟩, ⟨20, by decide, by decide, rfl⟩,
        ⟨21, by decide, by decide, rfl⟩]
  -- injectivity: labels of one layer with equal images have equal parents, hence are siblings
  have hsib : ∀ i, 4 ≤ i → i < 22 → f i ≠ f (sib i) := by
    intro i hi hi'
    interval_cases i
    exacts [n45, n45.symm, n67, n67.symm, n89, n89.symm, n1011, n1011.symm, n1213, n1213.symm,
      n1415, n1415.symm, n1617, n1617.symm, n1819, n1819.symm, n2021, n2021.symm]
  have hlay : ∀ i < 22, ∀ j < 22, f i = f j → chartLayer i = chartLayer j := fun i hi j hj e => by
    rw [← hdist i hi, ← hdist j hj, e]
  have hone : ∀ i < 4, ∀ j < 4, f i = f j → i = j := by
    intro i hi j hj e
    have hl := hlay i (by omega) j (by omega) e
    interval_cases i <;> interval_cases j
    all_goals first
      | rfl
      | exact absurd hl (by decide)
      | exact absurd e hab | exact absurd e hab.symm | exact absurd e hac
      | exact absurd e hac.symm | exact absurd e hbc | exact absurd e hbc.symm
  have hup : ∀ i < 22, ∀ j < 22, 4 ≤ i → f i = f j → f (par i) = f (par j) := by
    intro i hi j hj h4 e
    have hl := hlay i hi j hj e
    have li := hdist i hi
    have lj := hdist j hj
    have lpi := hdist (par i) (par_lt i hi)
    have lpj := hdist (par j) (par_lt j hj)
    have ei := lay_par i hi (by omega)
    have lt := lay_two_three i hi h4
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h => by
      subst h
      have : chartLayer 0 = 0 := rfl
      omega
    have ej := lay_par j hj hj0
    have pi := hadj i (by omega) hi
    have pj := hadj j hj0 hj
    rw [e] at pi
    rcases lt with l | l
    · exact eq_of_surplus_eq_zero (i := 1) rfl b2 (by omega) (by omega) (by omega) pi pj
    · exact eq_of_surplus_eq_zero (i := 2) rfl b3 (by omega) (by omega) (by omega) pi pj
  have htwo : ∀ i < 10, ∀ j < 10, f i = f j → i = j := by
    intro i hi j hj e
    have hl := hlay i (by omega) j (by omega) e
    by_cases h4 : 4 ≤ i
    · have hp := hone (par i) (par_lt_four i hi) (par j) (par_lt_four j hj)
        (hup i (by omega) j (by omega) h4 e)
      rcases par_eq_sib i (by omega) j (by omega) ⟨h4, hl, hp⟩ with h | h
      · exact h.symm
      · rw [h] at e
        exact absurd e (hsib i h4 (by omega))
    · by_cases h4' : 4 ≤ j
      · have := lay_le_one i (by omega)
        have := lay_two_three j (by omega) h4'
        omega
      · exact hone i (by omega) j (by omega) e
  have hinj : ∀ i < 22, ∀ j < 22, f i = f j → i = j := by
    intro i hi j hj e
    have hl := hlay i hi j hj e
    by_cases h10 : 10 ≤ i
    · have hp := htwo (par i) (par_lt_ten i hi) (par j) (par_lt_ten j hj)
        (hup i hi j hj (by omega) e)
      rcases par_eq_sib i hi j hj ⟨by omega, hl, hp⟩ with h | h
      · exact h.symm
      · rw [h] at e
        exact absurd e (hsib i (by omega) hi)
    · by_cases h10' : 10 ≤ j
      · have := lay_le_two i (by omega)
        have := lay_three j hj h10'
        omega
      · exact htwo i (by omega) j (by omega) e
  refine ⟨f, ⟨rfl, hadj, hdist, hnbr, hinj, fun i hi hi' w hw e => ?_⟩, rfl, rfl, rfl⟩
  have li := hdist i hi'
  have lpi := hdist (par i) (par_lt i hi')
  have ei := lay_par i hi' (by omega)
  have l3 := lay_three i hi' hi
  exact eq_of_surplus_eq_zero (i := 2) rfl b3 (by omega) e (by omega) hw.symm
    (hadj i (by omega) hi')

end Exists

namespace IsTree

variable {x : V} {f : ℕ → V}

/-- **Automorphisms.** A labelling composed with an automorphism of the labelled tree is a
labelling. -/
theorem comp (hf : IsTree G x f) {σ : ℕ → ℕ} (hσ : IsAut σ) : IsTree G x (f ∘ σ) := by
  obtain ⟨h0, hmap, hinj, hsurj⟩ := hσ
  have pos : ∀ i < 22, 0 < i → 0 < σ i := fun i hi hpos =>
    Nat.pos_of_ne_zero fun e => absurd (hinj i hi 0 (by omega) (e.trans h0.symm)) (by omega)
  refine ⟨by simp [h0, hf.root], fun i h0' hi => ?_, fun i hi => ?_, fun i hi w hw => ?_,
    fun i hi j hj e => hinj i hi j hj (hf.inj _ (hmap i hi).1 _ (hmap j hj).1 e),
    fun i hi hi' w hw e => ?_⟩
  · have := hf.adj (σ i) (pos i hi h0') (hmap i hi).1
    rw [(hmap i hi).2.2] at this
    exact this
  · change G.dist x (f (σ i)) = chartLayer i
    rw [hf.dist _ (hmap i hi).1, (hmap i hi).2.1]
  · have hσi : σ i < 10 := lt_ten_of_lay (σ i) (hmap i (by omega)).1
      (by rw [(hmap i (by omega)).2.1]; exact lay_le_two i hi)
    obtain ⟨j, hj, hpj, rfl⟩ := hf.nbr (σ i) hσi w hw
    obtain ⟨j', hj', rfl⟩ := hsurj j hj
    refine ⟨j', hj', ?_, rfl⟩
    rcases hpj with ⟨e, hpos⟩ | ⟨e, hpos⟩
    · left
      rw [(hmap i (by omega)).2.2] at e
      refine ⟨hinj j' hj' (par i) (par_lt i (by omega)) e, Nat.pos_of_ne_zero fun e0 => ?_⟩
      subst e0
      rw [h0] at hpos
      exact absurd hpos (lt_irrefl 0)
    · right
      rw [(hmap j' hj').2.2] at e
      refine ⟨hinj (par j') (par_lt j' hj') i (by omega) e, Nat.pos_of_ne_zero fun e0 => ?_⟩
      subst e0
      rw [h0] at hpos
      exact absurd hpos (lt_irrefl 0)
  · have hσi : 10 ≤ σ i := ten_le_of_lay (σ i) (hmap i hi').1
      (by rw [(hmap i hi').2.1]; exact lay_three i hi' hi)
    have := hf.up (σ i) hσi (hmap i hi').1 w hw e
    rw [(hmap i hi').2.2] at this
    exact this

/-- Every vertex of layer one is labelled. -/
theorem cover₁ (hf : IsTree G x f) {v : V} (hv : G.Adj x v) :
    ∃ i, 0 < i ∧ i < 4 ∧ f i = v := by
  rw [← hf.root] at hv
  obtain ⟨j, hj, hp, rfl⟩ := hf.nbr 0 (by omega) v hv
  rcases hp with ⟨-, h⟩ | ⟨e, hpos⟩
  · omega
  · exact ⟨j, hpos, lt_four_of_par j hj e hpos, rfl⟩

/-- Every vertex of layer two is labelled. -/
theorem cover₂ (hf : IsTree G x f) (hc : G.Connected) {v : V} (hv : G.dist x v = 2) :
    ∃ i, 4 ≤ i ∧ i < 10 ∧ f i = v := by
  obtain ⟨u, huv, hu⟩ := exists_parent hc x (by omega : 0 < G.dist x v)
  obtain ⟨i, hi0, hi, rfl⟩ := hf.cover₁ (SimpleGraph.dist_eq_one_iff_adj.mp (by omega : G.dist x u = 1))
  obtain ⟨j, hj, hp, rfl⟩ := hf.nbr i (by omega) v huv
  have lj := hf.dist j hj
  rcases hp with ⟨rfl, -⟩ | ⟨e, -⟩
  · have := lay_par_zero i hi hi0
    omega
  · exact ⟨j, (layer_two_of_par j hj i hi hi0 e).1, (layer_two_of_par j hj i hi hi0 e).2, rfl⟩

/-- Every vertex of layer three is labelled. -/
theorem cover₃ (hf : IsTree G x f) (hc : G.Connected) {v : V} (hv : G.dist x v = 3) :
    ∃ i, 10 ≤ i ∧ i < 22 ∧ f i = v := by
  obtain ⟨u, huv, hu⟩ := exists_parent hc x (by omega : 0 < G.dist x v)
  obtain ⟨i, hi4, hi, rfl⟩ := hf.cover₂ hc (by omega : G.dist x u = 2)
  obtain ⟨j, hj, hp, rfl⟩ := hf.nbr i hi v huv
  have lj := hf.dist j hj
  rcases hp with ⟨rfl, -⟩ | ⟨e, -⟩
  · have := lay_par_one i hi hi4
    omega
  · exact ⟨j, layer_three_of_par j hj i hi hi4 e, hj, rfl⟩

/-- The path from the root to a label of layer three. -/
theorem path_three (hf : IsTree G x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22) :
    G.Adj x (f (anc l)) ∧ G.Adj (f (anc l)) (f (par l)) ∧ G.Adj (f (par l)) (f l) := by
  obtain ⟨ha0, ha, -, hp, hp', pa, -⟩ := anc_of_three l hl' hl
  have a1 := hf.adj (anc l) ha0 (by omega)
  rw [pa, hf.root] at a1
  have a2 := hf.adj (par l) (by omega) (by omega)
  rw [par_par_eq_anc l hl' hl] at a2
  exact ⟨a1, a2, hf.adj l (by omega) hl'⟩

/-- The distances from the root along the path to a label of layer three. -/
theorem dists_three (hf : IsTree G x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22) :
    G.dist x (f l) = 3 ∧ G.dist x (f (par l)) = 2 ∧ G.dist x (f (anc l)) = 1 := by
  obtain ⟨-, ha, la, hp, hp', -, lp⟩ := anc_of_three l hl' hl
  exact ⟨(hf.dist l hl').trans (lay_three l hl' hl), (hf.dist _ (by omega)).trans lp,
    (hf.dist _ (by omega)).trans la⟩

/-- A label of layer three is at distance two from its branch. -/
theorem dist_anc (hf : IsTree G x f) (hc : G.Connected) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22) :
    G.dist (f (anc l)) (f l) = 2 := by
  obtain ⟨-, ha, la, hp, hp', -⟩ := anc_of_three l hl' hl
  have a1 := hf.adj (par l) (by omega) (by omega)
  rw [par_par_eq_anc l hl' hl] at a1
  have le := dist_le_two_of_adj hc a1 (hf.adj l (by omega) hl')
  have t := dist_le_dist_add hc x (f (anc l)) (f l)
  rw [hf.dist l hl', hf.dist (anc l) (by omega), lay_three l hl' hl, la] at t
  omega

/-- **Charts.** A labelling `g` that agrees with the tree on `0–21`, and a chart `E` that
contains every tree edge: the tree edges are edges, and the chart covers the neighbours of the
labels `0–9`. -/
theorem adj_of_tree (hf : IsTree G x f) {g : ℕ → V} (hg : ∀ i < 22, g i = f i) {j : ℕ}
    (hj0 : 0 < j) (hj : j < 22) : G.Adj (g (par j)) (g j) := by
  rw [hg j hj, hg (par j) (par_lt j hj)]
  exact hf.adj j hj0 hj

/-- The tree edges are edges of the graph. -/
theorem tree_adj (hf : IsTree G x f) {g : ℕ → V} (hg : ∀ i < 22, g i = f i) :
    ∀ e ∈ tree, G.Adj (g e.1) (g e.2) := by
  intro e he
  obtain ⟨h0, h22, hp⟩ := tree_spec e he
  rw [← hp]
  exact hf.adj_of_tree hg h0 h22

/-- **One edge inside layer three.** If every edge inside layer three has an end at `f a` or
`f b`, a label of layer three other than `a, b` has no neighbour in layer three. -/
theorem flat_of_hor (hf : IsTree G x f) {a b : ℕ}
    (hor : ∀ {c d}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d → c = f a ∨ c = f b)
    (ha : a < 22) (hb : b < 22) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22) (hla : l ≠ a)
    (hlb : l ≠ b) : ∀ w, G.Adj (f l) w → G.dist x w ≠ 3 := by
  intro w hw e
  rcases hor (hf.dists_three hl hl').1 e hw with h | h
  · exact hla (hf.inj l hl' a ha h)
  · exact hlb (hf.inj l hl' b hb h)

/-- **One edge inside layer three.** If every edge inside layer three has an end at `f a` or
`f b`, the only neighbour of `f a` in layer three is `f b`. -/
theorem one_of_hor {a b : ℕ}
    (hor : ∀ {c d}, G.dist x c = 3 → G.dist x d = 3 → G.Adj c d → c = f a ∨ c = f b)
    (da : G.dist x (f a) = 3) : ∀ w, G.Adj (f a) w → G.dist x w = 3 → w = f b := by
  intro w hw e
  rcases hor e da hw.symm with h | h
  · rw [h] at hw
    exact absurd hw G.irrefl
  · exact h

theorem closed (hf : IsTree G x f) {g : ℕ → V} (hg : ∀ i < 22, g i = f i) {E : List (ℕ × ℕ)}
    (hE : ∀ j < 22, 0 < j → (par j, j) ∈ E) :
    ∀ i < 10, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j := by
  intro i hi w hw
  rw [hg i (by omega)] at hw
  obtain ⟨j, hj, hp, rfl⟩ := hf.nbr i hi w hw
  rcases hp with ⟨rfl, hpos⟩ | ⟨e, hpos⟩
  · exact ⟨par i, Or.inr (hE i (by omega) hpos), (hg _ (par_lt i (by omega))).symm⟩
  · refine ⟨j, Or.inl ?_, (hg j hj).symm⟩
    rw [← e]
    exact hE j hj hpos

section Rim

variable [Fintype V] [DecidableRel G.Adj]

/-- **Rim, no neighbour in layer three.** A vertex of layer three with no neighbour in layer
three has two neighbours other than its parent, both in layer four. -/
theorem rim_two (hf : IsTree G x f) (hc : G.Connected) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22)
    (hd : G.degree (f l) = 3) (flat : ∀ w, G.Adj (f l) w → G.dist x w ≠ 3) :
    ∃ r r', G.Adj (f l) r ∧ G.Adj (f l) r' ∧ G.dist x r = 4 ∧ G.dist x r' = 4 ∧
      ∀ w, G.Adj (f l) w → w = f (par l) ∨ w = r ∨ w = r' := by
  obtain ⟨r, r', -, hr, hr', ar, ar', cl⟩ := exists_other_nbrs hd (hf.adj l (by omega) hl').symm
  have dl : G.dist x (f l) = 3 := (hf.dist l hl').trans (lay_three l hl' hl)
  have four : ∀ {w}, G.Adj (f l) w → w ≠ f (par l) → G.dist x w = 4 := fun {w} hw hne => by
    have e := dist_adj_le hc x hw
    have e2 : G.dist x w ≠ 2 := fun e2 => hne (hf.up l hl hl' w hw e2)
    have e3 := flat w hw
    omega
  exact ⟨r, r', ar, ar', four ar hr, four ar' hr', cl⟩

/-- **Rim, one known neighbour.** A vertex of layer three with a neighbour `u` outside layer two
that is its only possible neighbour in layer three has a third neighbour, in layer four. -/
theorem rim_one (hf : IsTree G x f) (hc : G.Connected) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22)
    (hd : G.degree (f l) = 3) {u : V} (hu : G.Adj (f l) u) (hu2 : G.dist x u ≠ 2)
    (flat : ∀ w, G.Adj (f l) w → G.dist x w = 3 → w = u) :
    ∃ r, G.Adj (f l) r ∧ G.dist x r = 4 ∧
      ∀ w, G.Adj (f l) w → w = f (par l) ∨ w = u ∨ w = r := by
  have dp : G.dist x (f (par l)) = 2 := by
    rw [hf.dist _ (par_lt l hl')]
    have := lay_par l hl' (by omega)
    have := lay_three l hl' hl
    omega
  have hpu : f (par l) ≠ u := fun e => hu2 (e ▸ dp)
  obtain ⟨r, ar, hrp, hru, cl⟩ := exists_third_nbr hd (hf.adj l (by omega) hl').symm hu hpu
  have dl : G.dist x (f l) = 3 := (hf.dist l hl').trans (lay_three l hl' hl)
  have e := dist_adj_le hc x ar
  have e2 : G.dist x r ≠ 2 := fun e2 => hrp (hf.up l hl hl' r ar e2)
  have e3 : G.dist x r ≠ 3 := fun e3 => hru (flat r ar e3)
  exact ⟨r, ar, by omega, cl⟩

/-- **Rim, two known neighbours.** A vertex of layer three with two distinct neighbours outside
layer two has no other neighbour than these and its parent. -/
theorem rim_three (hf : IsTree G x f) {l : ℕ} (hl : 10 ≤ l) (hl' : l < 22)
    (hd : G.degree (f l) = 3) {u u' : V} (hu : G.Adj (f l) u) (hu' : G.Adj (f l) u')
    (hu2 : G.dist x u ≠ 2) (hu2' : G.dist x u' ≠ 2) (huu : u ≠ u') :
    ∀ w, G.Adj (f l) w → w = f (par l) ∨ w = u ∨ w = u' := by
  have dp : G.dist x (f (par l)) = 2 := by
    rw [hf.dist _ (par_lt l hl')]
    have := lay_par l hl' (by omega)
    have := lay_three l hl' hl
    omega
  exact nbrs_eq_of_three hd (hf.adj l (by omega) hl').symm hu hu' (fun e => hu2 (e ▸ dp))
    (fun e => hu2' (e ▸ dp)) huu

end Rim

end IsTree

end RootedTree

end MathProofs.ErdosGyarfas.DiameterFour
