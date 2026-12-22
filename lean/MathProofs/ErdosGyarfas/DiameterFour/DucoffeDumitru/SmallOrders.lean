import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Doubling

/-!
# Small general orders `n ≤ 9` (analytical) and neighborhood-matching bounds (PR #140)

Proves purely analytically (zero certificates, zero search):

* **Neighborhood matching bound** (`one_add_three_mul_sub_matched_le`,
  `one_add_two_mul_degree_le`, `two_add_two_mul_degree_le_of_odd`): in any `C₄`-free finite simple
  graph of minimum degree at least three, every vertex `v` of degree `d` with `m` matched
  neighbours inside `N(v)` (`m` even, `m ≤ d`) satisfies `1 + 3d - m ≤ |V|`, hence
  `1 + 2d ≤ |V|`, and `2 + 2d ≤ |V|` whenever `d` is odd;
* **Order `n ≤ 9` theorem** (`hasCycleOfLength_four_of_le_9`, `hasDyadicCycle_of_le_9`,
  `no_min_counterexample_le_9`): every nonempty finite simple graph of order at most `9` and
  minimum degree at least three contains a `C₄` (hence a dyadic cycle).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph Finset

universe u

section NeighborhoodMatching

variable {V : Type u} {G : SimpleGraph V}

/-- In a `C₄`-free graph, any neighbour `u` of `v` has at most one neighbour inside `N(v)`. -/
theorem neighbor_adj_unique_of_no_c4 (no4 : ¬HasCycleOfLength G 4) {v u a b : V}
    (hvu : G.Adj v u) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hua : G.Adj u a) (hub : G.Adj u b) : a = b := by
  by_contra hab
  exact no4 (hasCycleOfLength_four hva hua.symm hub hvb.symm hvu.ne hab)

/-- In a `C₄`-free graph, two distinct neighbours of `v` share no common neighbour outside
`{v} ∪ N(v)`. -/
theorem common_outside_nbr_eq_of_no_c4 (no4 : ¬HasCycleOfLength G 4) {v u₁ u₂ w : V}
    (hv1 : G.Adj v u₁) (hv2 : G.Adj v u₂) (hwv : w ≠ v)
    (h1w : G.Adj u₁ w) (h2w : G.Adj u₂ w) : u₁ = u₂ := by
  by_contra hne
  exact no4 (hasCycleOfLength_four hv1 h1w h2w.symm hv2.symm hwv.symm hne)

variable [Fintype V] [DecidableRel G.Adj]

/-- The set of neighbours of `v` that have a neighbour inside `N(v)`. -/
def matchedNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => ∃ w ∈ G.neighborFinset v, G.Adj u w

/-- The number of matched neighbours in `N(v)` is even in a `C₄`-free graph (each matched vertex
has a unique partner in `N(v)`). -/
theorem even_card_matchedNbrs_of_no_c4 (no4 : ¬HasCycleOfLength G 4) (v : V) :
    Even #(matchedNbrs G v) := by
  classical
  -- Induced subgraph G[matchedNbrs G v] is 1-regular, so sum of degrees = #(matchedNbrs G v) is even!
  let M := matchedNbrs G v
  let GM : SimpleGraph M := G.induce (M : Set V)
  have h1reg : ∀ x : M, GM.degree x = 1 := by
    intro ⟨u, hu⟩
    have hu_fil := Finset.mem_filter.mp hu
    have hvu : G.Adj v u := (G.mem_neighborFinset _ _).mp hu_fil.1
    obtain ⟨w, hwN, huw⟩ := hu_fil.2
    have hvw : G.Adj v w := (G.mem_neighborFinset _ _).mp hwN
    have hwM : w ∈ M := Finset.mem_filter.mpr ⟨hwN, u, hu_fil.1, huw.symm⟩
    rw [← GM.card_neighborFinset_eq_degree]
    have heq : GM.neighborFinset ⟨u, hu⟩ = {⟨w, hwM⟩} := by
      ext ⟨z, hz⟩
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.mk.injEq]
      constructor
      · intro huz
        have hvz : G.Adj v z := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz).1
        exact neighbor_adj_unique_of_no_c4 no4 hvu hvz hvw huz huw
      · rintro rfl; exact huw
    rw [heq, Finset.card_singleton]
  have hsum := GM.sum_degrees_eq_twice_card_edges
  have hlhs : ∑ x : M, GM.degree x = #M := by
    rw [Finset.sum_congr rfl fun x _ => h1reg x, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, smul_eq_mul, mul_one]
  dsimp only [M] at hlhs
  rw [hlhs] at hsum
  exact ⟨#GM.edgeFinset, by omega⟩

/-- **Neighborhood matching bound.** In any `C₄`-free finite simple graph with minimum degree at
least three, every vertex `v` satisfies `1 + 3 * d(v) - |matchedNbrs G v| ≤ |V|`. -/
theorem one_add_three_mul_sub_matched_le (hmin : ∀ u : V, 3 ≤ G.degree u)
    (no4 : ¬HasCycleOfLength G 4) (v : V) :
    1 + 3 * G.degree v - #(matchedNbrs G v) ≤ Fintype.card V := by
  classical
  let B1 : Finset V := insert v (G.neighborFinset v)
  have hv_not : v ∉ G.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
  have hcardB1 : #B1 = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree]
  let outNbrs (u : V) : Finset V := G.neighborFinset u \ B1
  -- The sets outNbrs u for u ∈ N(v) are pairwise disjoint and contained in univ \ B1
  have hdisj : (G.neighborFinset v : Set V).PairwiseDisjoint outNbrs := by
    intro u₁ hu₁ u₂ hu₂ hne
    show Disjoint (outNbrs u₁) (outNbrs u₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    have hwv : w ≠ v := fun h => hw₁.2 (h ▸ Finset.mem_insert_self _ _)
    exact hne (common_outside_nbr_eq_of_no_c4 no4
      ((G.mem_neighborFinset _ _).mp hu₁) ((G.mem_neighborFinset _ _).mp hu₂) hwv hw₁.1 hw₂.1)
  have hbi_sub : (G.neighborFinset v).biUnion outNbrs ⊆ Finset.univ \ B1 := by
    intro w hw
    obtain ⟨u, _, hwu⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hwu).2⟩
  have hsum_le : ∑ u ∈ G.neighborFinset v, #(outNbrs u) ≤ Fintype.card V - #B1 := by
    rw [← Finset.card_biUnion hdisj]
    have hle := Finset.card_le_card hbi_sub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B1), Finset.card_univ] at hle
    exact hle
  -- Lower bound #(outNbrs u): ≥ 1 if u ∈ matchedNbrs G v, and ≥ 2 otherwise!
  have hout_ge : ∀ u ∈ G.neighborFinset v,
      (if u ∈ matchedNbrs G v then 1 else 2) ≤ #(outNbrs u) := by
    intro u hu
    have hvu : G.Adj v u := (G.mem_neighborFinset _ _).mp hu
    have hcard_inter : #(G.neighborFinset u ∩ B1) ≤ if u ∈ matchedNbrs G v then 2 else 1 := by
      split_ifs with hm
      · obtain ⟨w, hwN, huw⟩ := (Finset.mem_filter.mp hm).2
        have hvw : G.Adj v w := (G.mem_neighborFinset _ _).mp hwN
        have hsub : G.neighborFinset u ∩ B1 ⊆ {v, w} := by
          intro z hz
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases Finset.mem_insert.mp hz.2 with rfl | hzN
          · exact Or.inl rfl
          · exact Or.inr (neighbor_adj_unique_of_no_c4 no4 hvu
              ((G.mem_neighborFinset _ _).mp hzN) hvw hz.1 huw)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      · have hsub : G.neighborFinset u ∩ B1 ⊆ {v} := by
          intro z hz
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
          rw [Finset.mem_singleton]
          rcases Finset.mem_insert.mp hz.2 with rfl | hzN
          · rfl
          · exact (hm (Finset.mem_filter.mpr ⟨hu, z, hzN, hz.1⟩)).elim
        exact le_trans (Finset.card_le_card hsub) (by simp)
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u) B1
    rw [G.card_neighborFinset_eq_degree] at hpart
    have hu3 := hmin u
    change #(outNbrs u) + #(G.neighborFinset u ∩ B1) = G.degree u at hpart
    split_ifs at hcard_inter ⊢ <;> omega
  have hsum_lo : ∑ u ∈ G.neighborFinset v, (if u ∈ matchedNbrs G v then 1 else 2) ≤
      ∑ u ∈ G.neighborFinset v, #(outNbrs u) := Finset.sum_le_sum hout_ge
  -- Evaluate the LHS sum: 2 * d(v) - #(matchedNbrs G v)
  have hM_sub : matchedNbrs G v ⊆ G.neighborFinset v := Finset.filter_subset _ _
  have hM_le : #(matchedNbrs G v) ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card hM_sub
  have hsum_eval : ∑ u ∈ G.neighborFinset v, (if u ∈ matchedNbrs G v then 1 else 2) +
      #(matchedNbrs G v) = 2 * G.degree v := by
    have : ∑ u ∈ G.neighborFinset v, ((if u ∈ matchedNbrs G v then 1 else 2) +
        (if u ∈ matchedNbrs G v then 1 else 0)) = 2 * G.degree v := by
      have h2 : ∀ u ∈ G.neighborFinset v,
          (if u ∈ matchedNbrs G v then 1 else 2) + (if u ∈ matchedNbrs G v then 1 else 0) = 2 := by
        intro u _; split_ifs <;> rfl
      rw [Finset.sum_congr rfl h2, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul,
        mul_comm]
    rw [Finset.sum_add_distrib] at this
    have hcnt : ∑ u ∈ G.neighborFinset v, (if u ∈ matchedNbrs G v then 1 else 0) =
        #(matchedNbrs G v) := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hM_sub, Nat.cast_id]
    omega
  have hB1_le : #B1 ≤ Fintype.card V := by
    calc #B1 ≤ #(Finset.univ : Finset V) := Finset.card_le_univ B1
      _ = Fintype.card V := Finset.card_univ
  omega

/-- Every vertex in a `C₄`-free graph of minimum degree at least three satisfies `1 + 2d(v) ≤ |V|`. -/
theorem one_add_two_mul_degree_le (hmin : ∀ u : V, 3 ≤ G.degree u)
    (no4 : ¬HasCycleOfLength G 4) (v : V) :
    1 + 2 * G.degree v ≤ Fintype.card V := by
  have h1 := one_add_three_mul_sub_matched_le hmin no4 v
  have h2 : #(matchedNbrs G v) ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- Every vertex of **odd** degree in a `C₄`-free graph of minimum degree at least three satisfies
`2 + 2d(v) ≤ |V|`. -/
theorem two_add_two_mul_degree_le_of_odd (hmin : ∀ u : V, 3 ≤ G.degree u)
    (no4 : ¬HasCycleOfLength G 4) {v : V} (hodd : Odd (G.degree v)) :
    2 + 2 * G.degree v ≤ Fintype.card V := by
  have h1 := one_add_three_mul_sub_matched_le hmin no4 v
  have h2 : #(matchedNbrs G v) ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨m, hm⟩ := even_card_matchedNbrs_of_no_c4 no4 v
  obtain ⟨k, hk⟩ := hodd
  omega

/-- No vertex of degree `4` can exist in a `C₄`-free graph of order `≤ 9` with `δ ≥ 3`. -/
private theorem degree_ne_four_of_le_9 (hmin : ∀ u : V, 3 ≤ G.degree u)
    (no4 : ¬HasCycleOfLength G 4) (hle9 : Fintype.card V ≤ 9) (h : V) : G.degree h ≠ 4 := by
  classical
  intro dh
  have hmatch_le := one_add_three_mul_sub_matched_le hmin no4 h
  have hM_sub : matchedNbrs G h ⊆ G.neighborFinset h := Finset.filter_subset _ _
  have hM_card : #(matchedNbrs G h) = 4 := by
    have : #(matchedNbrs G h) ≤ 4 := by
      rw [← dh, ← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card hM_sub
    omega
  have hM_eq : matchedNbrs G h = G.neighborFinset h :=
    Finset.eq_of_subset_of_card_le hM_sub (by rw [G.card_neighborFinset_eq_degree, dh, hM_card])
  -- Partition N(h) into two matched pairs {a₁, b₁} and {a₂, b₂}
  have hN_card : #(G.neighborFinset h) = 4 := by rw [G.card_neighborFinset_eq_degree, dh]
  obtain ⟨a₁, ha₁N⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset h))
  obtain ⟨b₁, hb₁N, ha₁b₁⟩ := (Finset.mem_filter.mp (hM_eq.symm ▸ ha₁N)).2
  have ha₁_ne_b₁ : a₁ ≠ b₁ := ha₁b₁.ne
  have hha₁ : G.Adj h a₁ := (G.mem_neighborFinset _ _).mp ha₁N
  have hhb₁ : G.Adj h b₁ := (G.mem_neighborFinset _ _).mp hb₁N
  let rem := (G.neighborFinset h).erase a₁ |>.erase b₁
  have hrem_card : #rem = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₁_ne_b₁.symm, hb₁N⟩),
      Finset.card_erase_of_mem ha₁N, hN_card]
  obtain ⟨a₂, b₂, ha₂_ne_b₂, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have ha₂_in : a₂ ∈ rem := by rw [hrem_eq]; simp
  have hb₂_in : b₂ ∈ rem := by rw [hrem_eq]; simp
  have ha₂N : a₂ ∈ G.neighborFinset h := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₂_in)
  have hb₂N : b₂ ∈ G.neighborFinset h := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₂_in)
  have hha₂ : G.Adj h a₂ := (G.mem_neighborFinset _ _).mp ha₂N
  have hhb₂ : G.Adj h b₂ := (G.mem_neighborFinset _ _).mp hb₂N
  have ha₂_ne_a₁ : a₂ ≠ a₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha₂_in)
  have ha₂_ne_b₁ : a₂ ≠ b₁ := Finset.ne_of_mem_erase ha₂_in
  have hb₂_ne_a₁ : b₂ ≠ a₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb₂_in)
  have hb₂_ne_b₁ : b₂ ≠ b₁ := Finset.ne_of_mem_erase hb₂_in
  -- a₂'s partner in N(h) must be b₂ (cannot be a₁ or b₁ by neighbor_adj_unique_of_no_c4)
  have ha₂b₂ : G.Adj a₂ b₂ := by
    obtain ⟨w, hwN, ha₂w⟩ := (Finset.mem_filter.mp (hM_eq.symm ▸ ha₂N)).2
    have hhw : G.Adj h w := (G.mem_neighborFinset _ _).mp hwN
    by_cases hwa₁ : w = a₁
    · subst hwa₁
      exact (ha₂_ne_b₁ (neighbor_adj_unique_of_no_c4 no4 hha₁ hha₂ hhb₁ ha₂w.symm ha₁b₁)).elim
    · by_cases hwb₁ : w = b₁
      · subst hwb₁
        exact (ha₂_ne_a₁ (neighbor_adj_unique_of_no_c4 no4 hhb₁ hha₂ hha₁ ha₂w.symm ha₁b₁.symm)).elim
      · have hw_rem : w ∈ rem := Finset.mem_erase.mpr ⟨hwb₁, Finset.mem_erase.mpr ⟨hwa₁, hwN⟩⟩
        rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at hw_rem
        rcases hw_rem with rfl | rfl
        · exact (ha₂w.ne rfl).elim
        · exact ha₂w
  -- B₁ = {h, a₁, b₁, a₂, b₂} has size 5
  let B1 : Finset V := insert h (G.neighborFinset h)
  have hv_not : h ∉ G.neighborFinset h := by simp [SimpleGraph.mem_neighborFinset]
  have hcardB1 : #B1 = 5 := by rw [Finset.card_insert_of_notMem hv_not, hN_card]
  -- Each u ∈ {a₁, b₁, a₂, b₂} has a neighbour outside B₁ (since deg ≥ 3 and only h and its partner in B₁)
  have hex_out : ∀ u ∈ G.neighborFinset h, ∃ x, x ∉ B1 ∧ G.Adj u x := by
    intro u hu
    obtain ⟨w, hwN, huw⟩ := (Finset.mem_filter.mp (hM_eq.symm ▸ hu)).2
    have hhu := (G.mem_neighborFinset _ _).mp hu
    have hhw := (G.mem_neighborFinset _ _).mp hwN
    have hsub : G.neighborFinset u ∩ B1 ⊆ {h, w} := by
      intro z hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_insert.mp hz.2 with rfl | hzN
      · exact Or.inl rfl
      · exact Or.inr (neighbor_adj_unique_of_no_c4 no4 hhu
          ((G.mem_neighborFinset _ _).mp hzN) hhw hz.1 huw)
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u) B1
    rw [G.card_neighborFinset_eq_degree] at hpart
    have hle2 : #(G.neighborFinset u ∩ B1) ≤ 2 := le_trans (Finset.card_le_card hsub) Finset.card_le_two
    have hu3 := hmin u
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset u \ B1))
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hx
    exact ⟨x, hx.2, hx.1⟩
  obtain ⟨x₁, hx₁B, ha₁x₁⟩ := hex_out a₁ ha₁N
  obtain ⟨y₁, hy₁B, hb₁y₁⟩ := hex_out b₁ hb₁N
  obtain ⟨x₂, hx₂B, ha₂x₂⟩ := hex_out a₂ ha₂N
  obtain ⟨y₂, hy₂B, hb₂y₂⟩ := hex_out b₂ hb₂N
  -- x₁, y₁, x₂, y₂ are pairwise distinct (common_outside_nbr_eq_of_no_c4)
  have out_ne : ∀ {u₁ u₂ z₁ z₂ : V}, G.Adj h u₁ → G.Adj h u₂ → u₁ ≠ u₂ →
      z₁ ∉ B1 → G.Adj u₁ z₁ → G.Adj u₂ z₂ → z₁ ≠ z₂ := by
    intro u₁ u₂ z₁ z₂ hu₁ hu₂ hne hz₁B h1 h2 heq
    subst heq
    exact hne (common_outside_nbr_eq_of_no_c4 no4 hu₁ hu₂
      (fun heq' => hz₁B (by rw [heq']; exact Finset.mem_insert_self _ _)) h1 h2)
  have hx₁y₁ : x₁ ≠ y₁ := out_ne hha₁ hhb₁ ha₁_ne_b₁ hx₁B ha₁x₁ hb₁y₁
  have hx₁x₂ : x₁ ≠ x₂ := out_ne hha₁ hha₂ ha₂_ne_a₁.symm hx₁B ha₁x₁ ha₂x₂
  have hx₁y₂ : x₁ ≠ y₂ := out_ne hha₁ hhb₂ hb₂_ne_a₁.symm hx₁B ha₁x₁ hb₂y₂
  have hy₁x₂ : y₁ ≠ x₂ := out_ne hhb₁ hha₂ ha₂_ne_b₁.symm hy₁B hb₁y₁ ha₂x₂
  have hy₁y₂ : y₁ ≠ y₂ := out_ne hhb₁ hhb₂ hb₂_ne_b₁.symm hy₁B hb₁y₁ hb₂y₂
  have hx₂y₂ : x₂ ≠ y₂ := out_ne hha₂ hhb₂ ha₂_ne_b₂ hx₂B ha₂x₂ hb₂y₂
  -- So B₁ ∪ {x₁, y₁, x₂, y₂} has cardinality 5 + 4 = 9, hence exhausts ALL of V!
  let N2 : Finset V := {x₁, y₁, x₂, y₂}
  have hcardN2 : #N2 = 4 := by
    simp [N2, hx₁y₁, hx₁x₂, hx₁y₂, hy₁x₂, hy₁y₂, hx₂y₂]
  have hdisj12 : Disjoint B1 N2 := by
    rw [Finset.disjoint_right]
    intro z hz
    simp only [N2, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have huniv : B1 ∪ N2 = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_union_of_disjoint hdisj12, hcardB1, hcardN2, Finset.card_univ]
    omega
  -- Neither x₁ nor y₁ can be adjacent to any vertex of B₁ other than its own parent, nor to each other!
  have hno_x₁y₁ : ¬G.Adj x₁ y₁ := fun hxy =>
    no4 (hasCycleOfLength_four ha₁b₁ hb₁y₁ hxy.symm ha₁x₁.symm
      (fun h => hy₁B (h ▸ Finset.mem_insert_of_mem ha₁N))
      (fun h => hx₁B (h ▸ Finset.mem_insert_of_mem hb₁N)))
  have hnbrs_x₁ : G.neighborFinset x₁ ⊆ {a₁, x₂, y₂} := by
    intro z hz
    have hx₁z : G.Adj x₁ z := (G.mem_neighborFinset _ _).mp hz
    have hz_in : z ∈ B1 ∪ N2 := huniv.symm ▸ Finset.mem_univ z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp hz_in with hzB | hz2
    · rcases Finset.mem_insert.mp hzB with rfl | hzN
      · exact (hx₁B (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hx₁z.symm))).elim
      · have hza₁ := common_outside_nbr_eq_of_no_c4 no4 ((G.mem_neighborFinset _ _).mp hzN) hha₁
          (fun heq' => hx₁B (by rw [heq']; exact Finset.mem_insert_self _ _)) hx₁z.symm ha₁x₁
        exact Or.inl hza₁
    · simp only [N2, Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl
      · exact (hx₁z.ne rfl).elim
      · exact (hno_x₁y₁ hx₁z).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hnbrs_y₁ : G.neighborFinset y₁ ⊆ {b₁, x₂, y₂} := by
    intro z hz
    have hy₁z : G.Adj y₁ z := (G.mem_neighborFinset _ _).mp hz
    have hz_in : z ∈ B1 ∪ N2 := huniv.symm ▸ Finset.mem_univ z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp hz_in with hzB | hz2
    · rcases Finset.mem_insert.mp hzB with rfl | hzN
      · exact (hy₁B (Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hy₁z.symm))).elim
      · have hzb₁ := common_outside_nbr_eq_of_no_c4 no4 ((G.mem_neighborFinset _ _).mp hzN) hhb₁
          (fun heq' => hy₁B (by rw [heq']; exact Finset.mem_insert_self _ _)) hy₁z.symm hb₁y₁
        exact Or.inl hzb₁
    · simp only [N2, Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with rfl | rfl | rfl | rfl
      · exact (hno_x₁y₁ hy₁z.symm).elim
      · exact (hy₁z.ne rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  -- Since deg(x₁) ≥ 3 and |{a₁, x₂, y₂}| ≤ 3, G.neighborFinset x₁ = {a₁, x₂, y₂}! Same for y₁!
  have heq_x₁ : G.neighborFinset x₁ = {a₁, x₂, y₂} :=
    Finset.eq_of_subset_of_card_le hnbrs_x₁ (by
      rw [G.card_neighborFinset_eq_degree]
      have hx₁3 := hmin x₁
      have hle3 : #({a₁, x₂, y₂} : Finset V) ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
      omega)
  have heq_y₁ : G.neighborFinset y₁ = {b₁, x₂, y₂} :=
    Finset.eq_of_subset_of_card_le hnbrs_y₁ (by
      rw [G.card_neighborFinset_eq_degree]
      have hy₁3 := hmin y₁
      have hle3 : #({b₁, x₂, y₂} : Finset V) ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
      omega)
  have hx₁x₂_adj : G.Adj x₁ x₂ := (G.mem_neighborFinset _ _).mp (by rw [heq_x₁]; simp)
  have hx₁y₂_adj : G.Adj x₁ y₂ := (G.mem_neighborFinset _ _).mp (by rw [heq_x₁]; simp)
  have hy₁x₂_adj : G.Adj y₁ x₂ := (G.mem_neighborFinset _ _).mp (by rw [heq_y₁]; simp)
  have hy₁y₂_adj : G.Adj y₁ y₂ := (G.mem_neighborFinset _ _).mp (by rw [heq_y₁]; simp)
  exact no4 (hasCycleOfLength_four hx₁x₂_adj hy₁x₂_adj.symm hy₁y₂_adj hx₁y₂_adj.symm hx₁y₁ hx₂y₂)

/-- **Analytical small-order theorem (`n ≤ 9`).** Every nonempty finite simple graph of order at
most `9` and minimum degree at least three contains a `C₄`. -/
theorem hasCycleOfLength_four_of_le_9 [Nonempty V] (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hle9 : Fintype.card V ≤ 9) : HasCycleOfLength G 4 := by
  classical
  by_contra no4
  -- Step 1: Every vertex has degree exactly 3 (≤ 4 by 1+2d ≤ 9, ≠ 4 by degree_ne_four_of_le_9)
  have hcub : ∀ v : V, G.degree v = 3 := fun v => by
    have h1 := one_add_two_mul_degree_le hmin no4 v
    have h2 := degree_ne_four_of_le_9 hmin no4 hle9 v
    have h3 := hmin v
    omega
  -- Step 2: By handshaking, 3 * |V| = 2 * |E|, so |V| is even
  have heven : Even (Fintype.card V) := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hlhs : ∑ v : V, G.degree v = 3 * Fintype.card V := by
      rw [Finset.sum_congr rfl fun v _ => hcub v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_comm]
    exact ⟨#G.edgeFinset - Fintype.card V, by omega⟩
  -- Step 3: |V| ≥ 8 (from odd degree 3: 2 + 2*3 = 8 ≤ |V|)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hge8 : 8 ≤ Fintype.card V := by
    have := two_add_two_mul_degree_le_of_odd hmin no4 (v := v₀) (by rw [hcub v₀]; exact ⟨1, rfl⟩)
    rw [hcub v₀] at this; omega
  -- Step 4: Every vertex lies in a unique triangle, partitioning V into 3-cliques ⇒ 3 ∣ |V|!
  have htri : ∀ v : V, ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
    intro v
    have hm := one_add_three_mul_sub_matched_le hmin no4 v
    rw [hcub v] at hm
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #(matchedNbrs G v))
    have ha_fil := Finset.mem_filter.mp ha
    obtain ⟨b, hbN, hab⟩ := ha_fil.2
    exact ⟨a, b, hab.ne, (G.mem_neighborFinset _ _).mp ha_fil.1,
      (G.mem_neighborFinset _ _).mp hbN, hab⟩
  -- Equivalence relation: u ~ v iff u = v or u, v lie in a common triangle
  let rel : V → V → Prop := fun u v => u = v ∨ (G.Adj u v ∧ ∃ w : V, G.Adj u w ∧ G.Adj v w)
  have hrel_refl : ∀ u : V, rel u u := fun _ => Or.inl rfl
  have hrel_symm : ∀ {u v : V}, rel u v → rel v u := by
    rintro u v (rfl | ⟨huv, w, huw, hvw⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨huv.symm, w, hvw, huw⟩
  have hrel_trans : ∀ {u v w : V}, rel u v → rel v w → rel u w := by
    intro u v w h1 h2
    rcases h1 with rfl | ⟨huv, x, hux, hvx⟩
    · exact h2
    rcases h2 with rfl | ⟨hvw, y, hvy, hwy⟩
    · exact Or.inr ⟨huv, x, hux, hvx⟩
    by_cases huw : u = w
    · exact Or.inl huw
    -- At v, both {u, x} and {w, y} are adjacent pairs in N(v). Since deg(v) = 3, they must share a vertex!
    have hcard_le : #({u, x, w} : Finset V) ≤ 3 := by
      have hsub : ({u, x, w} : Finset V) ⊆ G.neighborFinset v := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr huv.symm
        · exact (G.mem_neighborFinset _ _).mpr hvx
        · exact (G.mem_neighborFinset _ _).mpr hvw
      rw [← hcub v, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    -- If w = x, then G.Adj u w and G.Adj v w with G.Adj u v ⇒ u-w is in triangle {u, v, w}!
    by_cases hwx : w = x
    · subst hwx; exact Or.inr ⟨hux, v, huv, hvw.symm⟩
    -- Otherwise u, x, w are 3 distinct vertices in N(v), so N(v) = {u, x, w}!
    have hux_ne : u ≠ x := hux.ne
    have hNv : G.neighborFinset v = {u, x, w} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr huv.symm
        · exact (G.mem_neighborFinset _ _).mpr hvx
        · exact (G.mem_neighborFinset _ _).mpr hvw
      · rw [G.card_neighborFinset_eq_degree, hcub v]
        simp [hux_ne, huw, Ne.symm hwx]
    -- Since y ∈ N(v) = {u, x, w} and G.Adj w y, y must be u or x!
    have hyN : y ∈ ({u, x, w} : Finset V) := hNv ▸ (G.mem_neighborFinset _ _).mpr hvy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
    rcases hyN with rfl | rfl | rfl
    · -- y = u: u has two neighbours x ≠ w in N(v), contradicting neighbor_adj_unique_of_no_c4!
      exact (hwx (neighbor_adj_unique_of_no_c4 no4 huv.symm hvw hvx hwy.symm hux)).elim
    · -- y = x: x has two neighbours u ≠ w in N(v), contradicting neighbor_adj_unique_of_no_c4!
      exact (huw (neighbor_adj_unique_of_no_c4 no4 hvx huv.symm hvw hux.symm hwy.symm)).elim
    · exact (hwy.ne rfl).elim
  -- Every equivalence class [v] has cardinality 3!
  let setoid : Setoid V := ⟨rel, hrel_refl, hrel_symm, hrel_trans⟩
  let : Fintype (Quotient setoid) := Fintype.ofFinite _
  let cls (q : Quotient setoid) : Finset V := Finset.univ.filter fun v => Quotient.mk setoid v = q
  have hcls3 : ∀ q : Quotient setoid, #(cls q) = 3 := by
    intro q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    obtain ⟨a, b, hab, hva, hvb, hab_adj⟩ := htri v
    have heq : cls (Quotient.mk setoid v) = {v, a, b} := by
      ext z
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Quotient.eq]
      constructor
      · intro hzv
        rcases hzv with rfl | ⟨hzv, w, hzw, hvw⟩
        · exact Or.inl rfl
        · -- z and w are adjacent in N(v); since a and b are adjacent in N(v) and deg(v) = 3, z ∈ {a, b}!
          by_cases hza : z = a
          · exact Or.inr (Or.inl hza)
          · by_cases hzb : z = b
            · exact Or.inr (Or.inr hzb)
            · exfalso
              have hNv : G.neighborFinset v = {a, b, z} := by
                symm
                refine Finset.eq_of_subset_of_card_le ?_ ?_
                · intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact (G.mem_neighborFinset _ _).mpr hva
                  · exact (G.mem_neighborFinset _ _).mpr hvb
                  · exact (G.mem_neighborFinset _ _).mpr hzv.symm
                · rw [G.card_neighborFinset_eq_degree, hcub v]
                  simp [hab, Ne.symm hza, Ne.symm hzb]
              have hw_in : w ∈ ({a, b, z} : Finset V) := hNv ▸ (G.mem_neighborFinset _ _).mpr hvw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
              rcases hw_in with rfl | rfl | rfl
              · exact hzb (neighbor_adj_unique_of_no_c4 no4 hva hzv.symm hvb hzw.symm hab_adj)
              · exact hza (neighbor_adj_unique_of_no_c4 no4 hvb hzv.symm hva hzw.symm hab_adj.symm)
              · exact hzw.ne rfl
      · rintro (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨hva.symm, b, hab_adj, hvb⟩
        · exact Or.inr ⟨hvb.symm, a, hab_adj.symm, hva⟩
    rw [heq]
    simp [hva.ne, hvb.ne, hab]
  have hcard_eq : Fintype.card V = 3 * Fintype.card (Quotient setoid) := by
    have hsum : ∑ q : Quotient setoid, #(cls q) = Fintype.card V := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp [cls]
      · intro q₁ _ q₂ _ hne
        show Disjoint (cls q₁) (cls q₂)
        rw [Finset.disjoint_left]; intro v h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [← hsum, Finset.sum_congr rfl fun q _ => hcls3 q, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  obtain ⟨m, hm⟩ := heven
  omega

/-- Every nonempty finite simple graph of order `≤ 9` with minimum degree at least three contains
a dyadic cycle (`C₄`). -/
theorem hasDyadicCycle_of_le_9 [Nonempty V] (hmin : ∀ v : V, 3 ≤ G.degree v)
    (hle9 : Fintype.card V ≤ 9) : HasDyadicCycle G :=
  (hasCycleOfLength_four_of_le_9 hmin hle9).hasDyadicCycle_of_four

/-- No minimal counterexample has order at most `9`. -/
theorem IsMinCounterexample.ten_le_card (hG : IsMinCounterexample G) : 10 ≤ Fintype.card V := by
  by_contra hlt
  have : Nonempty V := hG.nonempty
  exact hG.no_dyadic (hasDyadicCycle_of_le_9 hG.min_deg (by omega))

end NeighborhoodMatching

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
