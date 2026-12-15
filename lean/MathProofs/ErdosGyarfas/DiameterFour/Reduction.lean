import MathProofs.ErdosGyarfas.DiameterFour.Statements
import MathProofs.ErdosGyarfas.DiameterFour.Layers
import MathProofs.ErdosGyarfas.DiameterFour.RadiusThree

/-!
# Reduction of the PR #140 headlines to Theorem 5.1 and the finite gap cases

The three headline theorems of `Statements` follow from Ducoffe–Dumitru Theorem 5.1 (parts (1)
and (3)) together with the gap propositions. Theorem 5.1 enters only through its restrictions to
the three profiles (`singleHubSmall_of`, `twoDegreeFourSmall_of`, `twoDegreeFourAdjacent_of`,
`mixedHubSmall_of`), and each headline theorem is proved from those (`singleHubTheorem_of_small`
and the others):

* `singleHubTheorem_of`: a hub of eccentricity at most three is the radius-three theorem
  (`radius_three`, any order); a hub of eccentricity four forces order at most `46`
  (`card_le_46_of_far`); orders at most `40` are Theorem 5.1(1) and orders `41`–`46` are
  `SingleHubGap`.
* `twoDegreeFourTheorem_of`: the order is at most `48` and even (`card_le_48_of_two_degree_four`,
  `card_even_of_two_degree_four`). Adjacent hubs: deleting their edge leaves a cubic graph
  (`degree_deleteEdges_eq_three`), so Theorem 5.1(3) applies. Nonadjacent hubs: Theorem 5.1(1)
  up to order `40`, and `TwoDegreeFourGap` at orders `42, 44, 46, 48`.
* `mixedHubTheorem_of`: the order is at most `49` and odd; Theorem 5.1(1) up to order `40` and
  `MixedHubGap` at orders `41, 43, 45, 47, 49`.

The order bounds root a breadth-first count at a vertex at distance at least three from every
hub (`card_le_moore`), which exists because the radius-two balls around the hubs are small
(`card_ball_two_add_le`, `exists_far`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

section Bounds

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With a single hub `h`, a vertex at distance four from `h` forces order at most `46`. -/
theorem card_le_46_of_far (hdiam : DiamLE G 4) {h x : V} (hx : G.dist h x = 4)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) : Fintype.card V ≤ 46 := by
  have hne : ∀ v, G.dist x v ≤ 3 → v ≠ h := by
    rintro v hv rfl
    rw [SimpleGraph.dist_comm] at hv
    omega
  have hm := card_le_moore hdiam.1 (x := x) (hdiam.2 x)
    (fun v hv => hcub v (hne v (by omega))) (fun v hv => (hcub v (hne v (by omega))).ge)
  have h0 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 0 :=
    sum_eq_zero fun u hu => by simp [hcub u (hne u (by rw [mem_layer.mp hu]))]
  omega

/-- Two hubs: either the order is at most the sizes of the two radius-two balls, or some vertex
is at distance at least three from both hubs and the order is at most `46` plus the total degree
excess. -/
theorem card_le_of_two_hubs (hdiam : DiamLE G 4) (hmin : ∀ v, 3 ≤ G.degree v) {h k : V}
    (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) :
    Fintype.card V ≤ #(ball G h 2) + #(ball G k 2) ∨
      Fintype.card V ≤ 46 + ∑ v, (G.degree v - 3) := by
  by_cases hlt : #(ball G h 2) + #(ball G k 2) < Fintype.card V
  · right
    obtain ⟨x, hxh, hxk⟩ := exists_far h k hlt
    have hne : ∀ v, G.dist x v ≤ 2 → v ≠ h ∧ v ≠ k := by
      intro v hv
      refine ⟨?_, ?_⟩ <;> rintro rfl <;> rw [SimpleGraph.dist_comm] at hv <;> omega
    have hm := card_le_moore hdiam.1 (x := x) (hdiam.2 x)
      (fun v hv => hcub v (hne v hv).1 (hne v hv).2) (fun v _ => hmin v)
    exact hm.trans (Nat.add_le_add_left (sum_excess_le _) _)
  · left
    omega

/-- The order of a graph with two hubs of total excess `e` has the parity of `e`. -/
theorem card_parity_of_two_hubs {h k : V} (hk : h ≠ k) (dh : 3 ≤ G.degree h)
    (dk : 3 ≤ G.degree k) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) :
    (Fintype.card V + (G.degree h - 3) + (G.degree k - 3)) % 2 = 0 := by
  have he := Nat.even_iff.mp (even_sum_degree (G := G))
  have hs := sum_degree_eq (min_degree_of_two_hubs dh dk hcub)
  have hx := sum_excess_two hk hcub
  omega

/-- **Two degree-four hubs: order at most `48`.** -/
theorem card_le_48_of_two_degree_four (hdiam : DiamLE G 4) {h k : V} (hk : h ≠ k)
    (dh : G.degree h = 4) (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) :
    Fintype.card V ≤ 48 := by
  have hmin := min_degree_of_two_hubs (by omega) (by omega) hcub
  have hx := sum_excess_two hk hcub
  have bh := card_ball_two_add_le hdiam.1 hmin h
  have bk := card_ball_two_add_le hdiam.1 hmin k
  rcases card_le_of_two_hubs hdiam hmin hcub with hn | hn <;> omega

/-- **Two degree-four hubs: even order** (the degree sum is `3n + 2`). -/
theorem card_even_of_two_degree_four {h k : V} (hk : h ≠ k) (dh : G.degree h = 4)
    (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) :
    Fintype.card V % 2 = 0 := by
  have := card_parity_of_two_hubs hk (by omega) (by omega) hcub
  omega

/-- **Mixed hubs: order at most `49`.** -/
theorem card_le_49_of_mixed (hdiam : DiamLE G 4) {h k : V} (dh : G.degree h = 4)
    (dk : G.degree k = 5) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) :
    Fintype.card V ≤ 49 := by
  have hk : h ≠ k := by rintro rfl; omega
  have hmin := min_degree_of_two_hubs (by omega) (by omega) hcub
  have hx := sum_excess_two hk hcub
  have bh := card_ball_two_add_le hdiam.1 hmin h
  have bk := card_ball_two_add_le hdiam.1 hmin k
  rcases card_le_of_two_hubs hdiam hmin hcub with hn | hn <;> omega

/-- **Mixed hubs: odd order** (the degree sum is `3n + 3`). -/
theorem card_odd_of_mixed {h k : V} (dh : G.degree h = 4) (dk : G.degree k = 5)
    (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3) : Fintype.card V % 2 = 1 := by
  have hk : h ≠ k := by rintro rfl; omega
  have := card_parity_of_two_hubs hk (by omega) (by omega) hcub
  omega

/-- **Adjacent degree-four hubs.** Deleting the edge `hk` leaves a cubic graph. -/
theorem degree_deleteEdges_eq_three {h k : V} (hadj : G.Adj h k) (dh : G.degree h = 4)
    (dk : G.degree k = 4) (hcub : ∀ v, v ≠ h → v ≠ k → G.degree v = 3)
    [DecidableRel (G.deleteEdges {s(h, k)}).Adj] (v : V) :
    (G.deleteEdges {s(h, k)}).degree v = 3 := by
  classical
  have hne := hadj.ne
  rw [← card_neighborFinset_eq_degree]
  by_cases hvh : v = h
  · subst hvh
    have he : (G.deleteEdges {s(v, k)}).neighborFinset v = (G.neighborFinset v).erase k := by
      ext w
      simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        mem_erase, true_and, hne, false_and, or_false]
      tauto
    rw [he, card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hadj),
      card_neighborFinset_eq_degree, dh]
  by_cases hvk : v = k
  · subst hvk
    have he : (G.deleteEdges {s(h, v)}).neighborFinset v = (G.neighborFinset v).erase h := by
      ext w
      simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff,
        mem_erase, Ne.symm hne, false_and, true_and, false_or]
      tauto
    rw [he, card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hadj.symm),
      card_neighborFinset_eq_degree, dk]
  have he : (G.deleteEdges {s(h, k)}).neighborFinset v = G.neighborFinset v := by
    ext w
    simp [mem_neighborFinset, deleteEdges_adj, hvh, hvk]
  rw [he, card_neighborFinset_eq_degree, hcub v hvh hvk]

end Bounds

/-! ### Theorem 5.1 on the three profiles -/

/-- Theorem 5.1(1) implies its restriction to single-hub graphs. -/
theorem singleHubSmall_of (dd : DucoffeDumitruOrder40.{u}) : SingleHubSmall.{u} := by
  intro V _ G _ h _ hdeg hcub _ hn
  have : Nonempty V := ⟨h⟩
  refine dd V G (fun v => ?_) hn
  by_cases hv : v = h
  · rw [hv]; omega
  · rw [hcub v hv]

/-- Theorem 5.1(1) implies its restriction to graphs with two nonadjacent degree-four hubs. -/
theorem twoDegreeFourSmall_of (dd : DucoffeDumitruOrder40.{u}) : TwoDegreeFourSmall.{u} := by
  intro V _ G _ h k _ _ dh dk hcub _ hn
  have : Nonempty V := ⟨h⟩
  exact dd V G (min_degree_of_two_hubs (by omega) (by omega) hcub) hn

/-- **Adjacent degree-four hubs.** Theorem 5.1(3) applies after deleting the hub edge
(`degree_deleteEdges_eq_three`), as the order is at most `48`. -/
theorem twoDegreeFourAdjacent_of (dd48 : DucoffeDumitruCubic48.{u}) :
    TwoDegreeFourAdjacent.{u} := by
  intro V _ G _ h k hdiam hk dh dk hcub hadj
  classical
  have : Nonempty V := ⟨h⟩
  exact (dd48 V (G.deleteEdges {s(h, k)}) (degree_deleteEdges_eq_three hadj dh dk hcub)
    (card_le_48_of_two_degree_four hdiam hk dh dk hcub)).mono (deleteEdges_le _)

/-- Theorem 5.1(1) implies its restriction to mixed-hub graphs. -/
theorem mixedHubSmall_of (dd : DucoffeDumitruOrder40.{u}) : MixedHubSmall.{u} := by
  intro V _ G _ h k _ dh dk hcub hn
  have : Nonempty V := ⟨h⟩
  exact dd V G (min_degree_of_two_hubs (by omega) (by omega) hcub) hn

/-! ### The headline theorems from Theorem 5.1 and the gap cases -/

/-- **Single hub.** `SingleHubSmall` and `SingleHubGap` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of_small (small : SingleHubSmall.{u}) (gap : SingleHubGap.{u}) :
    SingleHubTheorem.{u} := by
  intro V _ G _ h hdiam hdeg hcub
  by_cases hecc : ∀ v, G.dist h v ≤ 3
  · have hc := radius_three G h hdiam.1 hcub (by omega) hecc
    exact ⟨hasDyadicCycle_of_four_or_eight hc, fun _ => hc⟩
  · obtain ⟨x, hx⟩ := not_forall.mp hecc
    have hx4 : G.dist h x = 4 := by have := hdiam.2 h x; omega
    have hn := card_le_46_of_far hdiam hx4 hcub
    by_cases hsmall : Fintype.card V ≤ 40
    · exact ⟨small V G h hdiam hdeg hcub ⟨x, hx4⟩ hsmall, fun h40 => absurd hsmall (by omega)⟩
    · have hc := gap V G h hdiam hdeg hcub ⟨x, hx4⟩ (by omega) hn
      exact ⟨hasDyadicCycle_of_four_or_eight hc, fun _ => hc⟩

/-- **Single hub.** Theorem 5.1(1) and `SingleHubGap` imply `SingleHubTheorem`. -/
theorem singleHubTheorem_of (dd : DucoffeDumitruOrder40.{u}) (gap : SingleHubGap.{u}) :
    SingleHubTheorem.{u} :=
  singleHubTheorem_of_small (singleHubSmall_of dd) gap

/-- **Two degree-four hubs.** `TwoDegreeFourSmall`, `TwoDegreeFourAdjacent` and
`TwoDegreeFourGap` imply `TwoDegreeFourTheorem`. -/
theorem twoDegreeFourTheorem_of_small (small : TwoDegreeFourSmall.{u})
    (adj : TwoDegreeFourAdjacent.{u}) (gap : TwoDegreeFourGap.{u}) :
    TwoDegreeFourTheorem.{u} := by
  intro V _ G _ h k hdiam hk dh dk hcub
  by_cases hadj : G.Adj h k
  · exact adj V G h k hdiam hk dh dk hcub hadj
  · have hn := card_le_48_of_two_degree_four hdiam hk dh dk hcub
    have hpar := card_even_of_two_degree_four hk dh dk hcub
    by_cases hsmall : Fintype.card V ≤ 40
    · exact small V G h k hdiam hk dh dk hcub hadj hsmall
    · exact gap V G h k hdiam hk dh dk hcub hadj (by omega)

/-- **Two degree-four hubs.** Theorem 5.1(1), Theorem 5.1(3) and `TwoDegreeFourGap` imply
`TwoDegreeFourTheorem`. -/
theorem twoDegreeFourTheorem_of (dd40 : DucoffeDumitruOrder40.{u})
    (dd48 : DucoffeDumitruCubic48.{u}) (gap : TwoDegreeFourGap.{u}) :
    TwoDegreeFourTheorem.{u} :=
  twoDegreeFourTheorem_of_small (twoDegreeFourSmall_of dd40) (twoDegreeFourAdjacent_of dd48) gap

/-- **Mixed hubs.** `MixedHubSmall` and `MixedHubGap` imply `MixedHubTheorem`. -/
theorem mixedHubTheorem_of_small (small : MixedHubSmall.{u}) (gap : MixedHubGap.{u}) :
    MixedHubTheorem.{u} := by
  intro V _ G _ h k hdiam dh dk hcub
  have hn := card_le_49_of_mixed hdiam dh dk hcub
  have hpar := card_odd_of_mixed dh dk hcub
  by_cases hsmall : Fintype.card V ≤ 40
  · exact ⟨small V G h k hdiam dh dk hcub hsmall, fun h40 => absurd hsmall (by omega)⟩
  · have hc := gap V G h k hdiam dh dk hcub (by omega)
    exact ⟨hasDyadicCycle_of_four_or_eight hc, fun _ => hc⟩

/-- **Mixed hubs.** Theorem 5.1(1) and `MixedHubGap` imply `MixedHubTheorem`. -/
theorem mixedHubTheorem_of (dd : DucoffeDumitruOrder40.{u}) (gap : MixedHubGap.{u}) :
    MixedHubTheorem.{u} :=
  mixedHubTheorem_of_small (mixedHubSmall_of dd) gap

end MathProofs.ErdosGyarfas.DiameterFour
