import MathProofs.ErdosGyarfas.DiameterFour.Completion
import MathProofs.ErdosGyarfas.DiameterFour.Rooted

/-!
# The single-hub hypotheses, at any order (PR #140)

Every single-hub argument of `research/eg-diameter-four-hubs/single-hub/PROOF.md` starts from
the hypotheses of `SingleHubGap` with the negation of its conclusion: a graph of diameter at
most four, one vertex `h` of degree greater than three, all other vertices cubic, and no `C₄`
and no `C₈`. They are collected in `Core`. The facts that do not depend on the order live here:

* `Core.conn`, `Core.ne_of_far`: the graph is connected, and no vertex within distance three of
  a far vertex `x` (`G.dist h x = 4`) is the hub;
* `Core.far_identity`: the deficit count of `Deficit` at a far root `x` has no degree excess;
* `Core.sum_degree`, `Core.even_hub_degree`, `Core.one_add_two_mul_le`: the degree sum, the
  parity of the hub's degree, and `1 + 2D ≤ n`;
* `Core.false_of_chart_labels`: a labelling of the graph by a chart, with the hub at the label
  of a refuted row, is a contradiction.

`SingleHubFar.Hyp` extends `Core` by the order bound `43`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph Finset

universe u

namespace SingleHubCore

variable {V : Type u} {G : SimpleGraph V}

/-- The hypotheses of `SingleHubGap` at a far root, with the negation of its conclusion, at any
order. -/
structure Core (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (h : V) : Prop where
  diam : DiamLE G 4
  deg : 3 < G.degree h
  cubic : ∀ v, v ≠ h → G.degree v = 3
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8

variable [Fintype V] [DecidableRel G.Adj] {h : V}

namespace Core

variable (C : Core G h)
include C

theorem conn : G.Connected := C.diam.1

theorem ne_of_far {x : V} (hx : G.dist h x = 4) {v : V} (hv : G.dist x v ≤ 3) : v ≠ h := by
  rintro rfl
  rw [SimpleGraph.dist_comm] at hv
  omega

/-- The deficit count at a far root: no vertex within distance three of `x` is the hub, so the
degree excess on layer three vanishes. -/
theorem far_identity {x : V} (hx : G.dist h x = 4) :
    Fintype.card V + 7 * horiz G x 1 + 3 * horiz G x 2 + horiz G x 3 +
        10 * surplus G x 2 + 4 * surplus G x 3 + surplus G x 4 = 46 := by
  have hi := deficit_identity C.conn (C.diam.2 x)
    (fun v hv => C.cubic v (C.ne_of_far hx (by omega)))
    (fun v hv => (C.cubic v (C.ne_of_far hx (by omega))).ge)
  have h0 : ∑ u ∈ layer G x 3, (G.degree u - 3) = 0 :=
    sum_eq_zero fun u hu => by
      rw [C.cubic u (C.ne_of_far hx (by rw [mem_layer.mp hu])), Nat.sub_self]
  omega

/-- At a far root, at any order at least `41`, no edge lies inside layers one and two and
layer two has unique parents: the other deficits take at most `46 - 41 = 5` units, and an
edge inside layer two costs three, one inside layer one seven, a second parent in layer two
ten. -/
theorem far_tight₄₁ (hbig : 41 ≤ Fintype.card V) {x : V} (hx : G.dist h x = 4) :
    horiz G x 1 = 0 ∧ horiz G x 2 = 0 ∧ surplus G x 2 = 0 ∧
      Fintype.card V + horiz G x 3 + 4 * surplus G x 3 + surplus G x 4 = 46 := by
  have hid := C.far_identity hx
  have hne := horiz_ne_one (G := G) x 2
  have hne1 := horiz_ne_one (G := G) x 1
  omega

/-- The degree sum: every vertex but the hub is cubic. -/
theorem sum_degree : ∑ v, G.degree v = 3 * (Fintype.card V - 1) + G.degree h := by
  classical
  rw [← add_sum_erase _ _ (mem_univ h),
    sum_congr rfl fun v hv => C.cubic v (ne_of_mem_erase hv), sum_const,
    card_erase_of_mem (mem_univ h), card_univ, smul_eq_mul]
  omega

/-- **Parity.** `3 (n - 1) + D` is even. -/
theorem even_hub_degree : Even (3 * (Fintype.card V - 1) + G.degree h) := by
  rw [← C.sum_degree]
  exact even_sum_degree

/-- **The hub's degree is at most `(n - 1) / 2`.** Each neighbour `u` of the hub has a neighbour
outside the closed neighbourhood of the hub (two neighbours of `u` adjacent to the hub close a
`C₄`), and no two neighbours of the hub share it (another `C₄`). -/
theorem one_add_two_mul_le : 1 + 2 * G.degree h ≤ Fintype.card V := by
  classical
  have key : ∀ u ∈ G.neighborFinset h, ∃ w, G.Adj u w ∧ w ≠ h ∧ ¬G.Adj h w := by
    intro u hu
    rw [mem_neighborFinset] at hu
    obtain ⟨a, b, hab, hah, hbh, hua, hub, -⟩ := exists_other_nbrs (C.cubic u hu.ne.symm) hu.symm
    by_cases ha : G.Adj h a
    · refine ⟨b, hub, hbh, fun hb => C.no4 ?_⟩
      exact hasCycleOfLength_four ha hua.symm hub hb.symm hu.ne hab
    · exact ⟨a, hua, hah, ha⟩
  have : Nonempty V := ⟨h⟩
  choose! φ hφ using key
  have hinj : Set.InjOn φ (G.neighborFinset h) := by
    intro u hu u' hu' e
    by_contra hne
    obtain ⟨a, ne, -⟩ := hφ u hu
    obtain ⟨a', -, -⟩ := hφ u' hu'
    rw [Finset.mem_coe, mem_neighborFinset] at hu hu'
    rw [← e] at a'
    exact C.no4 (hasCycleOfLength_four hu a a'.symm hu'.symm (Ne.symm ne) hne)
  have hdisj : Disjoint (insert h (G.neighborFinset h)) ((G.neighborFinset h).image φ) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv'
    obtain ⟨-, hne, hna⟩ := hφ u hu
    rcases mem_insert.mp hv with e | e
    · exact hne e
    · exact hna ((G.mem_neighborFinset _ _).mp e)
  have c1 : #(insert h (G.neighborFinset h)) = G.degree h + 1 := by
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
  have c2 : #((G.neighborFinset h).image φ) = G.degree h := by
    rw [card_image_of_injOn hinj, card_neighborFinset_eq_degree]
  have := card_le_univ (insert h (G.neighborFinset h) ∪ (G.neighborFinset h).image φ)
  rw [card_union_of_disjoint hdisj, c1, c2] at this
  omega

/-- **Refuting a chart row.** A labelling `g` of the graph by a chart (chart edges are edges, the
neighbours of closed labels are chart neighbours, labels outside `cl` are at distance at least four
from the root) with the hub at the label `p` of a refuted row `(p, D)`, `D` the degree of the hub,
is a contradiction: by `Completion.bijective_of_labelling` the labelling is a bijection, so the
graph is a completion of the chart. -/
theorem false_of_chart_labels {n : ℕ} (hn : Fintype.card V = n) (g : ℕ → V)
    {E : List (ℕ × ℕ)} (hErange : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < n, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p : ℕ} (hp : p < n) (hgp : g p = h)
    (href : Completion.Refuted n [(p, G.degree h)] (Completion.init n E cl p p)) : False := by
  have hb := Completion.bijective_of_labelling g hErange hCl hfar (by omega) C.diam hn
  refine Completion.false_of_labelling g hErange hE hCl hfar (by omega) hn hp hp
    G.irrefl (fun i hi => ?_) C.no4 C.no8 C.diam href
  rw [Completion.degOf_one]
  split_ifs with hip
  · rw [hip, hgp]
  · exact C.cubic _ fun e =>
      hip (congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨p, hp⟩) (e.trans hgp.symm)))

/-- **Refuting a chart with hub-independent initial state `init n E cl 0 0`.** Using the loopless
pair `(0, 0)` avoids varying the initial non-edge mask with the hub label `p`, allowing one
certificate checked with `ex = []` to refute many hub placements and all degrees at once. -/
theorem false_of_chart_labels_init0 {n : ℕ} (hn : Fintype.card V = n) (g : ℕ → V)
    {E : List (ℕ × ℕ)} (hErange : ∀ e ∈ E, e.1 < n ∧ e.2 < n)
    (hE : ∀ e ∈ E, G.Adj (g e.1) (g e.2))
    (hCl : ∀ i ∈ cl, ∀ w, G.Adj (g i) w → ∃ j, ((i, j) ∈ E ∨ (j, i) ∈ E) ∧ w = g j)
    (hfar : ∀ i < n, i ∉ cl → 4 ≤ G.dist (g 0) (g i)) {p : ℕ} (hp : p < n) (hgp : g p = h)
    (href : Completion.Refuted n [(p, G.degree h)] (Completion.init n E cl 0 0)) : False := by
  have h0 : 0 < n := by omega
  have hb := Completion.bijective_of_labelling g hErange hCl hfar h0 C.diam hn
  refine Completion.false_of_labelling g hErange hE hCl hfar h0 hn h0 h0
    G.irrefl (fun i hi => ?_) C.no4 C.no8 C.diam href
  rw [Completion.degOf_one]
  split_ifs with hip
  · rw [hip, hgp]
  · exact C.cubic _ fun e =>
      hip (congrArg Fin.val (hb.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨p, hp⟩) (e.trans hgp.symm)))

end Core

end SingleHubCore
