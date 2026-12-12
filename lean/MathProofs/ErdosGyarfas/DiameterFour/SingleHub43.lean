import MathProofs.ErdosGyarfas.DiameterFour.SingleHub43.Folds
import MathProofs.ErdosGyarfas.DiameterFour.SingleHub43.Certificates

/-!
# A single hub at order 43

At a far root, `horiz₃ + b₄ = 3`. Three folds are impossible. The other case is one horizontal
edge and one fold, whose labelled charts are refuted by kernel-checked completion certificates.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub43

open SimpleGraph Finset RootedTree SingleHubFar

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The nine even degrees available to the hub at order 43. -/
theorem hub_degree_mem {h : V} (H : SingleHubFar.Hyp G h) (hn : Fintype.card V = 43) :
    G.degree h ∈ degrees := by
  have heven := H.even_hub_degree
  have hbound := H.one_add_two_mul_le
  rw [hn] at heven hbound
  obtain ⟨t, ht⟩ := heven
  have hd := H.deg
  simp only [degrees, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The eligible ordered horizontal edges, without quotienting by tree symmetries. -/
theorem mem_horizontalPairs : ∀ a b, 10 ≤ a → a < b → b < 22 →
    (anc a ≠ anc b ∨ anc a = 3) → (a, b) ∈ horizontalPairs := by
  intro a b ha hab hb he
  have ha' : a < 22 := by omega
  interval_cases a <;> interval_cases b <;> simp_all [anc, horizontalPairs]

/-- A labelled C-rim slot is one of the certified hub positions. -/
theorem mem_hubs {a b l j : ℕ} (hl : 18 ≤ l) (hl' : l < 22)
    (hj : j < slotCount a b l) : rimLabel a b l j ∈ hubs a b := by
  apply List.mem_eraseDups.mpr
  apply List.mem_flatMap.mpr
  refine ⟨l, List.mem_range'.mpr ⟨l - 18, by omega, by omega⟩, ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

/-- Refute one horizontal edge and a fold normalized to parents `18, 20`. -/
theorem false_of_horizontal {h x : V} {f : ℕ → V} (H : SingleHubFar.Hyp G h)
    (hF : FarTree G h x f) (hn : Fintype.card V = 43) (h2 : horiz G x 3 = 2)
    (b4 : surplus G x 4 = 1) {r : V} (hr : G.dist x r = 4)
    (hr18 : G.Adj r (f 18)) (hr20 : G.Adj r (f 20)) {a b : ℕ}
    (ha : 10 ≤ a) (hab : a < b) (hb : b < 22)
    (heligible : anc a ≠ anc b ∨ anc a = 3) (habadj : G.Adj (f a) (f b)) : False := by
  obtain ⟨g, hg, hErange, hE, hCl, hRim, hfar⟩ :=
    exists_labels hF H hn h2 b4 hr hr18 hr20 ha hab hb heligible habadj
  have hxh : G.dist x h = 4 := by rw [SimpleGraph.dist_comm]; exact hF.far
  obtain ⟨q, hqh, hq⟩ := exists_parent H.conn x (v := h) (by omega : 0 < G.dist x h)
  obtain ⟨l, hl, hl', rfl⟩ := hF.tree.cover₃ H.conn (by omega : G.dist x q = 3)
  have hlC : anc l = 3 := by
    by_contra hA
    exact H.not_adj_hub_far hF hl hl' hA hqh
  have hl18 : 18 ≤ l := by
    interval_cases l <;> simp_all [anc]
  obtain ⟨j, hj, hgh⟩ := hRim l hl hl' h hqh hxh
  have hp : rimLabel a b l j ∈ hubs a b := mem_hubs hl18 hl' hj
  exact H.false_of_chart_labels hn g hErange hE hCl hfar
    (rimLabel_lt ha hab hb hl hl' hj) hgh.symm
    (refuted a b (rimLabel a b l j) (G.degree h)
      (mem_horizontalPairs a b ha hab hb heligible) hp (hub_degree_mem H hn))

/-- **Single hub, order 43.** With one vertex of degree greater than three and all others cubic,
a graph of diameter at most four with no `C₄` and no `C₈` does not have order `43` when the hub
has a vertex at distance four. -/
theorem false_of_43 {h : V} (hdiam : DiamLE G 4) (hdeg : 3 < G.degree h)
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (no4 : ¬HasCycleOfLength G 4)
    (no8 : ¬HasCycleOfLength G 8) (hx : ∃ x, G.dist h x = 4)
    (hn : Fintype.card V = 43) : False := by
  obtain ⟨x, hx⟩ := hx
  let H : SingleHubFar.Hyp G h := ⟨hdiam, hdeg, hcub, no4, no8, by omega⟩
  obtain ⟨f, hF, -⟩ := H.exists_farTree hx
  obtain ⟨-, -, -, -, e⟩ := H.far_tight hx
  rw [hn] at e
  obtain ⟨t, ht⟩ := even_horiz (G := G) x 3
  have hc : (horiz G x 3 = 2 ∧ surplus G x 4 = 1) ∨
      (horiz G x 3 = 0 ∧ surplus G x 4 = 3) := by omega
  rcases hc with ⟨h2, b4⟩ | ⟨h0, b4⟩
  · obtain ⟨r, dr, nr⟩ := exists_two_le_nbrAt (G := G) (x := x) (i := 3) (j := 4) rfl (by omega)
    obtain ⟨p₁, p₂, hp, dp₁, dp₂, a₁, a₂⟩ := exists_two_nbrAt nr
    obtain ⟨i, hi, hi', rfl⟩ := hF.tree.cover₃ H.conn dp₁
    obtain ⟨j, hj, hj', rfl⟩ := hF.tree.cover₃ H.conn dp₂
    have hij : i ≠ j := fun e => hp (congrArg f e)
    have hf := H.fold_labels hF dr hi hi' hj hj' hij a₁ a₂
    obtain ⟨σ, hσ, h1, h2', hm⟩ :=
      SingleHub44.normalize_Cn i j hi' hi hj' hj hij hf.1 hf.2.1 hf.2.2
    let f' := f ∘ σ
    have hF' : FarTree G h x f' := SingleHub44.farTree_comp hF hσ h1 h2'
    have ar : G.Adj r (f' 18) ∧ G.Adj r (f' 20) := by
      rcases hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · change G.Adj r (f (σ 18)) ∧ G.Adj r (f (σ 20))
        rw [e1, e2]
        exact ⟨a₁, a₂⟩
      · change G.Adj r (f (σ 18)) ∧ G.Adj r (f (σ 20))
        rw [e1, e2]
        exact ⟨a₂, a₁⟩
    obtain ⟨u, v, du, dv, huv⟩ :=
      exists_adj_of_horiz_pos (G := G) (y := x) (i := 3) (by omega)
    obtain ⟨i, hi, hi', rfl⟩ := hF'.tree.cover₃ H.conn du
    obtain ⟨j, hj, hj', rfl⟩ := hF'.tree.cover₃ H.conn dv
    have hij : i ≠ j := fun e => huv.ne (congrArg f' e)
    have he : anc i ≠ anc j ∨ (anc i = anc j ∧ anc i = 3) := by
      by_cases ha : anc i = anc j
      · by_cases hC : anc i = 3
        · exact Or.inr ⟨ha, hC⟩
        · exact absurd huv (H.not_adj_far_branch hF' hi hi' hj hj' ha hC)
      · exact Or.inl ha
    rcases lt_or_gt_of_ne hij with hij' | hij'
    · exact false_of_horizontal H hF' hn h2 b4 dr ar.1 ar.2 hi hij' hj'
        (he.imp id And.right) huv
    · have he' : anc j ≠ anc i ∨ anc j = 3 := by
        rcases he with h | ⟨h, hC⟩
        · exact Or.inl (Ne.symm h)
        · exact Or.inr (h ▸ hC)
      exact false_of_horizontal H hF' hn h2 b4 dr ar.1 ar.2 hj hij' hi' he' huv.symm
  · exact false_of_no_horizontal H hF hn h0 b4

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub43
