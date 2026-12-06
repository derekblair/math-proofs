module

public import K4D10F.Cell51

/-!
  `K4D10W.Gen`: graph-side accounting shared by cells (7,0) and (6,·) at Δ = 10 (native, Neon review pending):
  `acct3W` (|C| ≤ inK + Σ n_x + avoid), `inK_le_inducedW`, `ext_le_degW` (copies of `K4D10F.Small`), and
  `edgesAt_le` (edges of G[U] at x ≤ deg_U x).
-/

@[expose] public section
namespace K4D10W
open SimpleGraph KGen K4D10M K4D10G.Cell43 K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `|C| ≤ |C inside U| + Σ_{x∈U} n_x + |C avoiding U|` -/
theorem acct3W (C : Finset (Sym2 V)) (U : Finset V) :
    C.card ≤ (inK C U).card + ∑ x ∈ U, (extNbrs C U x).card + (C.filter fun e => ∀ v ∈ e, v ∉ U).card := by
  have hsub : C ⊆ inK C U ∪ (U.biUnion fun x => (extNbrs C U x).image fun w => s(x, w)) ∪
      C.filter fun e => ∀ v ∈ e, v ∉ U := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, fun v hv => ?_⟩))
        rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, ?_⟩))
        exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb, he⟩, rfl⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, hb, ?_⟩))
        exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, by rw [Sym2.eq_swap]; exact he⟩,
          Sym2.eq_swap⟩
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, fun v hv => ?_⟩)
        rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)) _
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le)

theorem ext_le_degW (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) (x : V) : (extNbrs C U x).card ≤ G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw => (G.mem_neighborFinset x w).2 (hC _ (Finset.mem_filter.1 hw).2.2)

theorem inK_le_inducedW (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) : (inK C U).card ≤ (inducedEdges G U).card :=
  Finset.card_le_card fun e he => Finset.mem_filter.2
    ⟨G.mem_edgeFinset.2 (hC _ (Finset.mem_filter.1 he).1), (Finset.mem_filter.1 he).2⟩


theorem edgesAt_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) :
    ((inducedEdges G U).filter (fun e => x ∈ e)).card ≤ (U.filter (G.Adj x)).card := by
  refine (Finset.card_le_card (t := (U.filter (G.Adj x)).image fun y => s(x, y)) fun e he => ?_).trans
    Finset.card_image_le
  obtain ⟨he1, hx⟩ := Finset.mem_filter.1 he
  obtain ⟨hg, hin⟩ := Finset.mem_filter.1 he1
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.1 hg
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hin b (Sym2.mem_mk_right _ _), hab⟩, rfl⟩
    · exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨hin a (Sym2.mem_mk_left _ _), hab.symm⟩, Sym2.eq_swap⟩

end K4D10W
end
