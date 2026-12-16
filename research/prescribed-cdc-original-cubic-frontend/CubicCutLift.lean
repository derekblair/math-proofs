import PhysicalCutCount

namespace MarkedTreeCut.TreeOrientation

open SimpleGraph
open scoped BigOperators
universe u v
variable {V : Type u} {G T : SimpleGraph V} [Fintype V]
variable {L : Type v}
variable [Fintype G.edgeSet] [Fintype T.edgeSet]
variable [∀ z, Fintype (T.neighborSet z)]

def HasCycleOn (G : SimpleGraph V) (side : V → Bool) (b : Bool) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ w ∈ p.support, side w=b

/-- A cut respecting the marks crosses no edge of a removed circuit. -/
theorem cut_eq_after_removing_same_mark_edges (h : T≤G) (label : V → L)
    (removed : ∀ u v, G.Adj u v → ¬T.Adj u v →
      T.degree u=1 ∧ T.degree v=1 ∧ label u=label v)
    (marks : L → Bool) (side : V → Bool)
    (hs : ∀ x, T.degree x=1 → side x=marks (label x)) :
    (∑ e ∈ T.edgeFinset, edgeCutWeight side e) =
      ∑ e ∈ G.edgeFinset, edgeCutWeight side e := by
  apply Finset.sum_subset (edgeFinset_mono h)
  refine Sym2.ind ?_
  intro u v hu hv
  have hG : G.Adj u v := mem_edgeFinset.mp hu
  have hT : ¬T.Adj u v := fun he => hv (mem_edgeFinset.mpr he)
  obtain ⟨hdu,hdv,hm⟩ := removed u v hG hT
  change mismatch (side u) (side v) = 0
  rw [hs u hdu,hs v hdv,hm]
  simp [mismatch]

/-- A cycle witness for each mark and cyclic four-edge connectivity
in G imply the precise physical cut premise for the spanning tree T. -/
theorem tree_robust_of_cyclic_four (h : T≤G) (label : V → L)
    (removed : ∀ u v, G.Adj u v → ¬T.Adj u v →
      T.degree u=1 ∧ T.degree v=1 ∧ label u=label v)
    (circuit : ∀ i : L,
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
        ∀ w ∈ p.support, T.degree w=1 ∧ label w=i)
    (cyclicFour : ∀ s : V → Bool,
      HasCycleOn G s false → HasCycleOn G s true →
      4 ≤ ∑ e ∈ G.edgeFinset, edgeCutWeight s e)
    (marks : L → Bool) (side : V → Bool)
    (sep : ∃ i j, marks i≠marks j)
    (hs : ∀ x, T.degree x=1 → side x=marks (label x)) :
    4 ≤ ∑ e ∈ T.edgeFinset, edgeCutWeight side e := by
  obtain ⟨i,j,hn⟩ := sep
  have wc (k : L) : HasCycleOn G side (marks k) := by
    obtain ⟨x,p,hp,hk⟩ := circuit k
    refine ⟨x,p,hp,fun y hy => ?_⟩
    obtain ⟨hd,hm⟩ := hk y hy
    rw [hs y hd,hm]
  rw [cut_eq_after_removing_same_mark_edges h label removed marks side hs]
  have split : (marks i=false ∧ marks j=true) ∨ (marks j=false ∧ marks i=true) := by
    cases hi : marks i <;> cases hj : marks j <;> simp_all
  rcases split with ⟨hi,hj⟩|⟨hj,hi⟩
  · exact cyclicFour side (hi ▸ wc i) (hj ▸ wc j)
  · exact cyclicFour side (hj ▸ wc j) (hi ▸ wc i)

#print axioms cut_eq_after_removing_same_mark_edges
#print axioms tree_robust_of_cyclic_four
end MarkedTreeCut.TreeOrientation
