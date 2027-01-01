import URMCutSound

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t n m : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x : Row (t+1) n m} {ρ : V → ℚ} {φ : ℚ ↪o ℚ}

theorem Rep.visible (a : Ready M td f x) (rep : Rep M td f x ρ φ) :
    (Graph.boundary M td).image ρ ⊆ readRanks x φ ∧
      readRanks x φ ⊆ (Graph.ground M td).image ρ := by
  refine ⟨?_,rep.origin⟩
  rw [readRanks_eq]
  intro z hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨.inl ⟨f u,a.hit ⟨u,hu⟩⟩,mem_univ _,rep.ranks u hu⟩

/-- All pins have a labelled preimage, and their entire weak order
is inherited from the original ranks. The lift need not be injective. -/
theorem Rep.pin_lift (rep : Rep M td f x ρ φ) :
    ∃ v : Pins x.1 (Fin m) → ↥(Graph.ground M td),
      (∀ i, scale φ (x.2.2.2.2 (token x.1 i)).val = ρ (v i).val) ∧
      ∀ i j, (Summary.Bits.decode x).le (token x.1 i) (token x.1 j) = true ↔
        ρ (v i).val ≤ ρ (v j).val := by
  have lift (i : Pins x.1 (Fin m)) : ∃ u : ↥(Graph.ground M td),
      scale φ (x.2.2.2.2 (token x.1 i)).val = ρ u.val := by
    have hit : scale φ (x.2.2.2.2 (token x.1 i)).val ∈ readRanks x φ := by
      rw [readRanks_eq]
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨u,hu,eq⟩ := mem_image.mp (rep.origin hit)
    exact ⟨⟨u,hu⟩,eq.symm⟩
  choose v hv using lift
  refine ⟨v,hv,?_⟩
  intro i j
  rw [pin_le,← hv i,← hv j]
  simp only [scale,φ.le_iff_le,Nat.cast_le,Fin.le_def]

variable [LinearOrder (Sym2 V)]

/-- Independent original compressions give the same terminal tests
as the actual numbered output, regardless of the surviving names. -/
theorem Rep.source_cuts (rep : Rep M td f x ρ φ) (src : Graph.Source M ρ td) :
    cuts (rowNet x φ) (side (slots M td f) n) =
      cuts (treeNet src.reduced.tree (Graph.data M ρ).weight)
        (fun v : ↥(Graph.boundary M td) => v.val) := by
  let p := fun v : ↥(Graph.boundary M td) => v.val
  have eq := (run_cuts (g := src.g) src.run p).trans
    (trace_cuts src.reduced.trace p (fun v => v.property))
  rw [src.pairs] at eq
  exact rep.view.trans eq

/-- Given an arbitrary greedy tie choice on the original piece,
construct its reduced source and compare it with this very row. -/
theorem Rep.recompress (rep : Rep M td f x ρ φ) (h : td.SubtreeValid G t)
    {s : Sym2 V → Prop}
    (run : On Graph.ends (Graph.data M ρ).weight (Graph.inputsAt M td) s) :
    ∃ src : Graph.Source M ρ td, (∀ e, e ∈ src.g.edges ↔ s e) ∧
      cuts (rowNet x φ) (side (slots M td f) n) =
        cuts (treeNet src.reduced.tree (Graph.data M ρ).weight)
          (fun v : ↥(Graph.boundary M td) => v.val) := by
  obtain ⟨src,mem⟩ := Graph.source_of_run h run ((original_safe M ρ td run).mp rep.safe)
  exact ⟨src,mem,rep.source_cuts src⟩

theorem guided_recompression (hm : IsMatching G M) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (outside : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    (fit : InjectiveOnBag td.bag f) {w : Sym2 V → ℤ} {p : Bundle (t+1)}
    (hp : p ∈ guided M w td f) :
    let y := p.state.2.2
    ∃ ρ φ, Rep M td f y ρ φ ∧
      (Graph.boundary M td).image ρ ⊆ readRanks y φ ∧
      readRanks y φ ⊆ (Graph.ground M td).image ρ ∧
      ∃ src : Graph.Source M ρ td,
        cuts (rowNet y φ) (side (slots M td f) p.state.1) =
          cuts (treeNet src.reduced.tree (Graph.data M ρ).weight)
            (fun v : ↥(Graph.boundary M td) => v.val) := by
  obtain ⟨a,σ,ψ,rep⟩ := guided_realized hm h ctx outside fit hp
  obtain ⟨s,run⟩ := finite_run Graph.ends (Graph.data M σ).weight (Graph.inputsAt M td)
  obtain ⟨src,_,eq⟩ := rep.recompress h run
  obtain ⟨lo,hi⟩ := rep.visible a
  exact ⟨σ,ψ,rep,lo,hi,src,eq⟩

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.Rep.visible
#print axioms URMForestLift.Reduction.Cut.Rep.pin_lift
#print axioms URMForestLift.Reduction.Cut.Rep.source_cuts
#print axioms URMForestLift.Reduction.Cut.Rep.recompress
#print axioms URMForestLift.Reduction.Cut.guided_recompression
