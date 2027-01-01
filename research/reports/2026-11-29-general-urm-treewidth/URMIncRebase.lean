import URMIncSource
import URMCutGuards

namespace URMForestLift.Reduction
variable {E Y W : Type} [LinearOrder E] [LinearOrder Y] [LinearOrder W]
    {g r : Tree E Y} {b : Finset Y} {z z' : E → W} {log : List (Y × Option E)}

/-- Changes outside the current forest cannot affect the chosen incidence,
including the last comparison on occurrence names. -/
theorem strongest_congr (eq : ∀ i ∈ g.edges, z i = z' i)
    (x : Y) (h : (incident g x).Nonempty) :
    strongest g z x h = strongest g z' x h := by
  have a := strongest_spec g z x h
  have d := strongest_spec g z' x h
  have l := a.2 _ d.1
  have r := d.2 _ a.1
  rw [eq _ (Finset.mem_filter.mp d.1).1,eq _ (Finset.mem_filter.mp a.1).1] at l
  have tie := le_antisymm l.1 r.1
  exact le_antisymm (r.2 tie.symm) (l.2 tie)

theorem Trace.congr_scores (tr : Trace z b g log r) (eq : ∀ i ∈ g.edges, z i = z' i) :
    Trace z' b g log r := by
  induction tr with
  | stop no => exact .stop no
  | alone hc hx h _ ih => exact .alone hc hx h (ih eq)
  | step hc hx h pick hi ends _ ih =>
    exact .step hc hx h (pick.trans (strongest_congr eq _ h)) hi ends
      (ih (fun i he => eq i (Finset.mem_erase.mp he).2))

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.strongest_congr
#print axioms URMForestLift.Reduction.Trace.congr_scores

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Summary.Bits.Program Numbering URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {ρ σ : V → ℚ} {u v : V}
    {w : Sym2 V → ℤ} {p q : Bundle (t+1)}
variable {n m : ℕ} {x : Row (t+1) n m}

/-- One decoding for all active vertex pins and all exposed occurrences,
including segments whose ranks cannot be recovered from terminal tests. -/
structure Named (M : Finset (Sym2 V)) (ρ : V → ℚ) (td : NiceTD V)
    (f : V → Fin (t+1)) (x : Row (t+1) n m) where
  src : Source M ρ td
  names : RowMap src x f
  scale : ℚ ↪o ℚ
  weights : ∀ i, (data M ρ).weight (names.name i).val = scaled scale (segment x i)
  ranks : ∀ v ∈ boundary M td, Cut.scale scale (vertexRank x (f v)) = ρ v
  paired : ∀ a b, s(a,b) ∈ td.introEdges → s(a,b) ∈ M → ρ a = ρ b

theorem ground_score (h : td.SubtreeValid G t) (θ : ℚ ↪o ℚ)
    (eq : ∀ i ∈ ground M td, θ (ρ i) = σ i) (e) (he : e ∈ inputsAt M td) :
    Piece.move θ ((data M ρ).weight e) = (data M σ).weight e := by
  obtain ⟨a,b⟩ := inputs_inside h e he
  change toLex (θ (min (ρ (ends e).1) (ρ (ends e).2)),!flag M e) =
    toLex (min (σ (ends e).1) (σ (ends e).2),!flag M e)
  rw [θ.monotone.map_min,eq _ a,eq _ b]

/-- Keep the actual forest, contraction log, reduced endpoints and both
bijections. Only ranks on active original vertices are constrained. -/
def Named.rebase (a : Named M ρ td f x) (h : td.SubtreeValid G t) (θ : ℚ ↪o ℚ)
    (eq : ∀ i ∈ ground M td, θ (ρ i) = σ i) : Named M σ td f x := by
  have changeScore := ground_score h θ eq
  let L := a.src
  have run : On L.g.ends (data M σ).weight (inputsAt M td) (fun i => i ∈ L.g.edges) := by
    refine ⟨L.run.sub,L.run.forest,?_⟩
    intro i hi
    apply transport id _ (L.run.span i hi)
    intro j hj
    refine direct j ⟨hj.1,?_⟩
    rw [← changeScore i hi,← changeScore j (L.run.sub j hj.1)]
    exact (Piece.move_strict θ).monotone hj.2
  have tr := (L.reduced.trace.mapScores (Piece.move θ) (Piece.move_strict θ)).congr_scores
    (z' := (data M σ).weight) (fun i hi => changeScore i (L.run.sub i hi))
  let R : Source M σ td := ⟨L.g,L.vertices,L.pairs,run,
    fun i hi sel => L.safe i hi sel,
    ⟨L.reduced.log,L.reduced.tree,tr,L.reduced.bag,L.reduced.done,L.reduced.bounds⟩⟩
  let D : RowMap R x f := ⟨a.names.priv,a.names.name,a.names.incidence⟩
  refine ⟨R,D,a.scale.trans θ,?_,?_,?_⟩
  · intro i
    have hit := L.reduced.trace.names_inside L.run (a.names.name i).property
    exact (changeScore _ hit).symm.trans (congrArg (Piece.move θ) (a.weights i))
  · intro i hi
    exact (congrArg θ (a.ranks i hi)).trans (eq i (mem_inter.mpr
      ⟨NiceTD.bag_subset_allVerts td (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩))
  · intro i j he hm
    obtain ⟨l,r⟩ := NiceTD.endpoints_mem_allVerts h he
    rw [← eq i (mem_inter.mpr ⟨l,mem_satVerts.mpr ⟨_,hm,by simp⟩⟩),
      ← eq j (mem_inter.mpr ⟨r,mem_satVerts.mpr ⟨_,hm,by simp⟩⟩),a.paired i j he hm]

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.ground_score
#print axioms URMForestLift.Reduction.Graph.Named.rebase
