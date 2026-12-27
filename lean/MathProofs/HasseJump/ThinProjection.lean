import MathProofs.HasseJump.ThinInput
import MathProofs.HasseJump.ThinDecision
import MathProofs.HasseJump.SixCycleOrder

/-! # Reading either reply to the coded thin-set query

Transport induced DAGs along the input numbering. No numbering of
the target's private vertices is needed to decode a solution.
-/

namespace HasseJump.Thin.Grid
open Finset SixCycle URMTreewidth

private theorem map_dag {V W : Type} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W} (e : V ≃ W)
    (arcs : ∀ u v, (e u,e v) ∈ E.arcs → (u,v) ∈ D.arcs)
    {U : Finset V} (dag : IsInducedDAG D U) :
    IsInducedDAG E (U.map e.toEmbedding) := by
  obtain ⟨f,h⟩ := isInducedDAG_iff_exists_topoOrder.mp dag
  refine isInducedDAG_iff_exists_topoOrder.mpr ⟨f ∘ e.symm,?_⟩
  intro i j step
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  rw [Function.comp_apply,Function.comp_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have mem (a : V) : e a ∈ U.map e.toEmbedding ↔ a ∈ U :=
    mem_map' (f := e.toEmbedding) (a := a)
  exact h u v ⟨(mem u).mp step.1,(mem v).mp step.2.1,arcs u v step.2.2⟩

variable (x : Grid)

private theorem back_arc (u v : Fin x.build.n)
    (h : (x.labels.symm u,x.labels.symm v) ∈ (graph x.cells).arcs) :
    (u,v) ∈ x.build.graph.arcs := by
  have a := (x.arc_iff _ _).mpr ((arc x.cells _ _).mp h)
  rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at a

theorem maximum_eq :
    maxInducedDAG x.build.graph = maxInducedDAG (graph x.cells) := by
  apply le_antisymm
  · obtain ⟨U,h,eq⟩ := exists_inducedDAG_eq_maxInducedDAG x.build.graph
    have le := card_le_maxInducedDAG (map_dag (E := graph x.cells) x.labels.symm x.back_arc h)
    rwa [card_map,eq] at le
  · obtain ⟨U,h,eq⟩ := exists_inducedDAG_eq_maxInducedDAG (graph x.cells)
    have le := card_le_maxInducedDAG (map_dag (E := x.build.graph) x.labels
      (fun a b e => (arc x.cells a b).mpr ((x.arc_iff a b).mp e)) h)
    rwa [card_map,eq] at le

private theorem cap : maxInducedDAG x.build.graph ≤ x.build.n := by
  obtain ⟨U,_,eq⟩ := exists_inducedDAG_eq_maxInducedDAG x.build.graph
  rw [← eq]
  simpa only [Fintype.card_fin] using card_le_univ U

noncomputable def answer : Bool := by
  classical
  exact decide (Hits x.cells)

theorem answer_true : x.answer = true ↔ Hits x.cells := by
  classical
  rw [answer,decide_eq_true_eq]

/-- Addition keeps the test valid even for more required witnesses than
vertices, for instance when q = 0 and m is positive. -/
def testValue (j : ℕ) :=
  decide (j + 1 + quota x.q x.m = 2*x.build.n + 2*x.build.edges.length)

theorem testValue_eq : x.testValue (jumpValue x.build.reduce) = x.answer := by
  apply Bool.eq_iff_iff.mpr
  rw [testValue,decide_eq_true_eq,answer_true,hits_iff_max,← maximum_eq,jumpValue,
    Instance.target_jump,dfvs,Fintype.card_fin]
  have pos : 0 < x.build.n := by
    change 0 < 2*x.q + 1 + 2*(x.m*x.q)
    omega
  have := x.cap
  omega

noncomputable def leftOver (d : List ℕ) : Finset (Point x.q x.m) :=
  (univ \ deletionSet x.build.n d).map x.labels.symm.toEmbedding

theorem mem_leftOver (d : List ℕ) (a : Point x.q x.m) :
    a ∈ x.leftOver d ↔ (x.labels a).val ∉ d := by
  have eq : x.labels.symm.toEmbedding (x.labels a) = a := x.labels.symm_apply_apply a
  have mem : x.labels.symm.toEmbedding (x.labels a) ∈ x.leftOver d ↔
      x.labels a ∈ univ \ deletionSet x.build.n d :=
    mem_map' (f := x.labels.symm.toEmbedding) (a := x.labels a)
  rw [eq] at mem
  simpa only [mem_sdiff,mem_univ,true_and,deletionSet,mem_filter] using mem

theorem leftOver_optimal {l : List (Fin x.build.target.N)}
    (hl : l ∈ minJumpExts (R := x.build.target.rel) univ) :
    let U := x.leftOver (deletions x.build.n (l.map Fin.val))
    IsInducedDAG (graph x.cells) U ∧ U.card = maxInducedDAG (graph x.cells) := by
  obtain ⟨dag,size⟩ := x.build.recover hl
  refine ⟨map_dag (E := graph x.cells) x.labels.symm x.back_arc dag,?_⟩
  dsimp only [leftOver]
  rw [card_map,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    ← (valid_deletions _ _).2,size,← maximum_eq,dfvs,Fintype.card_fin]
  have := x.cap
  omega

end HasseJump.Thin.Grid
