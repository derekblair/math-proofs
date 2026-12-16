import MathProofs.PrescribedCDC.UnindexedCubicCover

/-!
# Recovering the leaf labels from the prescribed circuits

All edge identities below are identities in the original simple graph.
Contraction identifies vertices, while keeping each tree edge separately.
-/

namespace PrescribedCoverAlgebra
open SimpleGraph MarkedTreeCut MarkedTreeCut.TreeOrientation

universe u
variable {V : Type u} {G T Q : SimpleGraph V}

/-- Exactly five vertex-disjoint circuits, given as closed walks. -/
structure Circuits (G Q : SimpleGraph V) where
  root : Fin 5 → V
  walk : ∀ i, G.Walk (root i) (root i)
  simple : ∀ i, (walk i).IsCycle
  separate : ∀ i j v, v ∈ (walk i).support → v ∈ (walk j).support → i = j
  edges : ∀ v w, Q.Adj v w ↔ ∃ i, s(v,w) ∈ (walk i).edges

namespace Circuits

variable (c : Circuits G Q)

theorem same_circuit {v w : V} (h : Q.Adj v w) :
    ∃ i, v ∈ (c.walk i).support ∧ w ∈ (c.walk i).support := by
  obtain ⟨i,e⟩ := (c.edges _ _).mp h
  obtain ⟨j,hj⟩ := (cycleVertex_edges (c.simple i) _).mp e
  refine ⟨i,(cycleVertex_range (c.simple i) v).mp ?_,(cycleVertex_range (c.simple i) w).mp ?_⟩
  all_goals
    rcases Sym2.eq_iff.mp hj with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    all_goals first | exact ⟨_,h₁.symm⟩ | exact ⟨_,h₂.symm⟩

variable [∀ v, Fintype (Q.neighborSet v)]

theorem degree_on {i : Fin 5} {v : V} (hv : v ∈ (c.walk i).support) : Q.degree v = 2 := by
  classical
  obtain ⟨j,rfl⟩ := (cycleVertex_range (c.simple i) v).mpr hv
  let f := cycleVertex (c.walk i)
  have long := (c.simple i).three_le_length
  have pos : 0 < (c.walk i).length := by omega
  have inj : Function.Injective f := cycleVertex_inj (c.simple i)
  have hn : f (successor pos j) ≠ f (predecessor pos j) := by
    intro eq
    have e := congrArg (successor pos) (inj eq)
    rw [succ_pred] at e
    exact succ_twice_not_self pos long j e
  have ns : Q.neighborFinset (f j) = {f (successor pos j), f (predecessor pos j)} := by
    ext w
    rw [Q.mem_neighborFinset, c.edges, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨l,hl⟩ := (cycleVertex_edges (c.simple k) _).mp hk
      have eq : i = k := by
        apply c.separate i k (f j) hv
        apply (cycleVertex_range (c.simple k) _).mp
        rcases Sym2.eq_iff.mp hl with ⟨h₁,_⟩ | ⟨h₁,_⟩
        all_goals exact ⟨_,h₁.symm⟩
      subst k
      rcases Sym2.eq_iff.mp hl with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · have e : j = l := inj h₁
        subst l
        exact .inl h₂
      · have e : j = successor pos l := inj h₁
        rw [e,pred_succ]
        exact .inr h₂
    · rintro (rfl|rfl)
      · exact ⟨i,(cycleVertex_edges (c.simple i) _).mpr ⟨j,rfl⟩⟩
      · refine ⟨i,(cycleVertex_edges (c.simple i) _).mpr ⟨predecessor pos j,?_⟩⟩
        rw [succ_pred]
        exact Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)
  change Q.degree (f j) = 2
  rw [← Q.card_neighborFinset_eq_degree,ns,Finset.card_pair hn]

include c in
theorem degree_zero_or_two (v : V) : Q.degree v = 0 ∨ Q.degree v = 2 := by
  by_cases h : Q.degree v = 0
  · exact .inl h
  obtain ⟨w,hw⟩ := (Q.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero h)
  obtain ⟨i,hi,_⟩ := c.same_circuit hw
  exact .inr (c.degree_on hi)

variable [∀ v, Fintype (T.neighborSet v)] [∀ v, Fintype (G.neighborSet v)]

theorem labels (cubic : ∀ v, G.degree v = 3)
    (cover : ∀ a b, G.Adj a b ↔ T.Adj a b ∨ Q.Adj a b)
    (disjoint : ∀ a b, T.Adj a b → ¬Q.Adj a b) :
    ∃ m : V → Fin 5, ∀ i v, v ∈ (c.walk i).support ↔ T.degree v = 1 ∧ m v = i := by
  classical
  have leaf : ∀ v, T.degree v = 1 ↔ ∃ i, v ∈ (c.walk i).support := by
    intro v
    have d := degree_add_of_partition cover disjoint v
    rw [cubic v] at d
    constructor
    · intro hv
      obtain ⟨w,hw⟩ := (Q.degree_pos_iff_exists_adj v).mp (by omega)
      obtain ⟨i,hi,_⟩ := c.same_circuit hw
      exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩
      have := c.degree_on hi
      omega
  let m := fun v => if h : T.degree v = 1 then ((leaf v).mp h).choose else 0
  have hm (v : V) (h : T.degree v = 1) : v ∈ (c.walk (m v)).support := by
    unfold m
    rw [dite_eq_left h]
    exact ((leaf v).mp h).choose_spec
  refine ⟨m,fun i v => ?_⟩
  constructor
  · intro hv
    have d := (leaf v).mpr ⟨i,hv⟩
    exact ⟨d,c.separate _ _ _ (hm v d) hv⟩
  · rintro ⟨d,rfl⟩
    exact hm v d

end Circuits

variable [Fintype V] [DecidableEq V] [Fintype G.edgeSet] [Fintype T.edgeSet]
variable [∀ v, Fintype (T.neighborSet v)] [∀ v, Fintype (G.neighborSet v)]
variable [∀ v, Fintype (Q.neighborSet v)]

/-- Nonzero Klein-four values on all surviving edges. Every prescribed
circuit contributes a single conservation equation, even when contraction
produces parallel edges or loops. -/
def ContractedFlow (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]
    (c : Circuits G Q) : Prop :=
  ∃ f : V → V → Bit × Bit,
    (∀ u v, T.Adj u v → f u v = f v u ∧ f u v ≠ 0) ∧
    (∀ v, (∀ i, v ∉ (c.walk i).support) → ∑ w ∈ T.neighborFinset v, f v w = 0) ∧
    (∀ i, ∑ v ∈ Finset.univ.filter (fun v => v ∈ (c.walk i).support),
      ∑ w ∈ T.neighborFinset v, f v w = 0)

theorem solve_circuits (c : Circuits G Q) (ht : T.IsTree) (cubic : ∀ v, G.degree v = 3)
    (cover : ∀ a b, G.Adj a b ↔ T.Adj a b ∨ Q.Adj a b)
    (disjoint : ∀ a b, T.Adj a b → ¬Q.Adj a b)
    (cyclicFour : ∀ s : V → Bool, HasCycleOn G s false → HasCycleOn G s true →
      4 ≤ ∑ e ∈ G.edgeFinset, edgeCutWeight s e)
    (solve : ∀ x y : Branch (Fin 5), Robust x y → ZeroJoin x y (Bit × Bit)) :
    ContractedFlow T c ∧
      ∃ a b d e : Edge G → Bit, FiveCover (incidentEdges G) a b d e (cycleBit Q) := by
  classical
  obtain ⟨m,hm⟩ := c.labels cubic cover disjoint
  refine ⟨?_,unindexed_cubic_to_prescribed_five ht cubic c.degree_zero_or_two cover disjoint
    m 0 c.root c.walk c.simple hm c.edges cyclicFour solve⟩
  have same : ∀ v w, Q.Adj v w → m v = m w := by
    intro v w h
    obtain ⟨i,hv,hw⟩ := c.same_circuit h
    exact ((hm i v).mp hv).2.trans ((hm i w).mp hw).2.symm
  have cycles : ∀ i : Fin 5, ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
      ∀ z ∈ p.support, Q.degree z = 2 ∧ m z = i :=
    fun i => ⟨_,c.walk i,c.simple i,fun z hz => ⟨c.degree_on hz,((hm i z).mp hz).2⟩⟩
  obtain ⟨r,x,t,k,hr,_,_,edges,interior,mark⟩ :=
    cubic_inputs_lift_abstract_solver ht cubic c.degree_zero_or_two cover disjoint m 0 same
      cycles cyclicFour (by decide : ∀ a : Bit × Bit, a+a=0) solve
  refine ⟨edgeColor ht r k,edges,?_,?_⟩
  · intro v hv
    have hn : T.degree v ≠ 1 := fun e => hv (m v) ((hm _ _).mpr ⟨e,rfl⟩)
    have h := degree_add_of_partition cover disjoint v
    rw [cubic] at h
    have := c.degree_zero_or_two v
    exact interior v (by rintro rfl; contradiction) (by omega)
  · intro i
    have he := congrFun mark i
    simp only [Finset.sum_apply, pointFlux, Pi.zero_apply, ← Finset.sum_filter] at he
    rw [Finset.filter_filter] at he
    have sets : Finset.univ.filter (fun v => T.degree v = 1 ∧ i = m v) =
        Finset.univ.filter (fun v => v ∈ (c.walk i).support) := by
      ext v
      simp only [Finset.mem_filter,hm i v,eq_comm (a := i)]
    rw [← sets]
    exact he

end PrescribedCoverAlgebra
