import CircuitRoutingChart
import GraphCoverLift

namespace PrescribedCoverAlgebra

open SimpleGraph
open scoped BigOperators
universe u w
variable {V : Type u} {G T Q : SimpleGraph V} [DecidableEq V]
variable [Fintype G.edgeSet]
variable {A : Type w} [AddCommGroup A]

noncomputable def symmetrizeTree
    (T : SimpleGraph V) (f : V→V→A)
    (symm : ∀ a b, T.Adj a b → f a b=f b a) : Sym2 V → A := by
  classical
  refine Sym2.lift ⟨fun a b => if T.Adj a b then f a b else 0,?_⟩
  intro a b
  by_cases h : T.Adj a b
  · simp [h,h.symm,symm a b h]
  · have h' : ¬T.Adj b a := fun v => h v.symm
    simp [h,h']

theorem symmetrize_adj (f : V→V→A)
    (symm : ∀ a b, T.Adj a b → f a b=f b a)
    {a b : V} (h : T.Adj a b) :
    symmetrizeTree T f symm (Sym2.mk (a,b))=f a b := by
  classical
  simp [symmetrizeTree,h]

variable [∀ v, Fintype (T.neighborSet v)]

/-- Counting through the original edge subtype or through neighbors
of a spanning subgraph gives the same physical incident load. -/
theorem incident_tree_load (sub : T≤G) (f : V→V→A)
    (symm : ∀ a b, T.Adj a b → f a b=f b a) (v : V) :
    (∑ x ∈ part (fun e : Edge G => e.val ∈ T.edgeSet) (incidentEdges G v),
       symmetrizeTree T f symm x.val) =
        ∑ w ∈ T.neighborFinset v, f v w := by
  classical
  apply Eq.symm
  refine Finset.sum_bij (fun a ha => (⟨Sym2.mk (v,a),sub ((T.mem_neighborFinset v a).mp ha)⟩ : Edge G)) ?_ ?_ ?_ ?_
  · intro a ha
    exact (mem_part _ _ _).mpr ⟨mem_incidentEdges.mpr (by simp),
      (T.mem_neighborFinset v a).mp ha⟩
  · intro a ha b hb eq
    exact Sym2.congr_right.mp (congrArg Subtype.val eq)
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h a b =>
      intro hm
      have hs := (mem_part _ _ _).mp hm
      have hT : T.Adj a b := hs.2
      have hmem := mem_incidentEdges.mp hs.1
      rcases Sym2.mem_iff.mp hmem with hh|hh
      · subst v
        exact ⟨b,(T.mem_neighborFinset a b).mpr hT,Subtype.ext rfl⟩
      · subst v
        exact ⟨a,(T.mem_neighborFinset b a).mpr hT.symm,Subtype.ext Sym2.eq_swap⟩
  · intro a ha
    exact (symmetrize_adj f symm ((T.mem_neighborFinset v a).mp ha)).symm

theorem incident_complement_load (sub : T≤G)
    (cover : ∀ a b, G.Adj a b ↔ T.Adj a b ∨ Q.Adj a b)
    (disj : ∀ a b, T.Adj a b → ¬Q.Adj a b) (f : V→V→A)
    (symm : ∀ a b, T.Adj a b → f a b=f b a) (v : V) :
    (∑ x ∈ part (fun e : Edge G => ¬ e.val ∈ Q.edgeSet) (incidentEdges G v),
       symmetrizeTree T f symm x.val) =
        ∑ w ∈ T.neighborFinset v, f v w := by
  have eq : part (fun e : Edge G => ¬ e.val ∈ Q.edgeSet) (incidentEdges G v) =
       part (fun e : Edge G => e.val ∈ T.edgeSet) (incidentEdges G v) := by
    ext e
    simp only [mem_part]
    apply and_congr_right
    intro _
    obtain ⟨e,he⟩ := e
    induction e using Sym2.ind with
    | h a b =>
      change ¬Q.Adj a b ↔ T.Adj a b
      exact ⟨fun hn => ((cover a b).mp he).resolve_right hn,disj a b⟩
  rw [eq,incident_tree_load sub f symm]

#print axioms incident_tree_load
#print axioms incident_complement_load
end PrescribedCoverAlgebra
