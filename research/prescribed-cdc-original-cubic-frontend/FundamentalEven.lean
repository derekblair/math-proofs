import CoverAlgebra
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PrescribedCoverAlgebra

open SimpleGraph
open scoped BigOperators
universe u
variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]
variable [Fintype G.edgeSet]

abbrev Edge (G : SimpleGraph V) := ↥G.edgeSet

noncomputable def incidentEdges (G : SimpleGraph V) [Fintype G.edgeSet] (v : V) :
    Finset (Edge G) := by
  classical
  exact Finset.univ.filter fun e => v ∈ e.val

theorem mem_incidentEdges {v : V} {e : Edge G} :
    e ∈ incidentEdges G v ↔ v ∈ e.val := by
  classical
  simp [incidentEdges]

def delta (e : Edge G) : Edge G → Bit :=
  fun a => if a=e then 1 else 0

def vertexHit (a b : V) : Bit := if a=b then 1 else 0

private theorem add_self_bit (a : Bit) : a+a=0 :=
  (show ∀ a : Bit, a+a=0 by decide) a

private theorem delta_boundary {a b : V} (adj : G.Adj a b) (v : V) :
    (∑ x ∈ incidentEdges G v, delta ⟨Sym2.mk (a,b),adj⟩ x) =
      vertexHit v a+vertexHit v b := by
  classical
  simp only [delta,Finset.sum_ite_eq',mem_incidentEdges,Sym2.mem_iff]
  by_cases ha : v=a
  · subst v
    simp [vertexHit,adj.ne]
  · by_cases hb : v=b <;> simp [vertexHit,ha,hb,adj.ne.symm]

def walkIndicator {a b : V} : G.Walk a b → (Edge G → Bit)
  | .nil => 0
  | .cons (v:=x) h p => delta ⟨Sym2.mk (a,x),h⟩ + walkIndicator p

theorem walk_boundary {a b : V} (p : G.Walk a b) (v : V) :
    (∑ e ∈ incidentEdges G v, walkIndicator p e) =
      vertexHit v a+vertexHit v b := by
  induction p with
  | nil => simp [walkIndicator,add_self_bit]
  | @cons a x b adj q ih =>
    simp only [walkIndicator,Pi.add_apply,Finset.sum_add_distrib,delta_boundary,ih]
    calc
      (vertexHit v a+vertexHit v x)+(vertexHit v x+vertexHit v b) =
          vertexHit v a+((vertexHit v x+vertexHit v x)+vertexHit v b) := by
        ac_rfl
      _ = _ := by rw [add_self_bit,zero_add]

theorem closed_walk_even {a : V} (p : G.Walk a a) :
    Even (incidentEdges G) (walkIndicator p) := by
  intro v
  rw [walk_boundary,add_self_bit]

omit [Fintype G.edgeSet] in
theorem tree_walk_indicator_zero {T : SimpleGraph V} (h : T≤G)
    {u v : V} (p : T.Walk u v) {e : Edge G} (he : e.val ∉ T.edgeSet) :
    walkIndicator (p.mapLe h) e = 0 := by
  induction p with
  | nil => rfl
  | @cons a x b adj q ih =>
    simp only [Walk.mapLe,Walk.map_cons,walkIndicator,Pi.add_apply,ih,add_zero]
    unfold delta
    have hne : e ≠ ⟨Sym2.mk (a,x),h adj⟩ := by
      intro eq
      apply he
      rw [eq]
      exact adj
    change (if e = (⟨Sym2.mk (a,x),h adj⟩ : Edge G) then (1 : Bit) else 0) = 0
    rw [if_neg hne]

/-- Every prescribed edge has an even fundamental set taking value
one there and zero on the other prescribed edges. The path can be
any tree walk; no circuit decomposition is needed for evenness. -/
theorem fundamental_even_of_connected_complement
    {T : SimpleGraph V} (ht : T.Connected) (h : T≤G) (c : Edge G → Bit)
    (hc : ∀ e, c e=1 → e.val ∉ T.edgeSet) :
    ∀ e, c e=1 →
      ∃ f : Edge G → Bit, Even (incidentEdges G) f ∧
        ∀ x, c x=1 → f x=(if x=e then 1 else 0) := by
  intro e
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | h a b =>
    intro heC
    have adj : G.Adj a b := he
    let p : T.Walk b a := (ht b a).some
    let q := Walk.cons adj (p.mapLe h)
    refine ⟨walkIndicator q,closed_walk_even q,?_⟩
    intro x hx
    have hz := tree_walk_indicator_zero h p (hc x hx)
    change (delta ⟨Sym2.mk (a,b),adj⟩ x)+walkIndicator (p.mapLe h) x = _
    rw [hz,add_zero]
    rfl

#print axioms walk_boundary
#print axioms fundamental_even_of_connected_complement
end PrescribedCoverAlgebra
