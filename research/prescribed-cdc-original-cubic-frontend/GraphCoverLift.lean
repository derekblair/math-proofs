import FundamentalEven

namespace PrescribedCoverAlgebra

open SimpleGraph
open scoped BigOperators
universe u
variable {V : Type u} {G T Q : SimpleGraph V} [DecidableEq V]
variable [Fintype G.edgeSet]

noncomputable def cycleBit (Q : SimpleGraph V) (e : Edge G) : Bit := by
  classical
  exact if e.val ∈ Q.edgeSet then 1 else 0

theorem cycleBit_even (sub : Q≤G) [∀ v, Fintype (Q.neighborSet v)]
    (degree : ∀ v : V, Q.degree v=0 ∨ Q.degree v=2) :
    Even (incidentEdges G) (cycleBit Q) := by
  classical
  intro v
  let s := (incidentEdges G v).filter fun e => e.val ∈ Q.edgeSet
  have card : (Q.neighborFinset v).card=s.card := by
    refine Finset.card_bij (fun a ha => ⟨Sym2.mk (v,a),sub ((Q.mem_neighborFinset v a).mp ha)⟩) ?_ ?_ ?_
    · intro a ha
      apply Finset.mem_filter.mpr
      exact ⟨mem_incidentEdges.mpr (by simp), (Q.mem_neighborFinset v a).mp ha⟩
    · intro a ha b hb eq
      have eq' := congrArg Subtype.val eq
      exact Sym2.congr_right.mp eq'
    · rintro ⟨e,he⟩
      induction e using Sym2.ind with
      | h a b =>
        intro hm
        have hs := Finset.mem_filter.mp hm
        have hQ : Q.Adj a b := hs.2
        have hmem := mem_incidentEdges.mp hs.1
        rcases Sym2.mem_iff.mp hmem with hA|hB
        · subst v
          exact ⟨b,(Q.mem_neighborFinset a b).mpr hQ,Subtype.ext rfl⟩
        · subst v
          exact ⟨a,(Q.mem_neighborFinset b a).mpr hQ.symm,Subtype.ext Sym2.eq_swap⟩
  have count : (∑ e ∈ incidentEdges G v, cycleBit Q e) = (s.card : Bit) := by
    simp [s,cycleBit]
  rw [count,←card,card_neighborFinset_eq_degree]
  rcases degree v with h|h <;> rw [h] <;> decide

/-- Actual graph version of the HOZZ cover replacement step, starting
from an even pair of flow coordinates already extended to the graph. -/
theorem prescribed_cover_of_extended_flow (ht : T.Connected) (hT : T≤G)
    (hQ : Q≤G) [∀ v, Fintype (Q.neighborSet v)]
    (disj : ∀ a b, T.Adj a b → ¬ Q.Adj a b)
    (degree : ∀ v : V, Q.degree v=0 ∨ Q.degree v=2)
    (f g : Edge G → Bit) (hf : Even (incidentEdges G) f)
    (hg : Even (incidentEdges G) g)
    (nz : ∀ e, f e=0 ∧ g e=0 → e.val ∈ Q.edgeSet) :
    ∃ a b c d : Edge G → Bit, FiveCover (incidentEdges G) a b c d (cycleBit Q) := by
  classical
  have disjointE {e : Sym2 V} (h : e ∈ Q.edgeSet) : e ∉ T.edgeSet := by
    induction e using Sym2.ind with
    | h a b => exact fun he => disj a b he h
  apply prescribed_five_algebra _ f g (cycleBit Q) hf hg (cycleBit_even hQ degree)
  · intro e he
    simp [cycleBit,nz e he]
  · intro e he
    apply fundamental_even_of_connected_complement ht hT (cycleBit Q) _ e he.1
    intro x hx
    by_cases h : x.val ∈ Q.edgeSet
    · exact disjointE h
    · simp [cycleBit,h] at hx

#print axioms cycleBit_even
#print axioms prescribed_cover_of_extended_flow
end PrescribedCoverAlgebra
