import MathProofs.PrescribedCDC.TreeEdgeIncidence
import MathProofs.PrescribedCDC.PhysicalMarkFlux
import Mathlib.Algebra.BigOperators.Fin

namespace PrescribedCoverAlgebra

open SimpleGraph MarkedTreeCut
open scoped BigOperators
universe u v
variable {V : Type u} {L : Type v} {G T Q : SimpleGraph V}
variable [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype G.edgeSet]
variable [∀ v, Fintype (T.neighborSet v)]

noncomputable def markedSet (T : SimpleGraph V) [∀ v, Fintype (T.neighborSet v)]
    (mark : V→L) (i : L) : Finset V := by
  classical
  exact Finset.univ.filter fun x => T.degree x=1 ∧ mark x=i

omit [DecidableEq V] in
private theorem marked_balance {A : Type*} [AddCommGroup A] (mark : V→L)
    (load : V → A)
    (bal : (∑ x ∈ Finset.univ.filter (fun x : V => T.degree x=1),
      pointFlux (mark x) (load x))=0)
    (i : L) : (∑ x ∈ markedSet T mark i, load x)=0 := by
  classical
  have h := congrFun bal i
  simp only [Finset.sum_apply,pointFlux,Pi.zero_apply] at h
  convert h using 1
  unfold markedSet
  rw [←Finset.filter_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  simp [eq_comm]

omit [DecidableEq V] in
private theorem len_balance {A : Type*} [AddCommGroup A] (mark : V→L) (i : L)
    {n : Nat} (ord : Fin n ≃ {v : V // T.degree v=1 ∧ mark v=i})
    (load : V → A) (bal : (∑ x ∈ markedSet T mark i,load x)=0) :
    (∑ j ∈ Finset.range n, (if h : j<n then load (ord ⟨j,h⟩).val else 0))=0 := by
  classical
  rw [←Finset.sum_fin_eq_sum_range (fun j => load (ord j).val),←bal]
  refine Finset.sum_bij (fun a _ => (ord a).val) ?_ ?_ ?_ ?_
  · intro a ha
    simpa [markedSet] using (ord a).property
  · intro a ha b hb h
    exact ord.injective (Subtype.ext h)
  · intro z hz
    have hp : T.degree z=1 ∧ mark z=i := by simpa [markedSet] using hz
    exact ⟨ord.symm ⟨z,hp⟩,Finset.mem_univ _,congrArg Subtype.val (ord.apply_symm_apply _)⟩
  · intros; rfl

variable [∀ v, Fintype (Q.neighborSet v)]

/-- Compose actual marked tree incidence, an explicit circuit chart,
and the ordinary Lean five-cover construction. -/
theorem cover_from_charted_tree_flow
    (ht : T.Connected) (hT : T≤G) (hQ : Q≤G)
    (cover : ∀ a b, G.Adj a b ↔ T.Adj a b ∨ Q.Adj a b)
    (disjoint : ∀ a b, T.Adj a b → ¬Q.Adj a b)
    (qdeg : ∀ v : V, Q.degree v=0 ∨ Q.degree v=2)
    (mark : V→L)
    (f : V→V→(Bit×Bit))
    (symm : ∀ a b, T.Adj a b → f a b=f b a)
    (nZero : ∀ a b, T.Adj a b → f a b≠0)
    (cons : ∀ v, T.degree v≠1 → (∑ w ∈ T.neighborFinset v,f v w)=0)
    (balanced :
      (∑ x ∈ Finset.univ.filter (fun x : V => T.degree x=1),
        pointFlux (mark x) (∑ w ∈ T.neighborFinset x,f x w))=0)
    (len : L→Nat) (pos : ∀ i, 0<len i)
    (ord : ∀ i, Fin (len i) ≃ {v : V // T.degree v=1 ∧ mark v=i})
    (edgeAt : (i : L) → Fin (len i) → Edge G)
    (lookup : Edge G → Option (Σ i : L, Fin (len i)))
    (inverse : ∀ i j, lookup (edgeAt i j)=some ⟨i,j⟩)
    (isQ : ∀ e : Edge G, e.val∈Q.edgeSet ↔ (lookup e).isSome=true)
    (absent : ∀ v, T.degree v≠1 →
      part (fun e : Edge G => e.val∈Q.edgeSet) (incidentEdges G v)=∅)
    (atMark : ∀ (i : L) (j : Fin (len i)),
      edgeAt i j ≠ edgeAt i (predecessor (pos i) j) ∧
      part (fun e : Edge G => e.val∈Q.edgeSet) (incidentEdges G (ord i j).val)=
        {edgeAt i j,edgeAt i (predecessor (pos i) j)}) :
    ∃ a b c d : Edge G → Bit, FiveCover (incidentEdges G) a b c d (cycleBit Q) := by
  classical
  let load (v : V) := ∑ w ∈ T.neighborFinset v, f v w
  let d (i : L) (j : Nat) : Bit×Bit :=
    if h : j<len i then load (ord i ⟨j,h⟩).val else 0
  let old (e : Edge G) := symmetrizeTree T f symm e.val
  have bal (i) : (∑ j ∈ Finset.range (len i), d i j)=0 :=
    len_balance mark i (ord i) load (marked_balance mark load balanced i)
  have twice : ∀ a : Bit×Bit, a+a=0 := by decide
  obtain ⟨ext,hex,heven⟩ := extend_flow_from_chart twice (incidentEdges G)
    (fun e : Edge G => e.val∈Q.edgeSet) old len pos edgeAt lookup inverse isQ d bal (by
      intro v
      rw [incident_complement_load hT cover disjoint f symm v]
      by_cases h : T.degree v=1
      · let y : {w : V // T.degree w=1 ∧ mark w=mark v} := ⟨v,h,rfl⟩
        have k : ∃ j : Fin (len (mark v)), (ord (mark v) j).val=v :=
          ⟨(ord (mark v)).symm y,congrArg Subtype.val ((ord (mark v)).apply_symm_apply y)⟩
        obtain ⟨j,hj⟩ := k
        have e := atMark (mark v) j
        rw [hj] at e
        have deq : d (mark v) j.val = load v := by
          dsimp only [d]
          rw [dite_eq_left j.isLt]
          have jf : (⟨j.val,j.isLt⟩ : Fin (len (mark v)))=j := Fin.ext rfl
          rw [jf,hj]
        exact Or.inr ⟨mark v,j,e.1,e.2,deq.symm⟩
      · exact Or.inl ⟨absent v h,cons v h⟩)
  have ev₁ : Even (incidentEdges G) (fun e => (ext e).1) := by
    intro v
    have hh := congrArg (AddMonoidHom.fst Bit Bit) (heven v)
    rw [map_sum,map_zero] at hh
    exact hh
  have ev₂ : Even (incidentEdges G) (fun e => (ext e).2) := by
    intro v
    have hh := congrArg (AddMonoidHom.snd Bit Bit) (heven v)
    rw [map_sum,map_zero] at hh
    exact hh
  apply prescribed_cover_of_extended_flow ht hT hQ disjoint qdeg _ _ ev₁ ev₂
  intro e hn
  by_contra he
  have ev : ext e=0 := Prod.ext hn.1 hn.2
  rw [hex e he] at ev
  rcases e with ⟨e,hG⟩
  induction e using Sym2.ind with
  | h a b =>
    have h := ((cover a b).mp hG).resolve_right he
    unfold old at ev
    rw [symmetrize_adj f symm h] at ev
    exact nZero a b h ev

end PrescribedCoverAlgebra
