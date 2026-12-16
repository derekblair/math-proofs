import MathProofs.PrescribedCDC.CubicChartSolver
import MathProofs.PrescribedCDC.CircuitIndex

namespace PrescribedCoverAlgebra

open SimpleGraph
universe u v
variable {V : Type u} {L : Type v} {G T Q : SimpleGraph V}
variable [DecidableEq V] [Fintype G.edgeSet] [∀ v, Fintype (T.neighborSet v)]

/-- Once the marked vertices of each cycle are numbered around that
cycle, all exact unordered edge chart data are derived by Lean.
The adjacency equation just says that the prescribed graph is the
disjoint union of these cyclic orders. -/
theorem chart_from_circular_order
    (hQ : Q≤G) (mark : V→L)
    (len : L→Nat) (long : ∀ i, 3≤len i)
    (ord : ∀ i, Fin (len i) ≃ {v : V // T.degree v=1 ∧ mark v=i})
    (edgeEq : ∀ a b, Q.Adj a b ↔ ∃ (i : L) (j : Fin (len i)),
      let n := successor (by have := long i; omega) j
      (a=(ord i j).val ∧ b=(ord i n).val) ∨ (b=(ord i j).val ∧ a=(ord i n).val)) :
    let pos : ∀ i : L, 0<len i := fun i => by have := long i; omega
    ∃ (edgeAt : (i : L) → Fin (len i) → Edge G)
      (lookup : Edge G → Option (Σ i : L, Fin (len i))),
      (∀ i j, lookup (edgeAt i j)=some ⟨i,j⟩) ∧
      (∀ e : Edge G, e.val∈Q.edgeSet ↔ (lookup e).isSome=true) ∧
      (∀ z, T.degree z≠1 →
        part (fun e : Edge G => e.val∈Q.edgeSet) (incidentEdges G z)=∅) ∧
      ∀ (i : L) (j : Fin (len i)),
        edgeAt i j ≠ edgeAt i (predecessor (pos i) j) ∧
        part (fun e : Edge G => e.val∈Q.edgeSet) (incidentEdges G (ord i j).val)=
          {edgeAt i j,edgeAt i (predecessor (pos i) j)} := by
  classical
  let pos : ∀ i : L, 0<len i := fun i => by have := long i; omega
  let S := Σ i : L, Fin (len i)
  let vert (s : S) : V := (ord s.1 s.2).val
  let nxt (s : S) : S := ⟨s.1,successor (pos s.1) s.2⟩
  let prv (s : S) : S := ⟨s.1,predecessor (pos s.1) s.2⟩
  have vInj : Function.Injective vert := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have ei : mark (ord i j).val=i := (ord i j).property.2
    have ek : mark (ord k l).val=k := (ord k l).property.2
    have hi : i=k := ei.symm.trans ((congrArg mark h).trans ek)
    subst k
    have hj : j=l := (ord i).injective (Subtype.ext h)
    subst l
    rfl
  have predNext (s : S) : prv (nxt s)=s := by
    rcases s with ⟨i,j⟩
    change (⟨i,predecessor (pos i) (successor (pos i) j)⟩ : S)=⟨i,j⟩
    rw [pred_succ]
  have nextPred (s : S) : nxt (prv s)=s := by
    rcases s with ⟨i,j⟩
    change (⟨i,successor (pos i) (predecessor (pos i) j)⟩ : S)=⟨i,j⟩
    rw [succ_pred]
  have twiceNe (s : S) : nxt (nxt s)≠s := by
    rcases s with ⟨i,j⟩
    intro h
    have eq : successor (pos i) (successor (pos i) j)=j := by
      injection h
    exact succ_twice_not_self (pos i) (long i) j eq
  have qEdge (s : S) : Q.Adj (vert s) (vert (nxt s)) :=
    (edgeEq _ _).mpr ⟨s.1,s.2,Or.inl ⟨rfl,rfl⟩⟩
  let edgeIdx (s : S) : Edge G := ⟨s(vert s,vert (nxt s)),hQ (qEdge s)⟩
  have atInj : Function.Injective edgeIdx := by
    intro a b h
    have e := Sym2.eq_iff.mp (congrArg Subtype.val h)
    rcases e with ⟨e,_⟩|⟨e,g⟩
    · exact vInj e
    · have a1 : a=nxt b := vInj e
      have b1 : nxt a=b := vInj g
      rw [a1] at b1
      exact (twiceNe b b1).elim
  have dom (e : Edge G) : e.val∈Q.edgeSet ↔ ∃ s : S, edgeIdx s=e := by
    constructor
    · rcases e with ⟨e,he⟩
      induction e using Sym2.ind with
      | h a b =>
        intro h
        have qe : Q.Adj a b := h
        obtain ⟨i,j,he⟩ := (edgeEq a b).mp qe
        rcases he with ⟨ea,eb⟩|⟨eb,ea⟩
        · exact ⟨⟨i,j⟩,Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨ea.symm,eb.symm⟩))⟩
        · exact ⟨⟨i,j⟩,Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨eb.symm,ea.symm⟩))⟩
    · rintro ⟨s,rfl⟩
      exact qEdge s
  let lookup (e : Edge G) : Option S :=
    if h : ∃ s : S, edgeIdx s=e then some h.choose else none
  have lookupAt (s : S) : lookup (edgeIdx s)=some s := by
    have h : ∃ w : S, edgeIdx w=edgeIdx s := ⟨s,rfl⟩
    simp only [lookup,dite_eq_left h]
    exact congrArg some (atInj h.choose_spec)
  have lookupDom (e : Edge G) : e.val∈Q.edgeSet ↔ (lookup e).isSome=true := by
    rw [dom]
    by_cases h : ∃ w : S, edgeIdx w=e <;> simp [lookup,h]
  have valAt (s : S) : T.degree (vert s)=1 := (ord s.1 s.2).property.1
  have partMem (z : V) (s : S) :
      edgeIdx s ∈ part (fun e : Edge G => e.val∈Q.edgeSet) (incidentEdges G z) ↔
        z=vert s ∨ z=vert (nxt s) := by
    rw [mem_part,mem_incidentEdges]
    have hp : (edgeIdx s).val ∈ Q.edgeSet := (dom _).mpr ⟨s,rfl⟩
    simp only [hp,and_true]
    exact Sym2.mem_iff
  refine ⟨fun i j => edgeIdx ⟨i,j⟩,lookup,fun i j => lookupAt ⟨i,j⟩,lookupDom,?_,?_⟩
  · intro z hz
    ext e
    simp only [Finset.notMem_empty,iff_false]
    intro he
    have hc := (mem_part _ _ _).mp he
    obtain ⟨s,rfl⟩ := (dom e).mp hc.2
    rcases (partMem z s).mp he with h|h
    · exact hz (h ▸ valAt s)
    · exact hz (h ▸ valAt (nxt s))
  · intro i j
    let s : S := ⟨i,j⟩
    change edgeIdx s≠edgeIdx (prv s) ∧
      part (fun e : Edge G => e.val∈Q.edgeSet) (incidentEdges G (vert s))={edgeIdx s,edgeIdx (prv s)}
    refine ⟨?_,?_⟩
    · intro h
      have eq := congrArg nxt (atInj h)
      rw [nextPred] at eq
      have hs : nxt (nxt s)=s := (congrArg nxt eq).trans eq
      exact twiceNe s hs
    · ext e
      constructor
      · intro he
        obtain ⟨w,rfl⟩ := (dom e).mp ((mem_part _ _ _).mp he).2
        rcases (partMem (vert s) w).mp he with h|h
        · obtain rfl := vInj h
          exact Finset.mem_insert_self _ _
        · have hw : prv s=w := (congrArg prv (vInj h)).trans (predNext w)
          rw [←hw]
          simp
      · intro he
        simp only [Finset.mem_insert,Finset.mem_singleton] at he
        rcases he with rfl|rfl
        · exact (partMem _ _).mpr (Or.inl rfl)
        · exact (partMem _ _).mpr (Or.inr (congrArg vert (nextPred s).symm))

end PrescribedCoverAlgebra
