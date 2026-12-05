import ChartFromOrder
import WalkCycleIndex

namespace PrescribedCoverAlgebra

open SimpleGraph MarkedTreeCut MarkedTreeCut.TreeOrientation
open scoped BigOperators
universe u v
variable {V : Type u} {L : Type v} {G T Q : SimpleGraph V}
variable [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype G.edgeSet] [Fintype T.edgeSet]
variable [∀ v, Fintype (G.neighborSet v)] [∀ v, Fintype (T.neighborSet v)]
variable [∀ v, Fintype (Q.neighborSet v)]

/-- An actual unindexed vertex-disjoint circuit decomposition supplies
all the cyclic chart data. The two coverage equations say precisely
that the prescribed edges are the union of the announced circuits,
and each label's marked leaves are the vertices of its own circuit. -/
theorem unindexed_cubic_to_prescribed_five
    (ht : T.IsTree)
    (cubic : ∀ v : V, G.degree v=3)
    (qdeg : ∀ v : V, Q.degree v=0 ∨ Q.degree v=2)
    (cover : ∀ a b, G.Adj a b ↔ T.Adj a b ∨ Q.Adj a b)
    (disjoint : ∀ a b, T.Adj a b → ¬Q.Adj a b)
    (mark : V→L) (i0 : L)
    (root : L→V) (walk : ∀ i, G.Walk (root i) (root i))
    (cycles : ∀ i, (walk i).IsCycle)
    (support : ∀ (i : L) (v : V), v∈(walk i).support ↔ T.degree v=1 ∧ mark v=i)
    (qedges : ∀ a b, Q.Adj a b ↔ ∃ i, Sym2.mk (a,b)∈(walk i).edges)
    (cyclicFour : ∀ s : V → Bool, HasCycleOn G s false → HasCycleOn G s true →
      4 ≤ ∑ e ∈ G.edgeFinset, edgeCutWeight s e)
    (solve : ∀ p q : Branch L, Robust p q → ∃ a : Bit×Bit, ProfileFits p q a 0) :
    ∃ a b c d : Edge G → Bit, FiveCover (incidentEdges G) a b c d (cycleBit Q) := by
  classical
  let len (i : L) := (walk i).length
  have long (i : L) : 3≤len i := (cycles i).three_le_length
  let toLeaf (i : L) (j : Fin (len i)) : {v : V // T.degree v=1 ∧ mark v=i} :=
    ⟨cycleVertex (walk i) j,(support i _).mp ((cycleVertex_range (cycles i) _).mp ⟨j,rfl⟩)⟩
  have bij (i : L) : Function.Bijective (toLeaf i) := by
    constructor
    · intro p q eq
      exact cycleVertex_inj (cycles i) (congrArg Subtype.val eq)
    · intro v
      obtain ⟨j,hj⟩ := (cycleVertex_range (cycles i) _).mpr ((support i _).mpr v.property)
      exact ⟨j,Subtype.ext hj⟩
  let ord (i : L) := Equiv.ofBijective (toLeaf i) (bij i)
  have ordered (a b : V) : Q.Adj a b ↔ ∃ (i : L) (j : Fin (len i)),
      let n := successor (by have := long i; omega) j
      (a=(ord i j).val ∧ b=(ord i n).val) ∨ (b=(ord i j).val ∧ a=(ord i n).val) := by
    rw [qedges]
    constructor
    · rintro ⟨i,h⟩
      obtain ⟨j,eq⟩ := (cycleVertex_edges (cycles i) _).mp h
      exact ⟨i,j,(Sym2.eq_iff.mp eq).imp id (fun z => ⟨z.2,z.1⟩)⟩
    · rintro ⟨i,j,eq⟩
      exact ⟨i,(cycleVertex_edges (cycles i) _).mpr
        ⟨j,Sym2.eq_iff.mpr (eq.imp id (fun z => ⟨z.2,z.1⟩))⟩⟩
  have same (a b : V) (hs : Q.Adj a b) : mark a=mark b := by
    obtain ⟨i,j,he⟩ := (ordered a b).mp hs
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ((ord _ _).property.2).trans ((ord _ _).property.2).symm
  have markedCircuit (i : L) : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
      ∀ w ∈ p.support, Q.degree w=2 ∧ mark w=i := by
    refine ⟨root i,walk i,cycles i,?_⟩
    intro v hv
    obtain ⟨h,hi⟩ := (support i v).mp hv
    have eq := degree_add_of_partition cover disjoint v
    rw [cubic v,h] at eq
    exact ⟨by omega,hi⟩
  have hQ : Q≤G := fun a b h => (cover a b).mpr (Or.inr h)
  let pos (i : L) : 0<len i := by have := long i; omega
  obtain ⟨edgeAt,lookup,inv,hm,absent,atMark⟩ := chart_from_circular_order hQ mark len long ord ordered
  exact charted_cubic_to_prescribed_five ht cubic qdeg cover disjoint mark i0 same markedCircuit
    cyclicFour solve len pos ord edgeAt lookup inv hm absent atMark

#print axioms unindexed_cubic_to_prescribed_five
end PrescribedCoverAlgebra
