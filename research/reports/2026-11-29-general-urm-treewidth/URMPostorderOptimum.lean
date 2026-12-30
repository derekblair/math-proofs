import URMPostorderGraph
import URMCutOptimum

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

open URMTreewidth Finset
open scoped Classical

section Generic
variable {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V) (a : Input V)

/-- This specification has no reference to a decomposition, to
endpoint orders, or to the numbered history representation. -/
def Feasible (w : ℤ) (M : Finset (Sym2 V)) : Prop :=
  IsUniquelyRestricted G M ∧ a.required ⊆ M ∧ M ⊆ a.allowed ∧ signedWeight a.weight M = w

def Optimum (z : Answer) : Prop :=
  (z = none ↔ ∀ w M, ¬ Feasible G a w M) ∧
  ∀ w c, z = some (w,c) → (∃ M, Feasible G a w M) ∧
    ∀ u M, Feasible G a u M → u ≤ w

def Histogram (z : Answer) : Prop :=
  Optimum G a z ∧ ∀ w c, z = some (w,c) →
    (∀ i, c i = (({M | Feasible G a w M ∧ M.card = i} : Set _).ncard : ℤ)) ∧
    ∃ i, 0 < c i

end Generic

theorem feasible_iff {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {a : Input V} {w : ℤ} {M : Finset (Sym2 V)} :
    M ∈ uniqueAt G a w ↔ Feasible G a w M := by
  simp only [uniqueAt,candidatesAt,URMUnrank.fiber,Finset.mem_filter,Finset.mem_univ,Feasible]
  constructor
  · rintro ⟨⟨⟨_,_,score⟩,lo,hi⟩,hm⟩
    exact ⟨hm,lo,hi,score⟩
  · rintro ⟨hm,lo,hi,score⟩
    exact ⟨⟨⟨trivial,hm.1,score⟩,lo,hi⟩,hm⟩

theorem optimum_of_valid {V : Type} [inst : DecidableEq V] [Fintype V]
    (ord : LinearOrder V) {G : SimpleGraph V} {td : NiceTD V} {t : ℕ}
    {a : Input V} (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    Optimum G a ((solve (Polynomial.X : Poly) (instructions a t td)).map exactValue) := by
  let := ord
  cases Subsingleton.elim inst ord.toDecidableEq
  obtain ⟨empty,yes⟩ := solve_optimal (Polynomial.X : Poly) h req
  constructor
  · rw [Option.map_eq_none_iff,empty]
    exact ⟨fun no u M hm => no u ⟨M,feasible_iff.mpr hm⟩,
      fun no u ⟨M,hm⟩ => no u M (feasible_iff.mp hm)⟩
  · intro w c hp
    obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨⟨M,hm⟩,le⟩ := yes v hv
    have e : v.1 = w := congrArg Prod.fst eq
    subst w
    exact ⟨⟨M,feasible_iff.mp hm⟩,fun u N hn => le u ⟨N,feasible_iff.mpr hn⟩⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.feasible_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.optimum_of_valid
