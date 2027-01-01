import URMRoutingMaps

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
open URMUnrank Finset

structure Indexer (m : ℕ) where
  down : Bus (m+1) → Output (Bus m)
  up : Bus m → Output (Bus (m+1))

variable {m : ℕ}

/-- Include the initial evaluation in the price of either direction. -/
def navigate (start : ℕ) (p : Probe m) (es : List (Fin m)) (q d : Bus m) : Indexer m :=
  ⟨fun x =>
    let z := descend p es q d x
    ⟨z.value,start + z.gates⟩,
   fun x =>
    let z := ascend p es q d x
    ⟨z.value,start + z.gates⟩⟩

variable {V : Type} [DecidableEq V] {E : Finset (Sym2 V)}

/-- The two maps work on words. A legal position is given by its
digits, and a matching by its membership bits in the edge order. -/
def InverseOn (f : Fin E.card ≃ ↥E) (u : Indexer E.card)
    (T : Finset (Finset (Sym2 V))) :=
  (∀ i < T.card, ∃ M ∈ T,
    (u.down (digits (E.card+1) i)).value = flags f M ∧
    number (E.card+1) (u.up (flags f M)).value = i) ∧
  ∀ M ∈ T,
    let i := number (E.card+1) (u.up (flags f M)).value
    i < T.card ∧ (u.down (digits (E.card+1) i)).value = flags f M

theorem inverse_on {p : Probe E.card} {c : Finset (Sym2 V) → Finset (Sym2 V) → ℕ}
    {f : Fin E.card ≃ ↥E} {S : Finset (Finset (Sym2 V))}
    (ok : Represents f p c) (hc : ∀ Q D, c Q D = (fiber S Q D).card)
    (start : ℕ) (es : List (Fin E.card)) (Q D : Finset (Sym2 V))
    (sub : Q ⊆ E) (allEdges : D ⊆ Q ∪ (names f es).toFinset) :
    InverseOn f (navigate start p es (flags f Q) (flags f D)) (fiber S Q D) := by
  have small : c Q D < 2^(E.card+1) := by
    rw [← ok Q D sub]
    exact number_lt _ _
  have down (i) (hi : i < c Q D) :
      (descend p es (flags f Q) (flags f D) (digits (E.card+1) i)).value =
        flags f (unrank c (names f es) Q D i) := by
    rw [descend_spec ok es Q D sub,number_digits _ _ (hi.trans small)]
  constructor
  · intro i hi
    rw [← hc] at hi
    let M := unrank c (names f es) Q D i
    have mem : M ∈ fiber S Q D :=
      (URMUnrank.cover hc (names f es) Q D allEdges M).mpr ⟨i,hi,rfl⟩
    have eq : indexOf c (names f es) Q D M = i := indexOf_unrank hc _ _ _ allEdges i hi
    have fits : indexOf c (names f es) Q D M < 2^(E.card+1) := by rw [eq]; exact hi.trans small
    exact ⟨M,mem,down i hi,(ascend_spec ok es Q D sub M fits).trans eq⟩
  · intro M hm
    obtain ⟨lt,eq⟩ := indexOf_spec hc (names f es) Q D allEdges M hm
    change number (E.card+1) (ascend p es (flags f Q) (flags f D) (flags f M)).value <
        (fiber S Q D).card ∧
      (descend p es (flags f Q) (flags f D) (digits (E.card+1)
        (number (E.card+1) (ascend p es (flags f Q) (flags f D) (flags f M)).value))).value =
        flags f M
    rw [ascend_spec ok es Q D sub M (lt.trans small),← hc,down _ lt,eq]
    exact ⟨lt,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.inverse_on
