import URMForestRecountRoot
import URMRadixIndex

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
open URMTreewidth URMUnrank
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {td : NiceTD V} {a : Input V} {t : ℕ} {w : ℤ}

/-- Each restricted query also recomputes all signs. Keep the original
optimum fixed, and reject a required edge outside the supplied tree. -/
def recountCount (a : Input V) (t : ℕ) (td : NiceTD V) (w : ℤ)
    (size : Option ℕ) (Q D : Finset (Sym2 V)) : ℕ :=
  let b := restrictInput a Q D
  if b.required ⊆ td.introEdges then
    match recountPacked b t td with
    | none => 0
    | some v => if v.1 = w then Radix.read td.introEdges.card v.2 size else 0
  else 0

theorem recount_count (a : Input V) (t : ℕ) (td : NiceTD V) (w : ℤ) (k : Option ℕ) :
    recountCount a t td w k = Radix.count a t td w k := by
  funext Q D
  simp only [recountCount,Radix.count,recount_packed]

theorem recount_card (h : td.RootValid G t)
    (top : ∀ z, (uniqueAt G a z).Nonempty → z ≤ w) (k : Option ℕ)
    (Q D : Finset (Sym2 V)) :
    recountCount a t td w k Q D = (fiber (bySize (uniqueAt G a w) k) Q D).card := by
  rw [recount_count,Radix.count_eq h]
  exact tableCount_card h top k Q D

theorem recount_indices (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    {v} (run : recountPacked a t td = some v) (k : Option ℕ) (es : List (Sym2 V))
    (Q D : Finset (Sym2 V)) (ha : D ⊆ Q ∪ es.toFinset) :
    let c := recountCount a t td v.1 k
    let S := bySize (uniqueAt G a v.1) k
    Set.BijOn (unrank c es Q D) ↑(Finset.range (c Q D)) ↑(fiber S Q D) ∧
      (∀ i < c Q D, indexOf c es Q D (unrank c es Q D i) = i) ∧
      ∀ M ∈ fiber S Q D, indexOf c es Q D M < c Q D ∧
        unrank c es Q D (indexOf c es Q D M) = M := by
  have hc := recount_card h ((recount_digits h req).2 v run).2.1 k
  exact ⟨bijection hc es Q D ha,indexOf_unrank hc es Q D ha,indexOf_spec hc es Q D ha⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_count
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_card
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_indices
