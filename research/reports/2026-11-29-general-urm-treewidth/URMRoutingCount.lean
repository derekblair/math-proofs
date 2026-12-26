import URMRoutingProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
open URMTreewidth Finset
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {td : NiceTD V} {t n r B : ℕ}

theorem read_small (h : td.RootValid G t) {a : Input V}
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    {v} (hit : packed a t td = some v) (k : Option ℕ) :
    Radix.read td.introEdges.card v.2 k < base td.introEdges.card := by
  rw [read_eq h req hit k]
  have small := (family h a v.1).1
  cases k with
  | none => exact small
  | some i => exact (card_filter_le (uniqueAt G a v.1) (fun M => M.card = i)).trans_lt small

/-- A single data path handles every allowed mask and every
additional requirement on the input edge list. -/
theorem probe_spec (h : td.RootValid G t)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (z : Bus (tapeBits n td.introEdges.card r))
    (ok : ∀ a : Input V, (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
      readCell (evalBits n td.introEdges.card r z (inputBits f a n)).value = packed a t td)
    (a : Input V) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (w : Bus (n+1)) (k : Option ℕ) :
    Represents f (probe n td.introEdges.card r z (inputBits f a n) w
      (sizeBits td.introEdges.card k)) (Radix.count a t td (score n w) k) := by
  intro Q D sub
  let b := restrictInput a Q D
  have reqE : a.required ⊆ td.introEdges := by
    rw [← h.2.2] at req
    exact fun _ he => req he
  have le : b.required ⊆ td.introEdges := union_subset reqE sub
  have valid : (↑b.required : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [← h.2.2]
    exact fun _ he => le he
  have eq := ok b hw
  let y := (evalBits n td.introEdges.card r z (inputBits f b n)).value
  have bound (v) (hv : readCell y = some v) :=
    read_small h valid (eq.symm.trans hv) k
  simp only [probe,inputBits,Layout.recover,condition_load]
  change number _ (scalar w (sizeBits td.introEdges.card k) y).value =
    if b.required ⊆ td.introEdges then
      match packed b t td with
      | none => 0
      | some v => if v.1 = score n w then Radix.read td.introEdges.card v.2 k else 0
    else 0
  rw [if_pos le,scalar_value w k y bound]
  change readCell y = packed b t td at eq
  rw [eq] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.read_small
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.probe_spec
