import URMRoutingInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
open URMTreewidth

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V} {td : NiceTD V}
    {t : ℕ}

/-- Transport any correct machine to the binary format in a chosen edge order. -/
theorem tape_value {n B : ℕ} (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (c : Machine V n td.introEdges.card)
    (ok : ∀ a : Input V, (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
      readCell (c.eval (ports a n)).result.value = packed a t td)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    readCell (evalBits n td.introEdges.card c.length (tape (address f) c)
      (inputBits f a n)).value = packed a t td := by
  have cap : ∀ e ∈ td.introEdges, ((narrow td.introEdges a).weight e).natAbs ≤ 2^B := by
    intro e he
    simpa [narrow,he] using hw e he
  rw [inputBits,evalBits_value,expand_load,ok _ cap]
  unfold packed instructions
  rw [narrow_schedule a td (Finset.Subset.refl _)]

theorem cell_histogram {n : ℕ} (h : td.RootValid G t) {a : Input V}
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    {y : Cell n td.introEdges.card} (eq : readCell y = packed a t td) :
    (y.live = false ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    (y.live = true →
      let w := score n y.data.objective
      (uniqueAt G a w).Nonempty ∧ (∀ u, (uniqueAt G a u).Nonempty → u ≤ w) ∧
      ∀ i : Fin (td.introEdges.card+1),
        number (td.introEdges.card+1) (fieldBits td.introEdges.card y.data.residue i) =
          ((uniqueAt G a w).filter (fun M => M.card = i.val)).card) := by
  obtain ⟨absent,found⟩ := histogram h req
  constructor
  · rw [← absent,← eq,readCell]
    cases y.live <;> simp
  intro live
  have hit : packed a t td = some (readValue y.data) := by rw [← eq,readCell,if_pos live]
  obtain ⟨feasible,best,fields⟩ := found _ hit
  exact ⟨feasible,best,fun i =>
    (fieldBits_spec td.introEdges.card y.data.residue i).trans (fields i.val)⟩

/-- The tape is chosen once in the supplied edge order. Its cost
bound applies to arbitrary strings, not just encodings of valid masks. -/
theorem solver (h : td.SubtreeValid G t) (B : ℕ)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let L := td.nodeCount * perNode (t+1) n m
    ∃ r ≤ L, ∃ z : Bus (tapeBits n m r), tapeBits n m r ≤ tapeBits n m L ∧
      (∀ x, (evalBits n m r z x).gates ≤ price n m L) ∧
      ∀ a : Input V, (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
        readCell (evalBits n m r z (inputBits f a n)).value = packed a t td := by
  intro m n L
  obtain ⟨c,len,_,ok⟩ := machine_exists h B
  obtain ⟨size,cost⟩ := resources_mono n m len
  refine ⟨c.length,len,tape (address f) c,size,?_,?_⟩
  · intro x
    rw [evalBits_gates]
    exact cost
  exact tape_value (B := B) f c ok

/-- A pure bit-string input for one optimum and all its size counts.
The weight bound covers every introduced edge in every query. -/
theorem routed_histogram (h : td.RootValid G t) (B : ℕ)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let L := td.nodeCount * perNode (t+1) n m
    ∃ r ≤ L, ∃ z : Bus (tapeBits n m r), tapeBits n m r ≤ tapeBits n m L ∧
      (∀ x, (evalBits n m r z x).gates ≤ price n m L) ∧
      ∀ a : Input V, (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet →
        (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
        let y := (evalBits n m r z (inputBits f a n)).value
        (y.live = false ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
        (y.live = true →
          let w := score n y.data.objective
          (uniqueAt G a w).Nonempty ∧ (∀ u, (uniqueAt G a u).Nonempty → u ≤ w) ∧
          ∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
            ((uniqueAt G a w).filter (fun M => M.card = i.val)).card) := by
  intro m n L
  obtain ⟨r,len,z,size,cost,ok⟩ := solver h.1 B f
  refine ⟨r,len,z,size,cost,?_⟩
  intro a req hw y
  have eq : readCell y = packed a t td := ok a hw
  exact cell_histogram h req eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.tape_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.cell_histogram
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.solver
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.routed_histogram
