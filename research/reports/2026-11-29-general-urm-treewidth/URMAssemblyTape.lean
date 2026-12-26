import URMAssemblyMachine
import URMRoutingIndex

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
open URMTreewidth URMUnrank Routing

/-- A concrete program string, its instruction count and the key
comparisons used to collect its intermediate tables. -/
structure Packet (n m : ℕ) where
  steps : ℕ
  bits : Bus (tapeBits n m steps)
  tests : ℕ

variable {V : Type} [LinearOrder V] {td : NiceTD V} {t : ℕ} {G : SimpleGraph V}

def generate (t B : ℕ) (td : NiceTD V) (f : Fin td.introEdges.card ≃ ↥td.introEdges) :
    Packet (Nat.log 2 td.introEdges.card + 1 + B) td.introEdges.card :=
  let a := prepare t (Nat.log 2 td.introEdges.card + 1 + B) td
  ⟨a.machine.length,tape (address f) a.machine,a.tests⟩

variable [Fintype V]

theorem generate_value (h : td.SubtreeValid G t) (B : ℕ)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let z := generate t B td f
    readCell (evalBits n m z.steps z.bits (inputBits f a n)).value = packed a t td := by
  intro m n z
  exact tape_value (B := B) f (prepare t n td).machine (prepare_value h B) a hw

/-- The same generated bits serve the histogram and both index maps,
including when the conditioned family is empty. -/
theorem generate_spec (h : td.RootValid G t) (B : ℕ)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (a : Input V) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let z := generate t B td f
    let x := inputBits f a n
    let y := (evalBits n m z.steps z.bits x).value
    (y.live = false ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    (y.live = true →
      let w := score n y.data.objective
      (uniqueAt G a w).Nonempty ∧ (∀ u, (uniqueAt G a u).Nonempty → u ≤ w) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a w).filter (fun M => M.card = i.val)).card) ∧
      ∀ (k : Option ℕ) (es : List (Fin m)) (Q D : Finset (Sym2 V)),
        Q ⊆ td.introEdges → D ⊆ Q ∪ (names f es).toFinset →
        let u := indexing n m z.steps z.bits x (sizeBits m k) es (flags f Q) (flags f D)
        InverseOn f u (fiber (bySize (uniqueAt G a w) k) Q D)) := by
  intro m n z x y
  have ok := generate_value h.1 B f
  have eq : readCell y = packed a t td := ok a hw
  obtain ⟨no,yes⟩ := cell_histogram h req eq
  refine ⟨no,fun live => ?_⟩
  obtain ⟨present,top,fields⟩ := yes live
  exact ⟨present,top,fields,
    tape_inverse (n := n) (r := z.steps) (B := B) h f z.bits ok a req hw live⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.generate_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Assembly.generate_spec
