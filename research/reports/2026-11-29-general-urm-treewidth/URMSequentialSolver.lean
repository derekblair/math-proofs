import URMSequentialIndex
import URMAssemblyCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
open Routing Assembly URMTreewidth URMUnrank
variable {V : Type} [LinearOrder V] {td : NiceTD V} {t : ℕ} {G : SimpleGraph V}

/-- The actual list writer from the assembly pass. The only length
parameter that controls the interpreter loop is the number of blocks. -/
def program (t B : ℕ) (td : NiceTD V) (f : Fin td.introEdges.card ≃ ↥td.introEdges) :=
  let n := Nat.log 2 td.introEdges.card + 1 + B
  serialize (edgeArray f) (prepare t n td).machine

theorem program_eq (t B : ℕ) (td : NiceTD V) (f : Fin td.introEdges.card ≃ ↥td.introEdges) :
    program t B td f = List.ofFn (generate t B td f).bits :=
  stream_eq t B td f

theorem program_cost (t B : ℕ) (td : NiceTD V) (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (a : Input V) (k : Bus (td.introEdges.card+1)) (es : List (Fin td.introEdges.card))
    (q d : Bus td.introEdges.card) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let r := (generate t B td f).steps
    let z := program t B td f
    let x := frames (socketLayout n) (loadBank f a n)
    let y := evaluate n m r z x
    let u := maps n m r z x k es q d
    y.out.gates = price n m r ∧ y.reads = readCost n m r ∧
    y.writes = writeCost n m r ∧ y.rest = [] ∧ y.bits.length = cellBits n m ∧
    (∀ i, Costs n m r es.length 9 (u.unrank i)) ∧
    (∀ M, Costs n m r es.length 6 (u.rank M)) := by
  intro m n r z x y u
  have eq : z = List.ofFn (generate t B td f).bits := program_eq t B td f
  unfold u y
  rw [eq]
  obtain ⟨gates,reads,writes,rest,size⟩ := evaluate_cost r (generate t B td f).bits
    (loadBank f a n)
  exact ⟨gates,reads,writes,rest,size,maps_cost r (generate t B td f).bits
    (loadBank f a n) k es q d⟩

variable [Fintype V]

/-- The tape and bank are lists throughout execution. Decode the
written answer using the same reader as for a stored register. -/
theorem program_spec (h : td.RootValid G t) (B : ℕ)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (a : Input V) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let r := (generate t B td f).steps
    let z := program t B td f
    let x := frames (socketLayout n) (loadBank f a n)
    let y := (fetch (cellLayout n m) (evaluate n m r z x).bits).value
    (y.live = false ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    (y.live = true →
      let w := score n y.data.objective
      (uniqueAt G a w).Nonempty ∧ (∀ u, (uniqueAt G a u).Nonempty → u ≤ w) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a w).filter (fun M => M.card = i.val)).card) ∧
      ∀ (k : Option ℕ) (es : List (Fin m)) (Q D : Finset (Sym2 V)),
        Q ⊆ td.introEdges → D ⊆ Q ∪ (names f es).toFinset →
        let u := maps n m r z x (sizeBits m k) es (flags f Q) (flags f D)
        InverseOn f u.project (fiber (bySize (uniqueAt G a w) k) Q D)) := by
  intro m n r z x y
  have out : y = (evalBits n m r (generate t B td f).bits (inputBits f a n)).value := by
    unfold y z x
    rw [program_eq,evaluate_exact]
    have hx := fetch_record (cellLayout n m)
      (evalBits n m r (generate t B td f).bits (inputBits f a n)).value []
    rw [List.append_nil] at hx
    exact congrArg Readout.value hx
  rw [out]
  obtain ⟨no,yes⟩ := generate_spec h B f a req hw
  refine ⟨no,fun live => ?_⟩
  obtain ⟨present,top,fields,inv⟩ := yes live
  refine ⟨present,top,fields,fun k es Q D sub allEdges => ?_⟩
  dsimp only [z,x]
  rw [program_eq,maps_project]
  exact inv k es Q D sub allEdges

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.program_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.program_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.program_spec
