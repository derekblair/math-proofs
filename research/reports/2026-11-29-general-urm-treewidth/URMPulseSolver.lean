import URMPulseBudget
import URMHeadSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open URMTreewidth Dense Routing Assembly URMUnrank Forest.Stream
variable {m : ℕ}

/-- No position list or indexed reads of the rank target.
Start with the same solve, then use its returned program and bank. -/
def walkBits (n g : ℕ) (x : Streams m) (k : Bus (m+1)) : Maps m :=
  let y := HeadTape.replay n m x.steps x.tape (HeadTape.screen g x.input false).2
  let p : Test m := fun q d =>
    (HeadTape.trial n m x.steps y.code y.bank y.result.out.value.data.objective k q d).test
  ⟨fun i => Sequential.start y.result (downward p x.force x.permit i).result,
    fun M => Sequential.start y.result (upward p x.force x.permit M).result⟩

theorem walkBits_eq (n g : ℕ) (x : Streams m) (k : Bus (m+1)) :
    walkBits n g x k = HeadTape.index n g x k := by
  simp only [walkBits,HeadTape.index,HeadTape.navigateFrom,downward_eq,upward_eq,
    Forward.unrank_eq,Forward.rank_eq]

theorem walkBits_paid (n g : ℕ) (x : Streams m) (k : Bus (m+1)) :
    let z := walkBits n g x k
    (∀ i, cost m ≤ 4*(z.unrank i).out.gates+4) ∧
    (∀ M, cost m+4*m ≤ 4*(z.rank M).out.gates+4) := by
  let b := (pull g x.input).rest
  let y := evaluate n m x.steps x.tape b
  let p := query n m x.steps x.tape b y.out.value.data.objective k
  rw [walkBits_eq,HeadTape.index_eq]
  constructor
  · intro i
    have h := down_floor p (List.finRange m) x.force x.permit i
    rw [List.length_finRange] at h
    exact (Nat.le_add_right (cost m) (4*m)).trans (fee_le (h.trans (Nat.le_add_left _ y.out.gates)))
  · intro M
    have h := up_floor p (List.finRange m) x.force x.permit M
    rw [List.length_finRange] at h
    exact fee_le (h.trans (Nat.le_add_left _ y.out.gates))

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem pulse_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let x := p.program.value
    let y := (HeadTape.solve n p.guard x).out.value
    (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
    (y.live = true →
      let u := score n y.data.objective
      (uniqueAt G a u).Nonempty ∧ (∀ v, (uniqueAt G a v).Nonempty → v ≤ u) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
      ∀ k : Option ℕ, Q ⊆ E → D ⊆ E →
        InverseOn (numbering E) (walkBits n p.guard x (sizeBits m k)).project
          (fiber (bySize (uniqueAt G a u) k) Q D)) := by
  simpa only [walkBits_eq] using HeadTape.head_solver valid B a hw Q D

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.walkBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.walkBits_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.pulse_solver
