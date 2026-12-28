import URMHeadBudget
import URMHandoffSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open URMTreewidth URMUnrank Dense Routing Assembly Forest.Stream
variable {m : ℕ}

def solve (n g : ℕ) (x : Streams m) := HeadTape.checked n m x.steps g x.tape x.input

def index (n g : ℕ) (x : Streams m) (k : Bus (m+1)) : Maps m :=
  navigateFrom n m x.steps x.tape (screen g x.input false).2 k (List.finRange m) x.force x.permit

theorem solve_eq (n g : ℕ) (x : Streams m) :
    solve n g x = Dense.answer n g x := checked_eq _ _ _ _ _ _

theorem index_eq (n g : ℕ) (x : Streams m) (k : Bus (m+1)) :
    index n g x k = Dense.walk n g x k := by
  simp only [index,navigate_eq,screen_start,Dense.walk]

theorem index_paid (n g : ℕ) (x : Streams m) (k : Bus (m+1)) :
    let z := index n g x k
    (∀ i, charge n m x.steps m ≤ reserve (z.unrank i)) ∧
    (∀ M, charge n m x.steps m ≤ reserve (z.rank M)) := by
  simpa only [index,List.length_finRange] using charge_paid n m x.steps x.tape
    (screen g x.input false).2 k (List.finRange m) x.force x.permit

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem head_solver (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let x := p.program.value
    let y := (solve n p.guard x).out.value
    (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
    (y.live = true →
      let u := score n y.data.objective
      (uniqueAt G a u).Nonempty ∧ (∀ v, (uniqueAt G a v).Nonempty → v ≤ u) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
      ∀ k : Option ℕ, Q ⊆ E → D ⊆ E →
        InverseOn (numbering E) (index n p.guard x (sizeBits m k)).project
          (fiber (bySize (uniqueAt G a u) k) Q D)) := by
  simpa only [solve_eq,index_eq] using Handoff.handoff_solver valid B a hw Q D

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.solve_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.index_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.index_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.head_solver
