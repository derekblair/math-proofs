import URMForestRecountPlan
import URMRadixSolve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
open URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {td : NiceTD V} {a : Input V} {t : ℕ}

theorem recount_histogram (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    let ans := recountSolve (Polynomial.X : Poly) (instructions a t td)
    (ans = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, ans = some v →
      (uniqueAt G a v.1).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ v.1) ∧
      ∀ i, v.2.coeff i = (((uniqueAt G a v.1).filter (fun M => M.card = i)).card : ℤ) := by
  simpa only [recount_solve] using Program.solve_histogram h req

/-- This version uses the same bounded coefficient ring at every
instruction. The recount happens before arithmetic on a table. -/
def recountPacked (a : Input V) (t : ℕ) (td : NiceTD V) :=
  recountSolve (Radix.base td.introEdges.card : Word td.introEdges.card) (instructions a t td)

theorem recount_packed (a : Input V) (t : ℕ) (td : NiceTD V) :
    recountPacked a t td = Radix.packed a t td := by
  rw [recountPacked,Radix.packed,recount_solve]

theorem recount_digits (h : td.RootValid G t)
    (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet) :
    (recountPacked a t td = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, recountPacked a t td = some v →
      (uniqueAt G a v.1).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ v.1) ∧
      ∀ i, v.2.val / (Radix.base td.introEdges.card)^i % Radix.base td.introEdges.card =
        ((uniqueAt G a v.1).filter (fun M => M.card = i)).card := by
  rw [recount_packed]
  exact Radix.histogram h req

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_histogram
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_packed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_digits
