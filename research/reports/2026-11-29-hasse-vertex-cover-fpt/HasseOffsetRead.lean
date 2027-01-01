import HasseOffsetRank

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Records CoMoMRecursiveEvaluator CoMoMContraction CoMoMSquareSystem
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def fetchInitial := Flow.seq offsetRank (.seq cellIndex (readFlow (cellsOn false)))

/-- The requested offset arrives on the digit stack, and the slot on 27.
Stack 31 starts empty and retains the computed rank for repeated reads. -/
theorem fetchInitial_runs {M r W : ℕ} (m : Fin M → ℕ)
    (D : Fin M → Alphabet (r+1) → ℚ) (p : Alphabet r → ℤ)
    (u : Unknown (Alphabet r) (Fin M)) {s : Store Reg} {older : List ℤ}
    (ready : SweepReady M r s)
    (h : BlockReady false s M W 0 u.1.val
      (bankValues (initialCell m (CoMoMActualStep.inactiveD D) p) (bankOrder M r ((M+1)^r))) older) :
    let i := (bankOrder M r ((M+1)^r)).idxOf u.2.val
    RunsLE fetchInitial (visiting s (digitsOf u.2.val))
      ((withRank s i)[work 27 ↦ List.nil][total ↦ enc W
        (Exec.read (Exec.run D m p (Exec.point r (CoMoMActualStep.inactiveD D)) 0) u).num ++ s total])
      (rankCost M r + (Layout.mulUCost i M + readCost (i*M+u.1.val) W)) := by
  have ha : deg u.2.val ≤ M := by simpa using u.2.property
  refine (offsetRank_runs ready h.block u.2.val ha).seq (readInitial m D p u (older := older) ?_)
  exact ⟨⟨h.table,h.index,h.width,h.count,h.buffer,h.scratch⟩,rfl,h.slots,h.temp,h.auxEmpty⟩

end HasseCounting.Stack.SampleSweep
