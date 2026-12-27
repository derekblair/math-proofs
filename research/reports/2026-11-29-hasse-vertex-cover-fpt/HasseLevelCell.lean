import HasseSuccessorDivide
import HasseOffsetRead
import HasseLevelLoop

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Records CoMoMRecursiveEvaluator CoMoMContraction CoMoMActualStep CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r R B n w : ℕ} {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ}
  {p : Alphabet (r+1) →₀ ℤ}

/-- The same offset reader serves every level, including the bank used
by the final active-coordinate sum. -/
theorem fetchLevel_exact (f : (Alphabet r → ℕ) → Fin M → ℤ)
    (u : Unknown (Alphabet r) (Fin M)) {s : Store Reg} {older : List ℤ}
    (ready : SweepReady M r s)
    (h : BlockReady false s M w 0 u.1.val
      (bankValues f (bankOrder M r ((M+1)^r))) older) :
    let i := (bankOrder M r ((M+1)^r)).idxOf u.2.val
    Runs fetchInitial (visiting s (digitsOf u.2.val))
      ((withRank s i)[work 27 ↦ List.nil][total ↦ enc w (f u.2.val u.1) ++ s total])
      (rankTicks M u.2.val + (Layout.mulUCost i M + readCost (i*M+u.1.val) w)) := by
  have ha : deg u.2.val ≤ M := by simpa using u.2.property
  refine (offsetRank_exact ready h.block u.2.val ha).seq
    (readRanked_exact f _ _ (bankComplete.mpr ha) u.1 (other := false) (older := older) ?_)
  exact ⟨⟨h.table,h.index,h.width,h.count,h.buffer,h.scratch⟩,rfl,h.slots,h.temp,h.auxEmpty⟩

theorem fetchLevel_runs (f : (Alphabet r → ℕ) → Fin M → ℤ)
    (u : Unknown (Alphabet r) (Fin M)) {s : Store Reg} {older : List ℤ}
    (ready : SweepReady M r s)
    (h : BlockReady false s M w 0 u.1.val
      (bankValues f (bankOrder M r ((M+1)^r))) older) :
    let i := (bankOrder M r ((M+1)^r)).idxOf u.2.val
    RunsLE fetchInitial (visiting s (digitsOf u.2.val))
      ((withRank s i)[work 27 ↦ List.nil][total ↦ enc w (f u.2.val u.1) ++ s total])
      (rankCost M r + (Layout.mulUCost i M + readCost (i*M+u.1.val) w)) :=
  (fetchLevel_exact f u ready h).le (Nat.add_le_add (rankTicks_le M u.2.val) le_rfl)

/-- The assembly code supplies only the two signed words. No trace of
division or of the successor bank sweep is required of it. -/
theorem assembledCell_runs (h : Ready R B n (r+1) D m p) (hk : Fintype.card (Fin M) ≤ B)
    (l : ℕ) (hl : l+1 ≤ n) (i : Unknown (Alphabet r) (Fin M))
    (coeff : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ)
    (hd : ∀ k j, D k (.inl j) = coeff k j)
    (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (hw : FrameSolve.bits R B n ≤ w) (v : Store Reg) (hv : CellScratch v)
    (assemble : Flow Reg) (cost : ℕ) :
    let N := fun j : Alphabet r => p (.inl j)
    let x := fun u : Unknown (Alphabet r) (Fin M) => levelCell D m N l u.2.val u.1
    let row := squareIndexEquiv (Alphabet r) (Fin M)
    let A : Matrix _ _ ℤ := Matrix.of fun t j => FrameSolve.entry coeff m j (row t)
    let rhs := FrameSolve.scaled m zeta N l x ∘ row
    RunsLE assemble v (v[a ↦ enc (w+1) (A.updateCol i rhs).det][b ↦ enc (w+1) ((l+1 : ℤ) * A.det)]) cost →
    RunsLE (.seq assemble finishCell) v
      (v[total ↦ enc (w+1) (levelCell D m N (l+1) i.2.val i.1)]) (cost + finishCellCost w) := by
  intro N x row A rhs run
  rw [levelCell_succ]
  exact run.seq (finishCell_runs h hk l hl i coeff zeta hd hz w hw v hv)

end HasseCounting.Stack.SampleSweep
