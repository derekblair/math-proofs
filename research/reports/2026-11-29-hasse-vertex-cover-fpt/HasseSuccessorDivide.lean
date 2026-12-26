import HasseSuccessorBank
import HasseFrameSolve

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r R B n : ℕ} {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ}
  {p : Alphabet (r+1) →₀ ℤ}

/-- Read the integer right-side operands from the level used by the sweep. -/
theorem levelCell_cast (h : Ready R B n (r+1) D m p) (l : ℕ) (hl : l ≤ n)
    (i : Unknown (Alphabet r) (Fin M)) :
    cells D m p l i = (levelCell D m (fun j => p (.inl j)) l i.2.val i.1 : ℚ) := by
  have ha : CoMoMContraction.deg i.2.val ≤ M := by simpa using i.2.property
  obtain ⟨y,_,hy⟩ := h.stored l hl i
  change cells D m p l i = y at hy
  unfold levelCell
  rw [dite_eq_left ha, FrameSolve.run_cells h l]
  change cells D m p l i = ((cells D m p l i).num : ℚ)
  rw [hy, Rat.num_natCast, Int.cast_natCast]

def finishCell : Flow Reg := .seq (divFlow alu) (moveWord c total tmp)

def finishCellCost (w : ℕ) := 15*(w+2) + Div.ticks (w+1) (w+1) + (2*(w+1)+2)

structure CellScratch (v : Store Reg) : Prop where
  left : v a = []
  right : v b = []
  out : v c = []
  factor : v d = []
  saved : v e = []
  result : v f = []
  quo : v g = []
  temp : v tmp = []
  dest : v total = []

theorem transferQuotient (v : Store Reg) (hv : CellScratch v) (w y : ℕ)
    (num divisor : ℤ) :
    let u := v[a ↦ enc (w+1) num][b ↦ enc (w+1) divisor]
    RunsLE (divFlow alu) u (u[a ↦ []][b ↦ []][c ↦ enc (w+1) y])
      (15*(w+2) + Div.ticks (w+1) (w+1)) →
    RunsLE finishCell u (v[total ↦ enc (w+1) y]) (finishCellCost w) := by
  intro u run
  let t := u[a ↦ List.nil][b ↦ List.nil][c ↦ enc (w+1) y]
  have mv := moveWord_runs (A := c) (B := total) (T := tmp) (by decide)
    (enc (w+1) y) (s := t) rfl hv.temp
  refine (run.seq (mv.le le_rfl)).congr rfl ?_ (by rw [enc_length]; exact le_rfl)
  rw [show t total = [] from hv.dest, List.append_nil]
  funext q
  cases q <;> first | rfl | exact hv.left.symm | exact hv.right.symm | exact hv.out.symm

/-- The two supplied determinant words are consumed. The only change to
the pre-assembly store is the numerator expected by successorBank_runs. -/
theorem finishCell_runs (h : Ready R B n (r+1) D m p) (hk : Fintype.card (Fin M) ≤ B)
    (l : ℕ) (hl : l+1 ≤ n) (i : Unknown (Alphabet r) (Fin M))
    (coeff : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ)
    (hd : ∀ k j, D k (.inl j) = coeff k j)
    (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (w : ℕ) (hw : FrameSolve.bits R B n ≤ w) (v : Store Reg) (hv : CellScratch v) :
    let N := fun j : Alphabet r => p (.inl j)
    let old := Exec.run D m N (Exec.point r (inactiveD D)) l
    let x := fun u : Unknown (Alphabet r) (Fin M) => levelCell D m N l u.2.val u.1
    let row := squareIndexEquiv (Alphabet r) (Fin M)
    let A : Matrix _ _ ℤ := Matrix.of fun t j => FrameSolve.entry coeff m j (row t)
    let rhs := FrameSolve.scaled m zeta N l x ∘ row
    let num := (A.updateCol i rhs).det
    let divisor := (l+1 : ℤ) * A.det
    RunsLE finishCell (v[a ↦ enc (w+1) num][b ↦ enc (w+1) divisor])
      (v[total ↦ enc (w+1) (Exec.read (Exec.advance D m N l old) i).num])
      (finishCellCost w) := by
  intro N old x row A rhs num divisor
  let u := v[a ↦ enc (w+1) num][b ↦ enc (w+1) divisor]
  obtain ⟨y,hy,run⟩ := FrameSolve.divide_step h hk l hl i coeff zeta x hd hz
    (levelCell_cast h l (by omega)) alu (by decide) w u hw rfl rfl
    hv.out hv.factor hv.saved hv.result hv.quo
  have ey : (Exec.read (Exec.advance D m N l old) i).num = (y : ℤ) := by
    change (Exec.read (Exec.run D m N (Exec.point r (inactiveD D)) (l+1)) i).num = _
    unfold N
    rw [FrameSolve.run_cells h, hy, Rat.num_natCast]
  rw [ey]
  exact transferQuotient v hv w y num divisor run

end HasseCounting.Stack.SampleSweep
