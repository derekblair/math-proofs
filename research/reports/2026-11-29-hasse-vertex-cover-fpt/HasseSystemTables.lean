import HasseCramerOrder
import HasseMinorBuild
import HasseSampleDivide

/-! The table producer may visit the unknowns and the equations in
different orders. Each record has a local CE or PC specification. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg CoMoMRecursiveEvaluator CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

abbrev Entries := ℕ → ℕ → ℤ

def prepared (s : Store Reg) (n w : ℕ) (A B : Entries) :=
  s[work 40 ↦ unary n][work 41 ↦ (Det.records n w A).flatten]
    [work 42 ↦ (Det.records n w B).flatten]

noncomputable def determinant (n : ℕ) (A : Entries) : ℤ :=
  (Matrix.of fun i j : Fin n => A i j).det

variable {M r n : ℕ}

/-- The ordinary table A and the replaced table B have the same layout.
The right side in B is already scaled by the successor level. -/
structure Rows (rows : Fin n ≃ Row (Alphabet r) (Fin M))
    (cols : Fin n ≃ Unknown (Alphabet r) (Fin M)) (i : Unknown (Alphabet r) (Fin M))
    (m : Fin M → ℕ) (d : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ)
    (N : Alphabet r → ℤ) (l : ℕ) (x : Unknown (Alphabet r) (Fin M) → ℤ)
    (A B : Entries) : Prop where
  ordinary : ∀ a b : Fin n, A a b = FrameSolve.entry d m (cols b) (rows a)
  replaced : ∀ a b : Fin n, B a b =
    if cols b = i then FrameSolve.scaled m zeta N l x (rows a) else A a b

theorem Rows.operands {rows : Fin n ≃ Row (Alphabet r) (Fin M)}
    {cols : Fin n ≃ Unknown (Alphabet r) (Fin M)} {i : Unknown (Alphabet r) (Fin M)}
    {m : Fin M → ℕ} {d : Fin M → Alphabet r → ℤ} {zeta : Fin M → ℤ}
    {N : Alphabet r → ℤ} {l : ℕ} {x : Unknown (Alphabet r) (Fin M) → ℤ}
    {A B : Entries} (ok : Rows rows cols i m d zeta N l x A B) (s : Store Reg) (W : ℕ) :
    s[a ↦ enc W (determinant n B)][b ↦ enc W ((l+1 : ℤ) * determinant n A)] =
      orderedInputs (cols.symm.trans rows) s W l i m d zeta N x := by
  let e := cols.symm.trans rows
  let C : Matrix _ _ ℤ := Matrix.of fun a b => FrameSolve.entry d m b (e a)
  let rhs := FrameSolve.scaled m zeta N l x ∘ e
  have orig : (Matrix.of fun a b : Fin n => A a b) = C.submatrix cols cols := by
    ext a b
    simp [C,e,ok.ordinary]
  have repl : (Matrix.of fun a b : Fin n => B a b) = (C.updateCol i rhs).submatrix cols cols := by
    ext a b
    simp [Matrix.updateCol_apply,C,e,rhs,ok.replaced,ok.ordinary]
  unfold determinant
  rw [orig,repl,Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self] <;> rfl

end HasseCounting.Stack.SampleSweep.SystemTables
