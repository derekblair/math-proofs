import HasseRecursiveCall

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Grid Odometer CoMoMRecursiveEvaluator CoMoMActualStep
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- Scalar and cell records use separate stacks. Pushing above the existing
suffix preserves partially collected arrays in all enclosing frames. -/
def recordStack (cell : Bool) := if cell then work 25 else work 24

def deposit (cell : Bool) := popWord pw tmp total (recordStack cell) aux

def stored (s : Store Reg) (cell : Bool) (w : ℕ) (y : ℤ) :=
  s[recordStack cell ↦ enc (w+1) y ++ s (recordStack cell)]

variable {K : Type} [Fintype K] [DecidableEq K]
variable {w r B n : ℕ} {s t u : Store Reg} {m : K → ℕ}
  {D : K → Alphabet r → ℚ} {p : Alphabet r → ℤ}

theorem deposit_exact (h : CallReady s w p) (cell : Bool) (y : ℤ) :
    Runs (deposit cell) (answerWord s w y) (stored s cell w y) (4*w+7) := by
  have run := popWord_runs (I := pw) (I' := tmp) (A := total) (B := recordStack cell)
    (T := aux) (by cases cell <;> decide) (enc (w+1) y) List.nil (s := answerWord s w y)
    (by rw [List.append_nil]; rfl) (by rw [enc_length]; exact h.width) h.temp h.scratch
  rw [enc_length] at run
  refine run.congr ?_ (by omega)
  have ne : recordStack cell ≠ total := by cases cell <;> decide
  simp only [answerWord,Function.update_idem,Function.update_of_ne ne,← h.result,
    Function.update_eq_self,stored]

theorem deposit_runs (h : CallReady s w p) (cell : Bool) (y : ℤ) :
    RunsLE (deposit cell) (answerWord s w y) (stored s cell w y) (4*w+7) :=
  (deposit_exact h cell y).le le_rfl

def handlers (next : Bool → Flow Reg) (cell : Bool) := Flow.seq (deposit cell) (next cell)

/-- Local work after a return, including any further calls it schedules. -/
def Continue (next : Bool → Flow Reg) (cell : Bool) (s t : Store Reg) (cost : ℕ) : Prop :=
  ∃ u a b, a+b ≤ cost ∧ RunsLE (next cell) s u a ∧ Segment (handlers next) u t b

theorem stored_child {next : Bool → Flow Reg} (cell : Bool) (h : CallReady s w p)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (hp : ResumeTrace (handlers next) w B m r D p (marked (tagged s cell)))
    (after : Continue next cell (stored s cell w (Exec.point r D m p).num) t n) :
    Segment (handlers next) (marked (tagged s cell)) t
      (descentCost w B r + 4*w+8+n) := by
  obtain ⟨v,a,b,le,run,rest⟩ := after
  have step := (deposit_runs h cell (Exec.point r D m p).num).seq run
  exact ((child_segment h cell range hp step).trans rest).mono (by omega)

end HasseCounting.Stack.SampleSweep
