import HassePositiveSolver

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- A false bit selects the scalar return, true a cell return. Each call
also delimits its own run of suspended coordinates on stack 22. -/
def tagCall (cell : Bool) : Flow Reg :=
  .seq (put (work 23) cell) (put (work 22) false)

def tagged (s : Store Reg) (cell : Bool) := s[work 23 ↦ cell :: s (work 23)]

theorem tagCall_exact (s : Store Reg) (cell : Bool) :
    Runs (tagCall cell) s (marked (tagged s cell)) 2 :=
  (put_runs _ _ _).seq (put_runs _ _ _)

theorem tagCall_runs (s : Store Reg) (cell : Bool) :
    RunsLE (tagCall cell) s (marked (tagged s cell)) 2 :=
  (tagCall_exact s cell).le le_rfl

/-- Both handlers may issue another call or leave a word for the caller.
Only the stack of return bits grows with recursion depth. -/
def returnLoop (k : Bool → Flow Reg) : Flow Reg :=
  .loop (peekCode (work 23)) <| .test (emptyCode total) (nextCoordinate (tagCall false))
    (.seq rewind (.test (dropRunCode (work 23)) (k true) (k false)))

def recursive (k : Bool → Flow Reg) : Flow Reg := .seq (tagCall false) (returnLoop k)

/-- A prefix of the loop, independent of the final destination. -/
def Segment (k : Bool → Flow Reg) (s t : Store Reg) (b : ℕ) : Prop :=
  ∀ u n, RunsLE (returnLoop k) t u n → RunsLE (returnLoop k) s u (b+n)

variable {k : Bool → Flow Reg} {s t u : Store Reg} {b n : ℕ}

theorem Segment.trans (h : Segment k s t b) (g : Segment k t u n) :
    Segment k s u (b+n) := by
  intro v a rest
  rw [Nat.add_assoc]
  exact h _ _ (g _ _ rest)

theorem Segment.mono (h : Segment k s t b) (le : b ≤ n) : Segment k s t n :=
  fun _ _ rest => (h _ _ rest).mono (Nat.add_le_add_right le _)

theorem peek_pending (h : s (work 23) ≠ []) :
    execute (peekCode (work 23)) s = (some true,s) := by
  cases e : s (work 23) with
  | nil => contradiction
  | cons x xs =>
    simp only [peekCode,execute,e,List.head?_cons,List.tail_cons,Function.update_self,
      Function.update_idem]
    rw [← e,Function.update_eq_self]

theorem dispatch_down (h : s (work 23) ≠ []) (e : s total = [])
    (step : RunsLE (nextCoordinate (tagCall false)) s t b) : Segment k s t (b+2) := by
  intro v a rest
  have test : execute (emptyCode total) s = (some true,s) := by simp [emptyCode,execute,e]
  unfold returnLoop at *
  exact (RunsLE.again (peek_pending h) (RunsLE.yes test step) rest).mono (by omega)

theorem dispatch_return (cell : Bool) (h : s (work 23) ≠ []) (e : s total ≠ [])
    (back : RunsLE rewind s (tagged t cell) b) (step : RunsLE (k cell) t u n) :
    Segment k s u (b+n+3) := by
  intro v a rest
  have test : execute (dropRunCode (work 23)) (tagged t cell) = (some cell,t) := by
    cases cell <;> simp [dropRunCode,execute,tagged]
  have cont : RunsLE (.test (dropRunCode (work 23)) (k true) (k false))
      (tagged t cell) u (n+1) := by
    cases cell
    · exact RunsLE.no test step
    · exact RunsLE.yes test step
  unfold returnLoop at *
  exact (RunsLE.again (peek_pending h) (RunsLE.no (Minor.emptyCode_ne e) (back.seq cont))
    rest).mono (by omega)

theorem recursive_runs (h : t (work 23) = [])
    (body : Segment k (marked (tagged s false)) t b) :
    RunsLE (recursive k) s t (b+3) := by
  have stop : RunsLE (returnLoop k) t t 1 := by
    apply RunsLE.exit
    simp [peekCode,execute,h]
  exact ((tagCall_runs s false).seq (body _ _ stop)).mono (by omega)

end HasseCounting.Stack.SampleSweep
