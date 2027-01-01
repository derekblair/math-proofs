import HasseActiveRoute

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Grid Odometer CoMoMRecursiveEvaluator CoMoMActualStep
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- An empty result requests another descent. Each descent records one
return bit above the caller's delimiter. -/
def nextCoordinate (positive : Flow Reg) : Flow Reg :=
  .test (emptyCode (work 11)) (oneWord pw tmp total) <|
    .seq (put (work 22) true) <| .seq (drop (work 11)) <|
    .seq (popWord pw tmp (work 0) (work 20) aux)
      (activeRoute (zeroWord pw tmp total) .nop positive)

def search (positive : Flow Reg) : Flow Reg := .loop (emptyCode total) (nextCoordinate positive)

def rewind : Flow Reg :=
  .loop (dropRunCode (work 22)) (.seq (popWord pw tmp (work 20) (work 0) aux)
    (put (work 11) true))

def childRoute (positive : Flow Reg) : Flow Reg :=
  .seq (put (work 22) false) (.seq (search positive) rewind)

def answerWord (s : Store Reg) (w : ℕ) (y : ℤ) := s[total ↦ enc (w+1) y]

structure CallReady {r : ℕ} (s : Store Reg) (w : ℕ) (p : Alphabet r → ℤ) : Prop where
  target : s (work 0) = Child.packed (w+1) r p
  count : s (work 11) = unary r
  width : s pw = unary (w+1)
  temp : s tmp = []
  scratch : s aux = []
  left : s a = []
  out : s c = []
  saved : s e = []
  result : s total = []

def down {r : ℕ} (s : Store Reg) (w : ℕ) (p : Alphabet (r+1) → ℤ) :=
  suspended (s[work 22 ↦ true :: s (work 22)][work 11 ↦ unary r]) (w+1) p

variable {s t : Store Reg} {w r n : ℕ} {p : Alphabet (r+1) → ℤ}

theorem CallReady.downReady (h : CallReady s w p) :
    CallReady (down s w p) w (fun i : Alphabet r => p (.inl i)) :=
  ⟨rfl,rfl,h.width,h.temp,h.scratch,h.left,h.out,h.saved,h.result⟩

theorem rewind_step_exact (h : CallReady s w p) (y : ℤ)
    (rest : Runs rewind (answerWord s w y) t n) :
    Runs rewind (answerWord (down s w p) w y) t (4*w+9+n) := by
  let u := answerWord (down s w p) w y
  let v := u[work 22 ↦ s (work 22)]
  have test : execute (dropRunCode (work 22)) u = (some true,v) := by
    simp [dropRunCode,execute,show u (work 22) = true :: s (work 22) from rfl,v]
  have mv := Child.resume (I := pw) (J := tmp) (A := work 20) (P := work 0) (T := aux)
    (by decide) (w+1) r p (s (work 20)) (s := v) rfl rfl h.width h.temp h.scratch
  have step := mv.seq (put_runs (work 11) true _)
  refine (Runs.again test (step.congr ?_ rfl) rest).congr rfl (by omega)
  funext i
  by_cases hi : i = work 11
  · subst i; exact (unary_succ r).symm.trans h.count.symm
  by_cases hj : i = work 0
  · subst i; exact h.target.symm
  by_cases hk : i = work 20
  · subst i; rfl
  by_cases hl : i = work 22
  · subst i; rfl
  simp [v,u,answerWord,down,suspended,Function.update_apply,hi,hj,hk,hl]

theorem rewind_step (h : CallReady s w p) (y : ℤ)
    (rest : RunsLE rewind (answerWord s w y) t n) :
    RunsLE rewind (answerWord (down s w p) w y) t (4*w+9+n) := by
  obtain ⟨m, le, run⟩ := rest
  exact (rewind_step_exact h y run).le (by omega)

def nextTicks (w : ℕ) (x : ℤ) := 4*w+10 + activeTicks w x

theorem next_step_exact (h : CallReady s w p) {positive : Flow Reg}
    (lo : -2^w ≤ p (active (Alphabet r))) (hi : p (active (Alphabet r)) < 2^w)
    (run : Runs (if p (active (Alphabet r)) < 0 then zeroWord pw tmp total
      else if p (active (Alphabet r)) = 0 then .nop else positive) (down s w p) t n) :
    Runs (nextCoordinate positive) s t (nextTicks w (p (active (Alphabet r))) + n) := by
  have test := Layout.emptyCode_unary h.count
  rw [decide_eq_false (Nat.succ_ne_zero r)] at test
  have start := drop_runs (work 11) (s[work 22 ↦ true :: s (work 22)])
  rw [Function.update_of_ne (by decide : work 11 ≠ work 22),h.count,unary_succ,List.tail_cons] at start
  have move := Child.suspend (I := pw) (J := tmp) (A := work 20) (P := work 0) (T := aux)
    (by decide) (w+1) r p (s := s[work 22 ↦ true :: s (work 22)][work 11 ↦ unary r])
    h.target h.width h.temp h.scratch
  have testRun := activeRoute_exact (s := down s w p) (tail := s (work 20))
    ⟨rfl,h.width,h.temp,h.scratch,h.left,h.out,h.saved⟩ lo hi run
  unfold nextCoordinate
  exact (Runs.no test ((put_runs (work 22) true s).seq
    (start.seq (move.seq testRun)))).congr rfl (by unfold nextTicks; omega)

theorem next_step (h : CallReady s w p) {positive : Flow Reg}
    (lo : -2^w ≤ p (active (Alphabet r))) (hi : p (active (Alphabet r)) < 2^w)
    (run : RunsLE (if p (active (Alphabet r)) < 0 then zeroWord pw tmp total
      else if p (active (Alphabet r)) = 0 then .nop else positive) (down s w p) t n) :
    RunsLE (nextCoordinate positive) s t (18*w+37+n) := by
  obtain ⟨m, le, steps⟩ := run
  exact (next_step_exact h lo hi steps).le (by unfold nextTicks activeTicks; split <;> omega)

end HasseCounting.Stack.SampleSweep
