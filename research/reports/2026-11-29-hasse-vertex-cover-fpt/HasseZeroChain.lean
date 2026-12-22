import HasseDimensionRoute

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMActualStep
local notation:max v "[" k " ↦ " t "]" => Function.update v k t
variable {K : Type} [Fintype K] [DecidableEq K]

/-- Only the first strictly positive coordinate reached needs an array solve. -/
def PositiveTrace (positive : Flow Reg) (w B : ℕ) (m : K → ℕ) :
    (r : ℕ) → (K → Alphabet r → ℚ) → (Alphabet r → ℤ) → Store Reg → Prop
  | 0, _, _, _ => True
  | r+1, D, p, s =>
    let v := down s w p
    let x := p (active (Alphabet r))
    (0 < x → RunsLE positive v (answerWord v w (Exec.point (r+1) D m p).num) B) ∧
    (x = 0 → PositiveTrace positive w B m r (inactiveD D) (fun i => p (.inl i)) v)

def chainCost (w B r : ℕ) := B + 3*w+10 + r*(22*w+47)

variable {positive : Flow Reg} {w B r : ℕ} {s t : Store Reg} {m : K → ℕ}
  {D : K → Alphabet r → ℚ} {p : Alphabet r → ℤ}

private theorem stopSearch (positive : Flow Reg) (s : Store Reg) (w : ℕ) (y : ℤ) :
    RunsLE (search positive) (answerWord s w y) (answerWord s w y) 1 := by
  apply RunsLE.exit
  apply Minor.emptyCode_ne
  intro he
  have bad := congrArg List.length he
  simp [answerWord,enc_length] at bad

theorem chain_runs (h : CallReady s w p)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (hp : PositiveTrace positive w B m r D p s) {n : ℕ}
    (ret : RunsLE rewind (answerWord s w (Exec.point r D m p).num) t n) :
    ∃ u a b, a+b ≤ chainCost w B r + n ∧ RunsLE (search positive) s u a ∧
      RunsLE rewind u t b := by
  induction r generalizing s n with
  | zero =>
    have step := oneWord_runs (W := pw) (W' := tmp) (A := total)
      (by decide) w h.width h.temp h.result
    have test := Layout.emptyCode_unary h.count
    simp only [decide_true] at test
    have body : RunsLE (nextCoordinate positive) s (answerWord s w 1) (3*w+7+1) :=
      RunsLE.yes test (step.le le_rfl)
    have done := RunsLE.again (by simp [emptyCode,execute,h.result] :
      execute (emptyCode total) s = (some true,s)) body (stopSearch positive s w 1)
    simp only [Exec.point,Rat.num_one] at ret
    exact ⟨_,_,_,by unfold chainCost; omega,done,ret⟩
  | succ r ih =>
    let x := p (active (Alphabet r))
    let v := down s w p
    let y := (Exec.point (r+1) D m p).num
    have back := rewind_step h y ret
    have test : execute (emptyCode total) s = (some true,s) := by simp [emptyCode,execute,h.result]
    have hx := range (active (Alphabet r))
    rw [PositiveTrace] at hp
    by_cases hz : x = 0
    · have eq : y = (Exec.point r (inactiveD D) m (fun i => p (.inl i))).num := by
        unfold y
        rw [Exec.point]
        simp [show p (active (Alphabet r)) = 0 from hz]
      rw [eq] at back
      obtain ⟨u,i,j,le,go,finish⟩ := ih h.downReady (fun k => range (.inl k)) (hp.2 hz) back
      have step := next_step h (positive := positive) hx.1 hx.2 (t := v) (n := 0) (by
        simp only [show p (active (Alphabet r)) = 0 from hz,lt_self_iff_false,↓reduceIte]
        exact Runs.nop.le le_rfl)
      have run := RunsLE.again test step go
      refine ⟨u,_,j,?_,run,finish⟩
      unfold chainCost at *
      rw [Nat.succ_mul r (22*w+47)]
      omega
    have branch : RunsLE (if x < 0 then zeroWord pw tmp total else if x = 0 then .nop else positive)
        v (answerWord v w y) (3*w+5+B) := by
      by_cases hn : x < 0
      · have eq : y = 0 := by
          unfold y
          rw [Exec.point]
          simp [show ¬ 0 ≤ p (active (Alphabet r)) from not_le.mpr hn]
        rw [ite_eq_left hn,eq]
        have zrun := zeroWord_runs (W := pw) (W' := tmp) (A := total) (by decide)
          (w+1) (s := v) h.width h.temp
        rw [show v total = [] from h.result,List.append_nil,← enc_zero] at zrun
        exact zrun.le (by omega)
      rw [ite_eq_right hn,ite_eq_right hz]
      exact (hp.1 (show 0 < x by omega)).mono (by omega)
    have run := RunsLE.again test (next_step h hx.1 hx.2 branch) (stopSearch positive v w y)
    refine ⟨_,_,_,?_,run,back⟩
    unfold chainCost
    rw [Nat.succ_mul r (22*w+47)]
    omega

def marked (s : Store Reg) := s[work 22 ↦ false :: s (work 22)]

theorem childRoute_runs (h : CallReady s w p)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (hp : PositiveTrace positive w B m r D p (marked s)) :
    RunsLE (childRoute positive) s (answerWord s w (Exec.point r D m p).num)
      (chainCost w B r + 2) := by
  let y := (Exec.point r D m p).num
  have ret : RunsLE rewind (answerWord (marked s) w y) (answerWord s w y) 1 := by
    apply RunsLE.exit
    have e : (answerWord (marked s) w y)[work 22 ↦ s (work 22)] = answerWord s w y := by
      funext i
      by_cases hi : i = work 22
      · subst i; rfl
      simp [answerWord,marked,Function.update_apply,hi]
    simp only [dropRunCode,execute,show answerWord (marked s) w y (work 22) =
      false :: s (work 22) from rfl,List.head?_cons,List.tail_cons,e]
  have hm : CallReady (marked s) w p :=
    ⟨h.target,h.count,h.width,h.temp,h.scratch,h.left,h.out,h.saved,h.result⟩
  obtain ⟨u,i,j,le,go,finish⟩ := chain_runs hm range hp ret
  exact (((put_runs (work 22) false s).le le_rfl).seq (go.seq finish)).mono (by omega)

end HasseCounting.Stack.SampleSweep
