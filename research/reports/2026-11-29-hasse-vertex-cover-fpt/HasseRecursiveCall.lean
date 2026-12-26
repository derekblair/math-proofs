import HasseContinuation

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMActualStep
local notation:max v "[" k " ↦ " t "]" => Function.update v k t
variable {K : Type} [Fintype K] [DecidableEq K]

/-- The scalar call has already been issued when a positive target is
encountered. Its continuation must ultimately leave the parent result. -/
def ResumeTrace (k : Bool → Flow Reg) (w B : ℕ) (m : K → ℕ) :
    (r : ℕ) → (K → Alphabet r → ℚ) → (Alphabet r → ℤ) → Store Reg → Prop
  | 0, _, _, _ => True
  | r+1, D, p, s =>
    let v := down s w p
    let x := p (active (Alphabet r))
    (0 < x → Segment k (marked (tagged v false))
      (answerWord v w (Exec.point (r+1) D m p).num) B) ∧
    (x = 0 → ResumeTrace k w B m r (inactiveD D) (fun i => p (.inl i)) v)

variable {k : Bool → Flow Reg} {w B r : ℕ} {s t u : Store Reg} {m : K → ℕ}
  {D : K → Alphabet r → ℚ} {p : Alphabet r → ℤ}

private theorem returning {b n : ℕ} {y : ℤ} {cell : Bool} (live : s (work 23) ≠ [])
    (back : RunsLE rewind (answerWord s w y) (tagged t cell) b)
    (step : RunsLE (k cell) t u n) :
    Segment k (answerWord s w y) u (b+n+3) := by
  refine dispatch_return (s := answerWord s w y) cell live ?_ back step
  intro he
  have bad := congrArg List.length he
  simp [answerWord,enc_length] at bad

def descentCost (w B r : ℕ) := B + 3*w+13 + r*(25*w+56)

theorem descent_segment (h : CallReady s w p) (live : s (work 23) ≠ [])
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (hp : ResumeTrace k w B m r D p s) {b n : ℕ} {cell : Bool}
    (ret : RunsLE rewind (answerWord s w (Exec.point r D m p).num) (tagged t cell) b)
    (step : RunsLE (k cell) t u n) :
    Segment k s u (descentCost w B r + b + n) := by
  induction r generalizing s b with
  | zero =>
    have one := oneWord_runs (W := pw) (W' := tmp) (A := total)
      (by decide) w h.width h.temp h.result
    have test := Layout.emptyCode_unary h.count
    simp only [decide_true] at test
    have body : RunsLE (nextCoordinate (tagCall false)) s (answerWord s w 1) (3*w+7+1) :=
      RunsLE.yes test (one.le le_rfl)
    simp only [Exec.point,Rat.num_one] at ret
    exact ((dispatch_down (k := k) live h.result body).trans (returning live ret step)).mono
      (by unfold descentCost; omega)
  | succ r ih =>
    let x := p (active (Alphabet r))
    let v := down s w p
    let y := (Exec.point (r+1) D m p).num
    have back := rewind_step h y ret
    have vl : v (work 23) ≠ [] := live
    have hx := range (active (Alphabet r))
    rw [ResumeTrace] at hp
    by_cases hz : x = 0
    · have eq : y = (Exec.point r (inactiveD D) m (fun i => p (.inl i))).num := by
        unfold y
        rw [Exec.point]
        simp [show p (active (Alphabet r)) = 0 from hz]
      rw [eq] at back
      have go := ih h.downReady vl (fun i => range (.inl i)) (hp.2 hz) back
      have body := next_step h (positive := tagCall false) hx.1 hx.2 (t := v) (n := 0) (by
        simp only [show p (active (Alphabet r)) = 0 from hz,lt_self_iff_false,↓reduceIte]
        exact Runs.nop.le le_rfl)
      refine ((dispatch_down (k := k) live h.result body).trans go).mono ?_
      unfold descentCost
      rw [Nat.succ_mul r (25*w+56)]
      omega
    have go : Segment k s (answerWord v w y) (21*w+44+B) := by
      by_cases hn : x < 0
      · have eq : y = 0 := by
          unfold y
          rw [Exec.point]
          simp [show ¬ 0 ≤ p (active (Alphabet r)) from not_le.mpr hn]
        rw [eq]
        have zrun := zeroWord_runs (W := pw) (W' := tmp) (A := total) (by decide)
          (w+1) (s := v) h.width h.temp
        rw [show v total = [] from h.result,List.append_nil,← enc_zero] at zrun
        have body := next_step h (positive := tagCall false) hx.1 hx.2
          (t := answerWord v w 0) (n := 3*w+5) (by
            rw [ite_eq_left (show p (active (Alphabet r)) < 0 from hn)]
            exact zrun.le (by omega))
        exact (dispatch_down (k := k) live h.result body).mono (by omega)
      have body := next_step h (positive := tagCall false) hx.1 hx.2
        (t := marked (tagged v false)) (n := 2) (by
          rw [ite_eq_right (show ¬ p (active (Alphabet r)) < 0 from hn),
            ite_eq_right (show p (active (Alphabet r)) ≠ 0 from hz)]
          exact tagCall_runs v false)
      exact ((dispatch_down (k := k) live h.result body).trans (hp.1 (show 0 < x by omega))).mono
        (by omega)
    refine (go.trans (returning vl back step)).mono ?_
    unfold descentCost
    rw [Nat.succ_mul r (25*w+56)]
    omega

theorem child_segment (h : CallReady s w p) (cell : Bool)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (hp : ResumeTrace k w B m r D p (marked (tagged s cell))) {n : ℕ}
    (step : RunsLE (k cell) (answerWord s w (Exec.point r D m p).num) u n) :
    Segment k (marked (tagged s cell)) u (descentCost w B r + 1 + n) := by
  let y := (Exec.point r D m p).num
  have ret : RunsLE rewind (answerWord (marked (tagged s cell)) w y)
      (tagged (answerWord s w y) cell) 1 := by
    apply RunsLE.exit
    have e : (answerWord (marked (tagged s cell)) w y)[work 22 ↦ s (work 22)] =
        tagged (answerWord s w y) cell := by
      funext i
      by_cases hi : i = work 22
      · subst i; rfl
      by_cases hj : i = work 23
      · subst i; rfl
      simp [answerWord,marked,tagged,Function.update_apply,hi,hj]
    simp only [dropRunCode,execute,show answerWord (marked (tagged s cell)) w y (work 22) =
      false :: s (work 22) from rfl,List.head?_cons,List.tail_cons,e]
  have hm : CallReady (marked (tagged s cell)) w p :=
    ⟨h.target,h.count,h.width,h.temp,h.scratch,h.left,h.out,h.saved,h.result⟩
  exact descent_segment hm (List.cons_ne_nil cell _) range hp ret step

end HasseCounting.Stack.SampleSweep
