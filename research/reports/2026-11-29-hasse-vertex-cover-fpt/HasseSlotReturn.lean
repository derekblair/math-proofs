import HasseReturnInduction
import HasseSlotLoop

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- Suspend the slot traversal at a tagged call. When the delimiter is
reached, control passes to the offset continuation. -/
def dispatchSlot (finish : Flow Reg) : Flow Reg :=
  .test (dropRunCode (work 21))
    (.seq (peekRun (work 21) (work 7) (work 6)) (.seq saveSlots (tagCall true))) finish

def startSlots (finish : Flow Reg) : Flow Reg :=
  .seq (put (work 21) false)
    (.seq (copyAll (work 10) (work 21) (work 6)) (dispatchSlot finish))

def afterCell (finish : Flow Reg) : Flow Reg := .seq restoreSlots (dispatchSlot finish)

variable {M : ℕ} (s : Store Reg) (m : Fin M → ℕ) (hist old : List Bool)

def waitingSlot (i : ℕ) :=
  slotState (counter s i old) M (List.ofFn m) hist 0

def calledSlot (k : Fin M) :=
  slotState (counter s k.val old) M (List.ofFn (VertexCoverMoments.bump m k))
    (ulist (List.ofFn m) ++ hist) 0

private theorem setCounter (i : ℕ) (l : List Bool) :
    (waitingSlot s m hist old i)[work 21 ↦ l] =
      slotState (s[work 21 ↦ l]) M (List.ofFn m) hist 0 := by
  funext x
  by_cases h : x = work 21
  · subst x; rfl
  simp [waitingSlot,counter,slotState,Function.update_apply,h]

def issueCost (M S k : ℕ) :=
  2*k+3 + (3*(S+M)+3 + (2*(k*(2*S+3+1)+k+2)+k+2) + 2) + 1

/-- Include both pushes of the child tag and marker. The child clock
starts immediately after these two transitions. -/
def issueTicks (k : Fin M) := 2*k.val+3 + (saveTicks m k + 2) + 1

theorem dispatchSlot_more_exact (finish : Flow Reg) (k : Fin M) :
    Runs (dispatchSlot finish) (waitingSlot s m hist old (k.val+1))
      (marked (tagged (calledSlot s m hist old k) true))
      (issueTicks m k) := by
  let v := waitingSlot s m hist old k.val
  have test : execute (dropRunCode (work 21)) (waitingSlot s m hist old (k.val+1)) =
      (some true,v) := by
    change (some true, (waitingSlot s m hist old (k.val+1))[work 21 ↦ unary k.val ++ false :: old]) = _
    exact congrArg (fun q => (some true,q)) (setCounter s m hist old (k.val+1) _)
  have p := peekRun_runs (C := work 21) (X := work 7) (T := work 6)
    (by decide) (by decide) (by decide) (s := v) (a := k.val) (r := old) rfl rfl
  rw [show v (work 7) = List.nil from rfl,List.append_nil] at p
  have e : v[work 7 ↦ unary k.val] = slotState (counter s k.val old) M (List.ofFn m) hist k.val := by
    funext x
    by_cases h : x = work 7
    · subst x; rfl
    simp [v,waitingSlot,slotState,Function.update_apply,h]
  rw [e] at p
  exact Runs.yes test (p.seq
    ((saveSlots_exact (counter s k.val old) m k hist).seq
      (tagCall_exact (calledSlot s m hist old k) true)))

theorem dispatchSlot_more (finish : Flow Reg) (k : Fin M) :
    RunsLE (dispatchSlot finish) (waitingSlot s m hist old (k.val+1))
      (marked (tagged (calledSlot s m hist old k) true))
      (issueCost M (List.ofFn m).sum k.val) := by
  apply (dispatchSlot_more_exact s m hist old finish k).le
  have h := saveTicks_le m k
  dsimp only [issueTicks,issueCost] at h ⊢
  omega

variable {finish : Flow Reg} {u : Store Reg} {n : ℕ}

theorem dispatchSlot_done_exact
    (run : Runs finish (slotState (s[work 21 ↦ old]) M (List.ofFn m) hist 0) u n) :
    Runs (dispatchSlot finish) (waitingSlot s m hist old 0) u (n+1) := by
  refine Runs.no ?_ run
  change (some false, (waitingSlot s m hist old 0)[work 21 ↦ old]) = _
  rw [setCounter]

theorem dispatchSlot_done
    (run : RunsLE finish (slotState (s[work 21 ↦ old]) M (List.ofFn m) hist 0) u n) :
    RunsLE (dispatchSlot finish) (waitingSlot s m hist old 0) u (n+1) := by
  obtain ⟨b,le,h⟩ := run
  exact (dispatchSlot_done_exact s m hist old h).le (by omega)

theorem startSlots_exact (run : Runs (dispatchSlot finish) (waitingSlot s m hist old M) u n) :
    Runs (startSlots finish) (slotState (s[work 21 ↦ old]) M (List.ofFn m) hist 0)
      u (1+(2*M+2+n)) := by
  let v := slotState (s[work 21 ↦ old]) M (List.ofFn m) hist 0
  have a := put_runs (work 21) false v
  let t := v[work 21 ↦ false :: old]
  have b := copyAll_runs (X := work 10) (Y := work 21) (T := work 6)
    (by decide) (by decide) (by decide) (s := t) rfl
  rw [show t (work 10) = unary M from rfl,show t (work 21) = false :: old from rfl,
    length_unary,show (unary M).reverse = unary M by simp [unary]] at b
  have e : t[work 21 ↦ unary M ++ false :: old] = waitingSlot s m hist old M := by
    funext x
    by_cases h : x = work 21
    · subst x; rfl
    simp [t,v,waitingSlot,counter,slotState,Function.update_apply,h]
  rw [e] at b
  exact a.seq (b.seq run)

theorem startSlots_runs (run : RunsLE (dispatchSlot finish) (waitingSlot s m hist old M) u n) :
    RunsLE (startSlots finish) (slotState (s[work 21 ↦ old]) M (List.ofFn m) hist 0)
      u (1+(2*M+2+n)) := by
  obtain ⟨b,le,h⟩ := run
  exact (startSlots_exact s m hist old h).le (by omega)

theorem afterCell_runs (k : Fin M)
    (run : RunsLE (dispatchSlot finish) (waitingSlot s m hist old k.val) u n) :
    let S := (List.ofFn m).sum
    RunsLE (afterCell finish) (calledSlot s m hist old k) u
      (S+1+M+1 + 2*(M*(2*S+3+1)+M+2) + n) :=
  (restoreSlots_runs (counter s k.val old) m k hist).seq run

/-- The returned word belongs to the current block even after restoration. -/
theorem afterDeposit_exact (k : Fin M) (w : ℕ) (y : ℤ)
    (run : Runs (dispatchSlot finish) (waitingSlot (stored s true w y) m hist old k.val) u n) :
    Runs (afterCell finish) (stored (calledSlot s m hist old k) true w y) u
      (restoreTicks m + n) := by
  have eq : stored (calledSlot s m hist old k) true w y =
      calledSlot (stored s true w y) m hist old k := by
    funext x
    by_cases h : x = work 25
    · subst x; rfl
    simp [stored,recordStack,calledSlot,slotState,counter,Function.update_apply,h]
  rw [eq]
  exact (restoreSlots_exact (counter (stored s true w y) k.val old) m k hist).seq run

theorem afterDeposit_runs (k : Fin M) (w : ℕ) (y : ℤ)
    (run : RunsLE (dispatchSlot finish) (waitingSlot (stored s true w y) m hist old k.val) u n) :
    let S := (List.ofFn m).sum
    RunsLE (afterCell finish) (stored (calledSlot s m hist old k) true w y) u
      (S+1+M+1 + 2*(M*(2*S+3+1)+M+2) + n) := by
  obtain ⟨b,le,h⟩ := run
  apply (afterDeposit_exact s m hist old k w y h).le
  have := restoreTicks_le m
  omega

open CoMoMRecursiveEvaluator CoMoMActualStep

/-- One recursive call followed by the concrete restore-and-dispatch path.
The remaining segment starts after the next tag or offset transition. -/
theorem slotSegment {next : Bool → Flow Reg} (code : next true = afterCell finish)
    {r w B b : ℕ} {D : Fin M → Alphabet r → ℚ} {p : Alphabet r → ℤ}
    (k : Fin M) (ready : CallReady (calledSlot s m hist old k) w p)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (child : ResumeTrace (handlers next) w B (VertexCoverMoments.bump m k) r D p
      (marked (tagged (calledSlot s m hist old k) true)))
    (run : RunsLE (dispatchSlot finish)
      (waitingSlot (stored s true w (Exec.point r D (VertexCoverMoments.bump m k) p).num)
        m hist old k.val) u n)
    {t : Store Reg} (rest : Segment (handlers next) u t b) :
    let S := (List.ofFn m).sum
    Segment (handlers next) (marked (tagged (calledSlot s m hist old k) true)) t
      (descentCost w B r + 4*w+8 + (S+1+M+1 + 2*(M*(2*S+3+1)+M+2) + n + b)) := by
  have step := afterDeposit_runs s m hist old k w _ run
  rw [← code] at step
  exact stored_child true ready range child ⟨u,_,b,le_rfl,step,rest⟩

end HasseCounting.Stack.SampleSweep
