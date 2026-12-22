import HasseActiveFrames

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- The loop counter is delimited so that a nested loop can use the same stack. -/
def slotLoop (body : Flow Reg) : Flow Reg :=
  .seq (put (work 21) false) <|
  .seq (copyAll (work 10) (work 21) (work 6)) <|
  .loop (dropRunCode (work 21)) <|
    .seq (peekRun (work 21) (work 7) (work 6)) (.seq saveSlots (.seq body restoreSlots))

def slotTime (M S c : ℕ) :=
  1 + (2*M+2 + (M*(2*M+3 + (c + 4*(M*(2*S+4)+M+2) + 4*(S+M) + M + 7)+1)+1))

def counter (s : Store Reg) (i : ℕ) (old : List Bool) :=
  s[work 21 ↦ unary i ++ false :: old]

theorem slotLoop_runs {M c : ℕ} (m : Fin M → ℕ) (hist old : List Bool)
    (v : ℕ → Store Reg) {body : Flow Reg}
    (child : ∀ i < M, ∀ k : Fin M, k.val = M-(i+1) →
      let frame := fun j => slotState (counter (v j) k.val old) M
        (List.ofFn (VertexCoverMoments.bump m k)) (ulist (List.ofFn m) ++ hist) 0
      RunsLE body (frame i) (frame (i+1)) c) :
    let state := fun j => slotState ((v j)[work 21 ↦ old]) M (List.ofFn m) hist 0
    RunsLE (slotLoop body) (state 0) (state M) (slotTime M (List.ofFn m).sum c) := by
  let xs := List.ofFn m
  let F := fun (s : Store Reg) i => slotState s M xs hist i
  let P := fun i => F (counter (v i) (M-i) old) 0
  let Q := fun i => F (counter (v i) (M-(i+1)) old) 0
  let S := fun j => F ((v j)[work 21 ↦ old]) 0
  have upd (s : Store Reg) (l : List Bool) :
      (F s 0)[work 21 ↦ l] = F (s[work 21 ↦ l]) 0 := by
    funext x
    by_cases h : x = work 21
    · subst x; rfl
    simp [F,slotState,Function.update_apply,h]
  have a := put_runs (work 21) false (S 0)
  let u := (S 0)[work 21 ↦ false :: old]
  have b := copyAll_runs (X := work 10) (Y := work 21) (T := work 6)
    (by decide) (by decide) (by decide) (s := u) rfl
  rw [show u (work 10) = unary M from rfl,show u (work 21) = false :: old from rfl,
    length_unary,show (unary M).reverse = unary M by simp [unary]] at b
  have start : u[work 21 ↦ unary M ++ false :: old] = P 0 := by
    simp only [u,S,Function.update_idem,upd,P,counter,Nat.sub_zero]
  rw [start] at b
  unfold slotLoop slotTime
  refine (a.le le_rfl).seq ((b.le le_rfl).seq (RunsLE.loop_of (T := S M) M P Q
    (2*M+3 + (c + 4*(M*(2*xs.sum+4)+M+2) + 4*(xs.sum+M) + M + 7)) ?_ ?_ ?_))
  · intro i hi
    have e : P i (work 21) = unary (M-i) ++ false :: old := rfl
    simp only [dropRunCode,execute,e,show M-i = M-(i+1)+1 by omega,unary_succ,
      List.cons_append,List.head?_cons,List.tail_cons]
    simp [P,Q,upd,counter]
  · intro i hi
    let k : Fin M := ⟨M-(i+1),by omega⟩
    have p := peekRun_runs (C := work 21) (X := work 7) (T := work 6)
      (by decide) (by decide) (by decide) (s := Q i) (a := k.val) (r := old) rfl rfl
    rw [show Q i (work 7) = List.nil from rfl,List.append_nil] at p
    have e : (Q i)[work 7 ↦ unary k.val] = F (counter (v i) k.val old) k.val := by
      funext x
      by_cases h : x = work 7
      · subst x; rfl
      simp [Q,F,slotState,Function.update_apply,h,k]
    rw [e] at p
    exact (p.le (show 2*k.val+3 ≤ 2*M+3 by omega)).seq
      (withSlot_runs _ _ m k hist (child i hi k rfl))
  · have e : P M (work 21) = false :: old := by
      change unary (M-M) ++ false :: old = _
      simp
    simp only [dropRunCode,execute,e,List.head?_cons,List.tail_cons]
    simp [P,upd,counter,S]
end HasseCounting.Stack.SampleSweep
