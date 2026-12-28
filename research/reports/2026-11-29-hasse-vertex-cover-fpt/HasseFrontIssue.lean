import HasseFrontStep
import HasseAffineIssue

/-! The packed handler computes the paths and stack writes. Get the
next label from the compiled machine itself, using just the initial
bits exposed by the path. Never expand the untouched tape suffixes. -/
namespace HasseCounting.Stack.Replay.Batch
variable {K L : Type} [DecidableEq K]

def stepExit (P : Program K L) (l : L) (r : Exit K L) : Exit K L :=
  ((frontStep P l r.2.2).l,r.2)

def compiledIssue (P : Program K L) (l : L) (m : ℕ) (n : Span) (v : File K) :=
  (issue m n (P l) v).map (stepExit P l)

theorem compiledIssue_eq (P : Program K L) (l : L) (m : ℕ) (n : Span) (v : File K)
    (pos : 0 < n.val 0) : compiledIssue P l m n v = issue m n (P l) v := by
  unfold compiledIssue
  cases h : issue m n (P l) v with
  | none => rfl
  | some r =>
    obtain ⟨j,w,ds⟩ := r
    have frames := issue_frames (Nat.zero_le m) pos (P l) h
    have size : 0 < n.size 0 := by unfold Span.size; omega
    have step := frames.compiled (P := P) (l := l) size
    change some ((frontStep P l ds).l,w,ds) = some (j,w,ds)
    rw [step.1]

theorem issue_columns {P : Program K L} {l : L} {m i : ℕ} {n : Span}
    {s t : File K} {pc : Option L} {ds : Path K} (pos : n.positive m = true)
    (ok : compiledIssue P l m n s = some (pc,t,ds)) (le : i ≤ m) :
    let r := frontStep P l ds
    r.l = pc ∧ Actions.actions (P l) (front ds) = ds ∧
    ∃ row : ℕ → Store K, row 0 = memory s i ∧ row (n.size i) = memory t i ∧
      ∀ j < n.size i,
        SplitAt (row j) (front ds) (suffixes (row j) ds) ∧
        SplitAt (row (j+1)) r.stk (suffixes (row j) ds) ∧
        Turing.TM2.step (fun a => compile (P a)) (cfg (some l) (row j)) =
          some (cfg pc (row (j+1))) := by
  rw [compiledIssue_eq P l m n s (Span.pos pos (Nat.zero_le m))] at ok
  have atRow := Span.pos pos le
  have frames := issue_frames le atRow (P l) ok
  exact frames.compiled (P := P) (l := l) (by unfold Span.size; omega)

end HasseCounting.Stack.Replay.Batch
