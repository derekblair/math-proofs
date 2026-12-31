import HasseFrozenCycle
import HasseAffineSeek

/-! A flat proposal from the interpreter uses the capacity of a
concrete input, hence has zero slope. This need not hold for an
arbitrary submission whose first row happens to have the right size. -/
namespace HasseCounting.Stack.Replay.Batch.Frozen

variable {K L : Type} [DecidableEq K] {P : Program K L} {eq : MatchPC L}
  {e : K} {v : File K} {l : L}

private theorem choose (xs : List Span) (a : Span) (ha : a.slope = 0)
    (all : ∀ x ∈ xs, x.slope = 0) :
    (xs.foldl (fun x y => if y.base < x.base then y else x) a).slope = 0 := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    · split
      · exact all _ List.mem_cons_self
      · exact ha
    · exact fun y hy => all _ (List.mem_cons_of_mem x hy)

private theorem capacity_fixed (h : Good True 0 e v) (ds : Path K) :
    (capacity v ds).slope = 0 := by
  let pick := fun (d : K × Fin 5) =>
    if d.2.val < 3 then (read d.1 v).head?.map Prod.snd else none
  have all (x : Span) (mem : x ∈ ds.filterMap pick) : x.slope = 0 := by
    obtain ⟨d,_,hit⟩ := List.mem_filterMap.mp mem
    have runs := tape h d.1
    unfold pick at hit
    split at hit
    · cases head : read d.1 v with
      | nil => rw [head] at hit; contradiction
      | cons a t =>
        rw [head] at runs hit
        change some a.2 = some x at hit
        cases hit
        exact (runs.1 _ List.mem_cons_self).2 trivial
    · contradiction
  have shape0 : capacity v ds = match ds.filterMap pick with
    | [] => Span.one
    | a :: rest => rest.foldl (fun x y => if y.base < x.base then y else x) a := rfl
  rw [shape0]
  cases shape : ds.filterMap pick with
  | nil => rfl
  | cons a rest =>
    rw [shape] at all
    exact choose rest a (all _ List.mem_cons_self)
      (fun y hy => all _ (List.mem_cons_of_mem _ hy))

private theorem repeated {n : Span} {r : Chunk K L} (h : Good True 0 e v)
    (fixed : n.slope = 0) (ok : many P eq 0 l v n = some r) : Good True 0 e r.2.1 := by
  unfold many at ok
  split at ok
  · rename_i pos
    have hn : valid True 0 n := ⟨Span.pos pos le_rfl,fun _ => fixed⟩
    rw [compiledIssue_eq P l 0 n v hn.1] at ok
    cases hit : issue 0 n (P l) v with
    | none => rw [hit] at ok; contradiction
    | some x =>
      obtain ⟨j,t,ds⟩ := x
      rw [hit] at ok
      dsimp only at ok
      split at ok
      · cases ok; exact issued le_rfl hn (P l) h hit
      · contradiction
  · contradiction

private theorem flat {r : Chunk K L} (h : Good True 0 e v)
    (ok : band P eq 0 l v = some r) : Good True 0 e r.2.1 := by
  have one : valid True 0 Span.one := ⟨by decide,fun _ => rfl⟩
  rw [band,compiledIssue_eq P l 0 Span.one v one.1] at ok
  cases hit : issue 0 Span.one (P l) v with
  | none => rw [hit] at ok; contradiction
  | some x =>
    obtain ⟨j,t,ds⟩ := x
    have first := issued le_rfl one (P l) h hit
    rw [hit] at ok
    dsimp only at ok
    split at ok
    · cases pass : many P eq 0 l v (capacity v ds) with
      | none => rw [pass] at ok; cases ok; exact first
      | some y =>
        rw [pass] at ok
        cases ok
        exact repeated h (capacity_fixed h ds) pass
    · cases ok; exact first

private theorem jumped {r : Jump K L} {fuel : ℕ} (h : Good True 0 e v)
    (ok : jump P eq fuel l v = some r) : Good True 0 e r.2.1 := by
  unfold jump at ok
  cases hit : band P eq 0 l v with
  | none => rw [hit] at ok; contradiction
  | some x =>
    obtain ⟨j,t,b⟩ := x
    have first := flat h hit
    rw [hit] at ok
    dsimp only at ok
    split at ok
    · cases pass : trial P eq (rowDepth fuel b.2) l v (allowance (P l) v) with
      | none => rw [pass] at ok; cases ok; exact first
      | some y =>
        obtain ⟨u,d⟩ := y
        rw [pass] at ok
        cases ok
        exact trial_good h pass
    · cases ok; exact first

private theorem advanced (P : Program K L) (eq : MatchPC L) (depth : ℕ)
    (l : L) (h : Good True 0 e v) : Good True 0 e (advance P eq depth l v).2.1 := by
  unfold advance
  cases hit : jump P eq depth l v with
  | none => exact single_good P l h
  | some x =>
    dsimp only
    split
    · exact jumped h hit
    · exact single_good P l h

theorem stride_good (P : Program K L) (eq : MatchPC L) (depth : ℕ)
    (l : L) (n : ℕ) (h : Good True 0 e v) :
    Good True 0 e (stride P eq depth l v n).result.2.1 :=
  stride_cases P eq depth l v n (Good True 0 e) (advanced P eq depth l h)
    (fun _ _ ok => trial_good h ok)
    (fun _ ok => repeated (n := ⟨(n : ℤ)+1,0⟩) h rfl ok) (single_good P l h)

theorem travel_good {s : State K L Tally} (P : Program K L) (eq : MatchPC L)
    (depth budget : ℕ) (h : Good True 0 e s.stacks) :
    Good True 0 e (travel P eq depth budget s).stacks := by
  induction budget using Nat.strong_induction_on generalizing s with
  | h budget ih =>
    cases budget with
    | zero => rw [travel]; exact h
    | succ n =>
      obtain ⟨pc,w,a⟩ := s
      cases pc with
      | none => rw [travel]; exact h
      | some j =>
        let r := stride P eq depth j w n
        rw [travel]
        exact ih _ r.decreases (s := deposit a r.result) (stride_good P eq depth j n h)

end HasseCounting.Stack.Replay.Batch.Frozen
