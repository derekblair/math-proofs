import HassePairedCuts

/-! A complete index for one action word. Ranks count earlier hits,
so uniqueness applies even to two consecutive identical instructions. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness
open HasseVertexCoverFPT Replay.Batch
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def prior (xs : List ℕ) (z j : ℕ) := ((xs.take j).filter (· == z)).length

private theorem prior_succ (xs : List ℕ) (x z j : ℕ) :
    prior (x :: xs) z (j+1) = prior xs z j + if x = z then 1 else 0 := by
  unfold prior
  rw [List.take_succ_cons,List.filter_cons]
  by_cases h : x = z <;> simp [h]

theorem prior_lt {xs : List ℕ} {z j : ℕ} (hit : xs[j]? = some z) :
    prior xs z j < (xs.filter (· == z)).length := by
  induction xs generalizing j with
  | nil => simp at hit
  | cons x xs ih =>
    cases j with
    | zero =>
      have same : x = z := Option.some.inj hit
      rw [List.filter_cons,ite_eq_left (beq_iff_eq.mpr same),List.length_cons]
      exact Nat.succ_pos _
    | succ j =>
      rw [List.getElem?_cons_succ] at hit
      have lt := ih (j := j) hit
      rw [prior_succ]
      rw [List.filter_cons]
      by_cases h : x = z
      · rw [ite_eq_left h,ite_eq_left (beq_iff_eq.mpr h),List.length_cons]
        exact Nat.succ_lt_succ lt
      · have miss : ¬ (x == z) = true := fun e => h (beq_iff_eq.mp e)
        rw [ite_eq_right h,ite_eq_right miss,Nat.add_zero]
        exact lt

theorem prior_unique {xs : List ℕ} {z i j : ℕ} (a : xs[i]? = some z) (b : xs[j]? = some z)
    (same : prior xs z i = prior xs z j) : i = j := by
  induction xs generalizing i j with
  | nil => simp at a
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have eq : x = z := Option.some.inj a
        rw [prior_succ,ite_eq_left eq] at same
        change 0 = _ + 1 at same
        omega
    | succ i =>
      cases j with
      | zero =>
        have eq : x = z := Option.some.inj b
        rw [prior_succ,ite_eq_left eq] at same
        change _ + 1 = 0 at same
        omega
      | succ j =>
        rw [prior_succ,prior_succ] at same
        rw [List.getElem?_cons_succ] at a b
        exact congrArg Nat.succ (ih (i := i) (j := j) a b (Nat.add_right_cancel same))

/-- A position for each rank, plus the total number of hits, covers
every occurrence. No monotonicity assumption on the supplied positions. -/
theorem covers_hits {xs : List ℕ} {z n : ℕ} (positions : Fin n → ℕ)
    (total : (xs.filter (· == z)).length = n)
    (checked : ∀ i, xs[positions i]? = some z ∧ prior xs z (positions i) = i.val) (j : ℕ) :
    xs[j]? = some z ↔ ∃ i, positions i = j := by
  constructor
  · intro hit
    let i : Fin n := ⟨prior xs z j,(prior_lt hit).trans_eq total⟩
    exact ⟨i,prior_unique (checked i).1 hit (checked i).2⟩
  · rintro ⟨i,rfl⟩
    exact (checked i).1

namespace Checkpoint
variable {I : Input}

/-- The predicate is polled at tile boundaries. A missed occurrence
within a tile changes the prior count and fails the rank check. -/
def pause (p : Checkpoint I) (depth fuel : ℕ) (stop : Stop) : Checkpoint I :=
  ⟨walk pairedCode pairedMatch depth Tally.visit stop fuel p.state,
    p.valid.resume (walk_ok pairedCode pairedMatch depth Tally.visit stop fuel p.state)⟩

theorem hit_rank (p : Checkpoint I) (z : ℕ) (hit : (p.observe 1).2 = [z]) :
    (allCodes I)[p.state.acc.steps]? = some z ∧
      prior (allCodes I) z p.state.acc.steps = p.state.acc.hits z := by
  constructor
  · rw [← List.head?_drop]
    rw [(p.observe_spec 1).2] at hit
    cases h : (allCodes I).drop p.state.acc.steps with
    | nil => rw [h] at hit; cases hit
    | cons y ys =>
      rw [h] at hit
      change [y] = [z] at hit
      exact congrArg some (List.cons.inj hit).1
  · obtain ⟨pre,tail,_,split,time,_,counts⟩ := (show Counting I p.state from p.valid.counts)
    have take (xs ys : List ℕ) : (xs ++ ys).take xs.length = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [List.cons_append,List.length_cons,List.take_succ_cons,ih]
    rw [prior,split,time,take,counts]

/-- Checking each rank locally and the final tally suffices even if
the searches between observations used different batch lengths. -/
theorem complete_index {n : ℕ} (z : ℕ) (ps : Fin n → Checkpoint I) (last : Checkpoint I)
    (each : ∀ i, ((ps i).observe 1).2 = [z] ∧ (ps i).state.acc.hits z = i.val)
    (total : last.ending.1.acc.hits z = n) (j : ℕ) :
    (walkPaired I capture []).1.2.reverse[j]? = some z ↔
      ∃ i, (ps i).state.acc.steps = j := by
  rw [(capture_all I).1]
  have size := (last.ending_spec.2.2.2.1 z).symm.trans total
  refine covers_hits (fun i => (ps i).state.acc.steps) size ?_ j
  intro i
  obtain ⟨hit,rank⟩ := each i
  have found := (ps i).hit_rank z hit
  exact ⟨found.1,found.2.trans rank⟩

end Checkpoint
end HasseCounting.Stack.SampleSweep.Segment.Witness
