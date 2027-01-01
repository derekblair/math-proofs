import HasseEventJournal
import HasseAffineLimit

/-! A budget counts original transitions. Speculate on a group only if
depth is positive. When a band might contain a match, discard the entire
proposal and issue just the current instruction on the original stacks. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K]

def monitor (P : Program K L) (eq : MatchPC L) (depth : ℕ) (keep : ℕ → Bool) :
    ℕ → State K L Tally → Events → State K L Tally × Events
  | 0, s, rev => (s,rev)
  | _+1, ⟨none,v,a⟩, rev => (⟨none,v,a⟩,rev)
  | n+1, ⟨some l,v,a⟩, rev =>
    let r := stride P eq depth l v n
    if depth ≠ 0 ∧ r.result.2.2.quiet keep = true then
      monitor P eq depth keep (n+1-r.result.2.2.ticks) (deposit a r.result) rev
    else
      let x := expose P l v
      monitor P eq depth keep n (x.commit a) (remember keep a.steps x rev)
termination_by n _ _ => n
decreasing_by
  · exact (stride P eq depth l v n).decreases
  · exact Nat.lt_succ_self _

variable {P : Program K L} {es : List (Edge K L)} {t : Store K}
  {keep : ℕ → Bool} {s : State K L Tally} {rev : Events}

theorem Tracks.monitor (h : Tracks P es t keep s rev) (eq : MatchPC L)
    (depth budget : ℕ) :
    let u := Batch.monitor P eq depth keep budget s rev
    Tracks P es t keep u.1 u.2 ∧ u.1.acc.steps = min (s.acc.steps+budget) es.length := by
  induction budget using Nat.strong_induction_on generalizing s rev with
  | h budget ih =>
    cases budget with
    | zero =>
      rw [Batch.monitor]
      exact ⟨h,(min_eq_left h.path.le).symm⟩
    | succ n =>
      obtain ⟨pc,v,a⟩ := s
      cases pc with
      | none =>
        have last : a.steps = es.length := h.path.halt_iff.mp rfl
        rw [Batch.monitor]
        exact ⟨h,show a.steps = min (a.steps+(n+1)) es.length by omega⟩
      | some l =>
        let r := stride P eq depth l v n
        rw [Batch.monitor]
        by_cases ok : depth ≠ 0 ∧ r.result.2.2.quiet keep = true
        · rw [ite_eq_left ok]
          have next := h.skip (r := r.result) r.path ok.2
          obtain ⟨valid,time⟩ := ih _ r.decreases next
          rw [deposit_time,Nat.add_assoc,Nat.add_sub_of_le r.fits] at time
          exact ⟨valid,time⟩
        · rw [ite_eq_right ok]
          obtain ⟨valid,time⟩ := ih n (Nat.lt_succ_self n) h.one
          rw [Shot.time,show a.steps+1+n = a.steps+(n+1) by omega] at time
          exact ⟨valid,time⟩

end HasseCounting.Stack.Replay.Batch
