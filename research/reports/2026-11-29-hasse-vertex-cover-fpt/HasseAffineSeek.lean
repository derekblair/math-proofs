import HasseAffineLimit
import HasseAffineSuffix

/-! Travel by an exact number of original instructions or stop at
the first halt. There is no separate bound on the number of tiles. -/
namespace HasseCounting.Stack.Replay.Batch

variable {K L : Type} [DecidableEq K] {P : Program K L}
  {es : List (Edge K L)} {t : Store K} {s : State K L Tally}

def travel (P : Program K L) (eq : MatchPC L) (depth : ℕ) :
    ℕ → State K L Tally → State K L Tally
  | 0, s => s
  | _+1, ⟨none,v,a⟩ => ⟨none,v,a⟩
  | n+1, ⟨some l,v,a⟩ =>
    let r := stride P eq depth l v n
    travel P eq depth (n+1-r.result.2.2.ticks) (deposit a r.result)
termination_by n _ => n
decreasing_by exact (stride P eq depth l v n).decreases

theorem OnLog.travel (h : OnLog P es t s) (eq : MatchPC L) (depth budget : ℕ) :
    let u := Batch.travel P eq depth budget s
    OnLog P es t u ∧ u.acc.steps = min (s.acc.steps + budget) es.length := by
  induction budget using Nat.strong_induction_on generalizing s with
  | h budget ih =>
    cases budget with
    | zero =>
      rw [Batch.travel]
      exact ⟨h,(min_eq_left h.le).symm⟩
    | succ n =>
      obtain ⟨pc,v,a⟩ := s
      cases pc with
      | none =>
        have last : a.steps = es.length := h.halt_iff.mp rfl
        rw [Batch.travel]
        exact ⟨h,show a.steps = min (a.steps + (n+1)) es.length by omega⟩
      | some l =>
        let r := stride P eq depth l v n
        have next : OnLog P es t (Batch.deposit a r.result) :=
          h.deposit (r := r.result) r.path
        obtain ⟨ok,time⟩ := ih _ r.decreases (s := Batch.deposit a r.result) next
        rw [Batch.travel]
        refine ⟨ok,?_⟩
        change (Batch.travel P eq depth (n+1-r.result.2.2.ticks)
          (Batch.deposit a r.result)).acc.steps = min (a.steps+(n+1)) es.length
        rw [time,deposit_time,Nat.add_assoc,Nat.add_sub_of_le r.fits]

/-- The entire unconsumed path, with overlong requests clipped at halt. -/
theorem OnLog.after_travel (h : OnLog P es t s) (eq : MatchPC L) (depth budget : ℕ) :
    let u := Batch.travel P eq depth budget s
    es.drop u.acc.steps = es.drop (s.acc.steps + budget) := by
  dsimp only
  rw [(h.travel eq depth budget).2]
  rcases le_total (s.acc.steps + budget) es.length with le | le
  · rw [min_eq_left le]
  · rw [min_eq_right le,List.drop_eq_nil_of_le le_rfl,List.drop_eq_nil_of_le le]

end HasseCounting.Stack.Replay.Batch
