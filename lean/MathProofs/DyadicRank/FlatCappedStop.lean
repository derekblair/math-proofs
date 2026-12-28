import MathProofs.DyadicRank.FlatCappedReject

/-! The rejected suffix leaves the last successful state unchanged.
For an empty suffix even the surveys disappear. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Online (State)
variable {A B : ℕ} {a : Deck} {v : State} {t : Demand} {op : Op} {rest : List Op}

def stopPrice (A F m c : ℕ) : List Op → ℕ
  | [] => 0
  | _::_ => rejectPrice A F m c

theorem run_rejection (hf : (preflight A a op).1.1 = false) (ops : List Op) :
    finiteRun A a (op::ops) = preflight A a op := by
  rw [finiteRun]
  generalize preflight A a op = z at hf ⊢
  obtain ⟨⟨s,b⟩,k⟩ := z
  change s = false at hf
  subst s
  rfl

theorem stopped_run (h : Valid v t) (hb : v.data.size ≤ B) (ha : B+1 = 2^A)
    (hs : Stopped A (view v) rest) :
    let u := finiteRun A (view v) rest
    u.1.2 = view v ∧ (u.1.1 = true ↔ rest = []) ∧
      u.2 ≤ stopPrice A v.data.size v.slots v.bits rest := by
  cases rest with
  | nil => exact ⟨rfl,iff_of_true rfl rfl,le_rfl⟩
  | cons op os =>
    change (preflight A (view v) op).1.1 = false at hs
    obtain ⟨he,hp⟩ := preflight_refused h hb ha op hs
    rw [run_rejection hs os]
    exact ⟨he,iff_of_false (by rw [hs]; decide) (fun e => by cases e),hp⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
