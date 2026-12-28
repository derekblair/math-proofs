import MathProofs.DyadicRank.FlatBill

/-! Include the initial writes and a complete history on the
shared bank. Reservation failure costs no probes. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank)
variable {m c A : ℕ} {a : Pool m c} {b : Bank}

theorem probes_le (h : a.Fits) (ops : List Op) :
    probes a ops ≤ ops.length*editLimit m c := by
  induction ops generalizing a with
  | nil => simp [probes]
  | cons op ops ih =>
    have hs := ih (step_spec h op).1
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    cases op with
    | put w x =>
      rw [probes]
      exact Nat.add_le_add (insert_le h x) hs
    | drop i =>
      rw [probes]
      exact Nat.add_le_add (retire_le h i) hs

theorem launch_le (hb : b.size+1 = 2^A) (k m c : ℕ) (ops : List Op) :
    (launch A k m c b ops).2.1 ≤ m*cursorWidth c+c+ops.length*editLimit m c := by
  by_cases hs : stop k m c < 2^A
  · rw [(launch_spec hb hs ops).2.2]
    exact Nat.add_le_add_left (probes_le (boot_spec m c).1 ops) _
  · have he := init_reject b (le_of_not_gt hs)
    simp [launch,prepare_eq,he]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
