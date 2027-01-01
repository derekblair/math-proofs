import MathProofs.DyadicRank.FlatBiasBoundary

/-! Count rows of full adders by running the fee formula at width
one. The count depends only on the proposed handle counts. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Online (State)
variable {v : State} {t : Demand} {ops : List Op}

theorem guard_linear (v : State) (op : Op) (A : ℕ) :
    (guarded A v op).2 = (guarded 1 v op).2*A := by
  cases op with
  | drop i => exact (Nat.zero_mul A).symm
  | put w x =>
    simp only [guarded,reserve_eq,reserveFee]
    ring

def rowsUsed : State → List Op → ℕ
  | _, [] => 0
  | v, op::os => (guarded 1 v op).2 + rowsUsed (edit v op).1.2 os

theorem rows_bound (h : Valid v t) (ho : positive ops) (A M : ℕ)
    (hm : v.slots+ops.length ≤ M) :
    rowsUsed v ops*A ≤ ops.length*reserveFee A 0 M 0 := by
  induction ops generalizing v t with
  | nil => simp [rowsUsed]
  | cons op os ih =>
    obtain ⟨hx,hy,_⟩ := Online.split_step (t := t) ho
    obtain ⟨_,e,_⟩ := h.edit_spec op hx
    have hj := h.next_slots op
    rw [List.length_cons] at hm
    rw [rowsUsed,Nat.add_mul,← guard_linear,List.length_cons,Nat.succ_mul,Nat.add_comm
      (os.length*reserveFee A 0 M 0)]
    exact Nat.add_le_add (guarded_columns h op A M (by omega)) (ih e hy (by omega))

def lastRows (v : State) : List Op → ℕ
  | [] => 0
  | op::_ => (guarded 1 v op).2

def lastScans (v : State) : List Op → ℕ
  | [] => 0
  | _::_ => scans (view v)

theorem last_bound (h : Valid v t) (A : ℕ) (rest : List Op) :
    lastScans v rest + lastRows v rest*A ≤ stopPrice A v.data.size v.slots v.bits rest := by
  cases rest with
  | nil => simp [lastScans,lastRows,stopPrice]
  | cons op os =>
    rw [lastScans,lastRows,← guard_linear]
    exact Nat.add_le_add (scans_live h) (guarded_columns h op A _ le_rfl)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
