import MathProofs.DyadicRank.FlatBiasColumns

/-! Separate the successful run from its arbitrary continuation.
The prefix charge is exact, including carry columns on each put. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Online (State)
variable {A B k : ℕ} {v : State} {t : Demand} {front rest : List Op}

theorem biased_prefix (h : Valid v t) (ha : k+B+1 = 2^A) (hf : positive front)
    (hb : (drive v front).1.data.size ≤ B) (rest : List Op) :
    let z := biasedRun A k (view (drive v front).1) rest
    biasedRun A k (view v) (front ++ rest) =
      (z.1,(execute (view v) front).2 + rowsUsed v front*A + z.2) := by
  induction front generalizing v t with
  | nil => simp only [List.nil_append,drive,execute,rowsUsed,Nat.zero_mul,Nat.zero_add]
  | cons op os ih =>
    obtain ⟨hx,hy,_⟩ := Online.split_step (t := t) hf
    obtain ⟨_,e,_,_,f,_⟩ := h.edit_spec op hx
    obtain ⟨_,_,_,g,_⟩ := e.run hy
    have hs : (edit v op).1.2.data.size ≤ B :=
      (le_max_left _ _).trans (g.size.symm.trans_le hb)
    have hu : v.data.size ≤ B := (le_max_left _ _).trans (f.size.symm.trans_le hs)
    have he := biased_action h hu hx hs
    have hi := ih e hy hb
    simp only [List.cons_append,biasedRun,biased_step h hu ha hx,ite_eq_left hs,he,hi,
      execute,drive,rowsUsed,Nat.add_mul,← guard_linear v op A]
    congr 1
    omega

def ranAll : List Op → Bool
  | [] => true
  | _::_ => false

theorem ranAll_iff (os : List Op) : ranAll os = true ↔ os = [] := by
  cases os <;> simp [ranAll]

theorem biased_stop (h : Valid v t) (ha : k+B+1 = 2^A) (hb : v.data.size ≤ B)
    (hr : positive rest) (hs : spills B v [] rest) :
    biasedRun A k (view v) rest =
      ((ranAll rest,view v),lastScans v rest + lastRows v rest*A) := by
  cases rest with
  | nil => simp [biasedRun,lastScans,lastRows,ranAll]
  | cons op os =>
    have hx := (Online.split_step (t := t) hr).1
    have hz : ¬(edit v op).1.2.data.size ≤ B := Nat.not_le_of_lt hs
    simp only [biasedRun,biased_step h hb ha hx,ite_eq_right hz,lastScans,lastRows,← guard_linear,ranAll]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
