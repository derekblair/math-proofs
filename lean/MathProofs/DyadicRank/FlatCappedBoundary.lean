import MathProofs.DyadicRank.FlatCappedFirst

/-! The boundary can also be located from lengths alone. The
second inequality tests just the next command, if one exists. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
variable {A B : ℕ} {front rest : List Op}

def Beyond (B : ℕ) (front : List Op) : List Op → Prop
  | [] => True
  | op::_ => B < footprint (front ++ [op])

theorem positive_join (hf : positive front) (hr : positive rest) :
    positive (front ++ rest) := by
  induction front with
  | nil => exact hr
  | cons op ops ih =>
    cases op with
    | drop => exact ih hf
    | put w x => exact ⟨hf.1,ih hf.2⟩

theorem run_fits (hf : positive front) (ha : B+1 = 2^A) :
    (finiteRun A blank front).1.1 = true ↔ footprint front ≤ B := by
  have h : Valid (beginAt #[]) start := initial_valid #[]
  obtain ⟨_,_,he,_⟩ := finiteRun_spec h hf (Nat.zero_le _) ha front.length (Nat.zero_add _).le
  rw [(from_zero hf).1] at he
  exact he

theorem singleton_run (A : ℕ) (a : Deck) (op : Op) :
    finiteRun A a [op] = preflight A a op := by
  rw [finiteRun]
  generalize preflight A a op = z
  obtain ⟨⟨s,b⟩,k⟩ := z
  cases s <;> rfl

theorem cut_iff (ho : positive (front ++ rest)) (ha : B+1 = 2^A) :
    Cut A blank front rest ↔ footprint front ≤ B ∧ Beyond B front rest := by
  obtain ⟨hf,hr⟩ := positive_parts ho
  have hu := run_fits hf ha
  cases rest with
  | nil => exact and_congr hu Iff.rfl
  | cons op os =>
    have hx := (Online.split_step (t := start) hr).1
    have hs (h : (finiteRun A blank front).1.1 = true) :
        Stopped A (finiteRun A blank front).1.2 (op::os) ↔ Beyond B front (op::os) := by
      have he := run_fits (positive_join hf hx) ha
      rw [run_append h [op]] at he
      change (finiteRun A (finiteRun A blank front).1.2 [op]).1.1 = true ↔ _ at he
      rw [singleton_run] at he
      rw [Stopped,Beyond,← not_le,← he]
      cases (preflight A (finiteRun A blank front).1.2 op).1.1 <;> decide
    exact ⟨fun h => ⟨hu.mp h.1,(hs h.1).mp h.2⟩,
      fun h => ⟨hu.mpr h.1,(hs (hu.mpr h.1)).mpr h.2⟩⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
