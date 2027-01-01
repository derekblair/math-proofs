import MathProofs.DyadicRank.FlatBiasPrefix

/-! Once the prefix is known the deck, completion flag and every
non-column cost are independent of the port width. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Online (State)
variable {A B : ℕ} {front rest : List Op}

theorem drive_join (v : State) (xs ys : List Op) :
    (drive v (xs ++ ys)).1 = (drive (drive v xs).1 ys).1 := by
  induction xs generalizing v with
  | nil => rfl
  | cons op os ih => exact ih (edit v op).1.2

def afterFront (xs : List Op) := (drive (beginAt #[]) xs).1

theorem spills_after (ho : positive (front ++ rest)) (hs : Beyond B front rest) :
    spills B (afterFront front) [] rest := by
  have h := (spills_iff ho).mpr hs
  cases rest with
  | nil => trivial
  | cons op os =>
    rw [spills,drive_join] at h
    exact h

def exactFee (A : ℕ) (xs ys : List Op) :=
  (runTape xs).2 + rowsUsed (beginAt #[]) xs*A +
    (lastScans (afterFront xs) ys + lastRows (afterFront xs) ys*A)

theorem biased_exact (ha : B < 2^A) (ho : positive (front ++ rest))
    (hb : footprint front ≤ B) (hs : Beyond B front rest) :
    biasedRun A (bias A B) blank (front ++ rest) =
      ((ranAll rest,view (afterFront front)),exactFee A front rest) := by
  obtain ⟨hf,hr⟩ := positive_parts ho
  have he := (from_zero hf).1.trans_le hb
  have h : Valid (beginAt #[]) start := initial_valid #[]
  have hp := biased_prefix h (bias_eq ha) hf he rest
  have hz := biased_stop (history #[] hf).1 (bias_eq ha) he hr (spills_after ho hs)
  dsimp only at hp
  rw [hz] at hp
  exact hp

theorem exactFee_bound (ha : positive front) (A : ℕ) (rest : List Op) :
    exactFee A front rest ≤ cutPrice A front rest := by
  have h : Valid (beginAt #[]) start := initial_valid #[]
  have hr := rows_bound h ha A front.length (Nat.zero_add _).le
  obtain ⟨hv,hm,hc,_⟩ := history #[] ha
  have ht := last_bound hv A rest
  rw [(from_zero ha).1,hm,hc] at ht
  exact Nat.add_le_add (Nat.add_le_add (runTape_spec ha).2.2 hr) ht

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
