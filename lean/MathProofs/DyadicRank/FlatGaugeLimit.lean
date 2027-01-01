import MathProofs.DyadicRank.FlatGaugeScan

/-! Bound the counter tape too. The unit list describes its
usable cells, the bit list their written prefix. These are two
views of one tape read together by a single head. At a carry the
write is delayed until the head returns with success. A failed
excursion returns to the origin with no writes. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge

def turn : List Unit → List Bool → Option (List Bool) × ℕ
  | [], _ => (none,1)
  | _ :: _, [] => (some [false],2)
  | _ :: _, true :: xs => (some (false :: xs),2)
  | _ :: a, false :: xs =>
    let r := turn a xs
    match r.1 with
    | none => (none,r.2+3)
    | some ys => (some (true :: ys),r.2+4)

theorem turn_ok (a : List Unit) (xs : List Bool) (h : (ripple xs).1.length ≤ a.length) :
    turn a xs = (some (ripple xs).1,(ripple xs).2) := by
  induction xs generalizing a with
  | nil =>
    cases a with
    | nil => simp [ripple] at h
    | cons => rfl
  | cons b xs ih =>
    cases a with
    | nil =>
      cases b <;> simp [ripple] at h
    | cons u a =>
      cases b
      · have ht : (ripple xs).1.length ≤ a.length := Nat.le_of_succ_le_succ h
        simp only [turn,ih a ht,ripple]
      · rfl

theorem turn_full (a : List Unit) (xs : List Bool) (hl : xs.length ≤ a.length)
    (h : a.length < (ripple xs).1.length) :
    turn a xs = (none,3*a.length+1) ∧ zeros xs = a.length := by
  induction xs generalizing a with
  | nil =>
    cases a with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp [ripple] at h
  | cons b xs ih =>
    cases a with
    | nil => simp at hl
    | cons u a =>
      cases b
      · obtain ⟨he,hz⟩ := ih a (Nat.le_of_succ_le_succ hl) (Nat.lt_of_succ_lt_succ h)
        simp only [turn,he,List.length_cons,zeros,hz]
        exact ⟨Prod.ext rfl (by dsimp only; omega),trivial⟩
      · exact (Nat.not_lt_of_ge hl h).elim

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
