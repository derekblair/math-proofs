import MathProofs.DyadicRank.FlatBiasGuard

/-! A second head stores the bitwise complement of the number
of cells visited, low bit first. The blank after its digits is
distinct from both bits. A carry flips the current digit, moves
right and comes back. At a blank it appends a single zero. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
open Cache.Slots.Deferred (cursorWidth)

def ripple : List Bool → List Bool × ℕ
  | [] => ([false],2)
  | true :: xs => (false :: xs,2)
  | false :: xs =>
    let r := ripple xs
    (true :: r.1,r.2+4)

def amount : List Bool → ℕ
  | [] => 0
  | true :: xs => 2*amount xs
  | false :: xs => 2*amount xs+1

def code : List Bool → ℕ
  | [] => 0
  | true :: xs => 2*code xs+1
  | false :: xs => 2*code xs

def zeros : List Bool → ℕ
  | [] => 0
  | true :: xs => zeros xs
  | false :: xs => zeros xs+1

theorem complement (xs : List Bool) : code xs + amount xs + 1 = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp only [amount,code,List.length_cons,pow_succ] <;> omega

theorem ripple_eq (xs : List Bool) :
    amount (ripple xs).1 = amount xs+1 ∧
      (ripple xs).2 + 4*zeros (ripple xs).1 = 6 + 4*zeros xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    cases b
    · simp only [ripple,amount,zeros]
      omega
    · simp only [ripple,amount,zeros,true_and]
      omega

/-- No high padding. The empty counter represents zero. -/
def Short (xs : List Bool) := 2^xs.length ≤ 2*amount xs + 1

theorem ripple_short {xs : List Bool} (h : Short xs) :
    2^(ripple xs).1.length ≤ 2*amount (ripple xs).1 := by
  induction xs with
  | nil => exact (by decide : 2^1 ≤ 2*1)
  | cons b xs ih =>
    cases b
    · have ht : Short xs := by
        simp only [Short,List.length_cons,pow_succ,amount] at h ⊢
        omega
      have hu := ih ht
      simp only [ripple,List.length_cons,pow_succ,amount]
      omega
    · simp only [Short,ripple,List.length_cons,amount] at h ⊢
      omega

theorem Short.width {xs : List Bool} (h : Short xs) : xs.length = cursorWidth (amount xs) := by
  have he := complement xs
  have hb : amount xs + 1 ≤ 2^xs.length := by omega
  refine Nat.le_antisymm ?_ (Nat.clog_le_of_le_pow hb)
  by_contra hn
  have hl : cursorWidth (amount xs) + 1 ≤ xs.length := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  rw [pow_succ] at hp
  have hv := Packed.vertex_fit (amount xs)
  unfold Short at h
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge
