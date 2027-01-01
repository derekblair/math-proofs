import MathProofs.DyadicRank.StoredArchiveEntry

/-! Materialize values and sum the actual bit probes in a single pass.
The source may use a variable number of probes at each position. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
namespace Retained

def collect (f : ℕ → ℕ × ℕ) : ℕ → Array ℕ × ℕ
  | 0 => (#[],0)
  | k+1 =>
    let u := collect f k
    let z := f k
    (u.1.push z.1,u.2+z.2)

variable {m i fee : ℕ} {f : ℕ → ℕ × ℕ}

theorem size (f : ℕ → ℕ × ℕ) (m : ℕ) : (collect f m).1.size = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [collect,Array.size_push,ih]

theorem get (f : ℕ → ℕ × ℕ) (hi : i < m) : cell (collect f m).1 i = (f i).1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [collect]
    by_cases h : i < m
    · have hu : i < (collect f m).1.size := by rwa [size]
      simpa only [cell,Array.getElem?_eq_getElem hu,Array.getElem?_push,
        ite_eq_left hu,Option.getD_some] using ih h
    · have e : i = m := by omega
      subst i
      simp [cell,Array.getElem?_push,size]

theorem probes (h : ∀ i < m, (f i).2 ≤ fee) : (collect f m).2 ≤ m*fee := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [collect,Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h m (Nat.lt_succ_self m))

end Retained
end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
