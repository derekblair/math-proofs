import MathProofs.DyadicRank.ElasticTrace
import MathProofs.DyadicRank.PageImage

/-! A finite directory for changing graph orders. Only the directory
key determines how to interpret the slot count and bit array. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
variable {n m : ℕ}

abbrev Directory := List (ℕ × ℕ × Slab.Bank)

def lookup (n : ℕ) : Directory → Store (pageWidth n)
  | [] => empty _
  | (k,c,b) :: d => if k = n then ⟨c,b⟩ else lookup n d

def omitKey (n : ℕ) (d : Directory) := d.filter fun x => x.1 != n

def save (d : Directory) (n : ℕ) (s : Store (pageWidth n)) : Directory :=
  let tail := omitKey n d
  if s.count = 0 ∧ s.bits = #[] then tail else (n,s.count,s.bits) :: tail

theorem lookup_omit (n m : ℕ) (d : Directory) :
    lookup m (omitKey n d) = if n = m then empty _ else lookup m d := by
  induction d with
  | nil => simp [omitKey,lookup]
  | cons x d ih =>
    obtain ⟨k,c,b⟩ := x
    by_cases hk : k = n
    · subst k
      by_cases hm : n = m <;> simpa [omitKey,lookup,hm] using ih
    · have he : omitKey n ((k,c,b)::d) = (k,c,b)::omitKey n d := by simp [omitKey,hk]
      rw [he,lookup,lookup,ih]
      by_cases hm : n = m
      · subst m
        simp [hk]
      · simp [hm]

theorem lookup_save (d : Directory) (n : ℕ) (s : Store (pageWidth n)) :
    lookup n (save d n s) = s := by
  cases s with
  | mk c b =>
    by_cases h : c = 0 ∧ b = #[]
    · obtain ⟨rfl,rfl⟩ := h
      simp [save,lookup_omit,empty]
    · dsimp only [save]
      rw [ite_eq_right h,lookup,ite_eq_left rfl]

theorem lookup_other (d : Directory) (h : n ≠ m) (s : Store (pageWidth n)) :
    lookup m (save d n s) = lookup m d := by
  have ht : lookup m (omitKey n d) = lookup m d := by rw [lookup_omit,ite_eq_right h]
  dsimp only [save]
  split
  · exact ht
  · rw [lookup,ite_eq_right h,ht]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
