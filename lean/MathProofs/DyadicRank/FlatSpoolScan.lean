import MathProofs.DyadicRank.FlatSpoolWord

/-! Count the work of the two scans separately. As in the
flat editor a vacancy stops the first scan but not the tally. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Cache.Slots.Deferred (cursorWidth)

def field (c : ℕ) (s : Strip) (i : ℕ) :=
  getWord (cursorWidth c) (0+i*cursorWidth c) s

def total (c : ℕ) (s : Strip) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let t := total c s j
    let r := field c s j
    (t.1+r.1.val,t.2+r.2)

def vacancy (c : ℕ) (s : Strip) : ℕ → ℕ → ℕ × ℕ
  | 0, j => (j,0)
  | k+1, j =>
    let r := field c s j
    if r.1.val = 0 then (j,r.2) else
      let t := vacancy c s k (j+1)
      (t.1,t.2+r.2)

theorem field_spec (c : ℕ) (b : Bank) (i : ℕ) :
    (field c b.toList i).1 = (cell 0 c b i).1 ∧
      (field c b.toList i).2 ≤ price b.size*(cell 0 c b i).2 :=
  getWord_spec _ _ _

theorem total_spec (c : ℕ) (b : Bank) (i : ℕ) :
    (total c b.toList i).1 = (tally 0 c b i).1 ∧
      (total c b.toList i).2 ≤ price b.size*(tally 0 c b i).2 := by
  induction i with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨he,hp⟩ := field_spec c b i
    simp only [total,tally,ih.1,he]
    exact ⟨trivial,add_cost ih.2 hp⟩

theorem vacancy_spec (c : ℕ) (b : Bank) (k i : ℕ) :
    (vacancy c b.toList k i).1 = (findGap 0 c b k i).1 ∧
      (vacancy c b.toList k i).2 ≤ price b.size*(findGap 0 c b k i).2 := by
  induction k generalizing i with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨he,hp⟩ := field_spec c b i
    obtain ⟨hx,hc⟩ := ih (i+1)
    by_cases hz : (cell 0 c b i).1.val = 0
    · simp only [vacancy,findGap,he,ite_eq_left hz]
      exact ⟨trivial,hp⟩
    · simp only [vacancy,findGap,he,ite_eq_right hz,hx]
      exact ⟨trivial,add_cost hc hp⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
