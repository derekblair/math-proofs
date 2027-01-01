import MathProofs.DyadicRank.FlatSpoolMove

/-! Rewrite the directory from the far end. A new cell
skips the old field read. The predicate Same includes every stale bit. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)

def recode (m u v : ℕ) (s : Strip) (i : ℕ) :=
  let x := if i < m then getWord u (i*u) s else (narrow u 0,0)
  let t := setWord v (i*v) (narrow v x.1.val) s
  (t.1,x.2+t.2)

theorem recode_spec (m u v : ℕ) (b : Bank) (i : ℕ) :
    Same b (recode m u v b.toList i) (rewriteCell m u v b i) := by
  by_cases hi : i < m
  · obtain ⟨he,hc⟩ := getWord_spec u (i*u) b
    obtain ⟨hr,hs,hp⟩ := setWord_spec v (i*v) (narrow v (Slab.fetch u (i*u) b).1.val) b
    simp only [recode,rewriteCell,ite_eq_left hi,he]
    exact ⟨hr,hs,add_cost hc hp⟩
  · simp only [recode,rewriteCell,ite_eq_right hi,Nat.zero_add]
    exact setWord_spec _ _ _ _

def widen (m u v : ℕ) (s : Strip) : ℕ → ℕ → Strip × ℕ
  | 0, _ => (s,0)
  | k+1, i =>
    let t := widen m u v s k (i+1)
    let f := recode m u v t.1 i
    (f.1,t.2+f.2)

theorem widen_spec (m u v : ℕ) (b : Bank) (k i : ℕ) :
    Same b (widen m u v b.toList k i) (spread m u v b k i) := by
  induction k generalizing i with
  | zero => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨he,hs,hc⟩ := ih (i+1)
    obtain ⟨hr,hl,hp⟩ := recode_spec m u v (spread m u v b k (i+1)).1 i
    rw [hs] at hp
    simp only [widen,spread,he]
    exact ⟨hr,hl.trans hs,add_cost hc hp⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
