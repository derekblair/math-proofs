import MathProofs.DyadicRank.FlatSpoolWord

/-! Overlapping transfers run in the same order as in the
array editor. Each transfer uses two excursions, including a self-copy. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)

def copyBit (i j : ℕ) (s : Strip) :=
  let r := peek i s
  let t := poke r.1 j s
  (t.1,r.2+t.2)

theorem copyBit_spec (i j : ℕ) (b : Bank) :
    Same b (copyBit i j b.toList) (transfer i j b,2) := by
  obtain ⟨hr,hc⟩ := peek_spec i b
  obtain ⟨hw,hp⟩ := poke_spec (b[i]?.getD (narrow 1 0)) j b
  unfold copyBit transfer
  rw [hr]
  refine ⟨hw,Array.size_setIfInBounds,?_⟩
  exact (Nat.add_le_add hc hp).trans_eq (Nat.mul_two _).symm

def down (i j : ℕ) (s : Strip) : ℕ → Strip × ℕ
  | 0 => (s,0)
  | k+1 =>
    let t := down i j s k
    let u := copyBit (i+k) (j+k) t.1
    (u.1,t.2+u.2)

def up : ℕ → ℕ → Strip → ℕ → Strip × ℕ
  | _, _, s, 0 => (s,0)
  | i, j, s, k+1 =>
    let t := up (i+1) (j+1) s k
    let u := copyBit i j t.1
    (u.1,t.2+u.2)

theorem down_spec (i j : ℕ) (b : Bank) (k : ℕ) :
    Same b (down i j b.toList k) (left i j b k) := by
  induction k with
  | zero => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨he,hs,hc⟩ := ih
    obtain ⟨hw,hl,hp⟩ := copyBit_spec (i+k) (j+k) (left i j b k).1
    rw [hs] at hp
    simp only [down,left,he]
    exact ⟨hw,hl.trans hs,add_cost hc hp⟩

theorem up_spec (i j : ℕ) (b : Bank) (k : ℕ) :
    Same b (up i j b.toList k) (right i j b k) := by
  induction k generalizing i j with
  | zero => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨he,hs,hc⟩ := ih (i+1) (j+1)
    obtain ⟨hw,hl,hp⟩ := copyBit_spec i j (right (i+1) (j+1) b k).1
    rw [hs] at hp
    simp only [up,right,he]
    exact ⟨hw,hl.trans hs,add_cost hc hp⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
