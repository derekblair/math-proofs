import MathProofs.DyadicRank.FlatSpoolGrow

/-! The tape returns to the origin after every bit. A local
simulation carries the exact unchanged length and an upper bound on
symbol operations and moves in terms of the array's probe count. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Radix.PrimeTape (concatWord splitWord)

structure Same (b : Bank) (t : Strip × ℕ) (u : Bank × ℕ) : Prop where
  bits : t.1 = u.1.toList
  size : u.1.size = b.size
  cost : t.2 ≤ price b.size*u.2

theorem add_cost {q x y a b : ℕ} (h : x ≤ q*a) (g : y ≤ q*b) :
    x+y ≤ q*(a+b) := (Nat.add_le_add h g).trans_eq (Nat.mul_add _ _ _).symm

def getWord : (w : ℕ) → ℕ → Strip → Word w × ℕ
  | 0, _, _ => (narrow 0 0,0)
  | w+1, i, s =>
    let u := getWord w (i+1) s
    let v := peek i s
    (concatWord u.1 v.1,u.2+v.2)

def setWord : (w : ℕ) → ℕ → Word w → Strip → Strip × ℕ
  | 0, _, _, s => (s,0)
  | w+1, i, x, s =>
    let p := splitWord w 1 x
    let t := poke p.2 i s
    let u := setWord w (i+1) p.1 t.1
    (u.1,u.2+t.2)

theorem getWord_spec (w i : ℕ) (b : Bank) :
    (getWord w i b.toList).1 = (Slab.fetch w i b).1 ∧
      (getWord w i b.toList).2 ≤ price b.size*(Slab.fetch w i b).2 := by
  induction w generalizing i with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ w ih =>
    obtain ⟨he,hc⟩ := ih (i+1)
    obtain ⟨hy,hp⟩ := peek_spec i b
    simp only [getWord,Slab.fetch,he,hy]
    exact ⟨trivial,add_cost hc (hp.trans_eq (Nat.mul_one _).symm)⟩

theorem setWord_spec (w i : ℕ) (x : Word w) (b : Bank) :
    Same b (setWord w i x b.toList) (Slab.put w i x b) := by
  induction w generalizing i b with
  | zero => exact ⟨rfl,rfl,Nat.zero_le _⟩
  | succ w ih =>
    let p := splitWord w 1 x
    obtain ⟨he,hp⟩ := poke_spec p.2 i b
    obtain ⟨hy,hs,hc⟩ := ih (i := i+1) (b := b.setIfInBounds i p.2) p.1
    rw [Array.size_setIfInBounds] at hs hc
    dsimp only [setWord,Slab.put]
    rw [he]
    exact ⟨hy,hs,add_cost hc (hp.trans_eq (Nat.mul_one _).symm)⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
