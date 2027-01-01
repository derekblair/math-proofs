import MathProofs.DyadicRank.StoredTriePlace
import MathProofs.DyadicRank.StoredHitWidth

/-! A trie image names its root and the end of the protected prefix.
Appending another image to this prefix preserves every earlier root. -/
noncomputable section
namespace DyadicRank.StoredTrie
open Route (Trie)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {α : Type} {A e k root : ℕ} {m m' : Bank} {t : Trie α}

inductive Image (A e : ℕ) (m : Bank) : Trie α → ℕ → Prop
  | nil : Image A e m .nil 0
  | leaf (v : α) {p : ℕ} (h : Cell A e m p 0 0 1) : Image A e m (.leaf v) p
  | fork {l r : Trie α} {p x y : ℕ} (h : Cell A e m p x y 0)
      (hl : Image A e m l x) (hr : Image A e m r y) : Image A e m (.fork l r) p

theorem Image.lt (h : Image A e m t root) : root < 2^A := by
  cases h with
  | nil => exact Nat.two_pow_pos _
  | leaf _ h => exact (Nat.le_add_right _ _).trans_lt h.fits
  | fork h _ _ => exact (Nat.le_add_right _ _).trans_lt h.fits

theorem Image.preserve (h : Image A e m t root) (hw : Window e k m m') (hk : e ≤ k) :
    Image A k m' t root := by
  induction h with
  | nil => exact .nil
  | leaf v h => exact .leaf v (h.preserve hw hk)
  | fork h _ _ il ir => exact .fork (h.preserve hw hk) il ir

def width (M : ℕ) := StoredHit.width 0 0 1 (3*M)

theorem width_spec (M : ℕ) : 1+M*stride (width M) < 2^width M := by
  obtain ⟨ha,_,hk⟩ := StoredHit.width_spec 0 0 1 (3*M)
  change 0 < width M at ha
  have hs : stride (width M) ≤ 3*width M := by unfold stride; omega
  refine lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left M hs) 1) ?_
  rw [← Nat.mul_assoc,Nat.mul_comm M 3]
  exact hk

end DyadicRank.StoredTrie
