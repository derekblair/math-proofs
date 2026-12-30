import MathProofs.DyadicRank.KeyTrie
import MathProofs.DyadicRank.StoredHitEmit

/-! Address zero denotes the empty trie. Every other root points
to two absolute child addresses followed by a one-bit leaf tag.
The tag distinguishes a leaf from a fork with two empty children. -/
noncomputable section
namespace DyadicRank.StoredTrie
open Arena (narrow narrow_ok)
open StoredHit (port)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load put put_probes store_spec)
variable {A w c e k x y tag : ℕ} {m m' : Bank}

def stride (A : ℕ) := A+A+1

structure Cell (A e : ℕ) (m : Bank) (c x y tag : ℕ) : Prop where
  pos : 0 < c
  stop : c+stride A ≤ e
  room : c+stride A ≤ m.size
  fits : c+stride A < 2^A
  left : (load A c m).val = x
  right : (load A (c+A) m).val = y
  mark : (load 1 (c+A+A) m).val = tag

theorem Cell.preserve (h : Cell A e m c x y tag) (hw : Window e k m m') (hk : e ≤ k) :
    Cell A k m' c x y tag := by
  have he := h.stop
  unfold stride at he
  refine ⟨h.pos,h.stop.trans hk,h.room.trans_eq hw.size.symm,h.fits,?_,?_,?_⟩
  · rw [hw.read (Or.inl (by omega : c+A ≤ e)),h.left]
  · rw [hw.read (Or.inl (by omega : c+A+A ≤ e)),h.right]
  · rw [hw.read (Or.inl (by omega : c+A+A+1 ≤ e)),h.mark]

def fee (A w : ℕ) := port A w + A

def push (A w x c : ℕ) (m : Bank) :=
  let p := put w c (narrow w x) m
  let a := Bits.adc A c w 0
  (p.1,a.1,port A p.2+a.2)

theorem push_spec (hx : x < 2^w) (hm : c+w ≤ m.size) (ha : c+w < 2^A) :
    let z := push A w x c m
    z.2.1 = c+w ∧ Window c (c+w) m z.1 ∧ (load w c z.1).val = x ∧ z.2.2 = fee A w := by
  obtain ⟨hw,hv⟩ := store_spec (k := c) (a := m) (narrow w x) hm
  have he := Bits.adc_spec A c w 0 (by omega) (by omega) (by decide)
  simp only [push,he,Nat.add_zero,put_probes]
  exact ⟨trivial,hw,(congrArg Fin.val hv).trans (narrow_ok _ _ hx),rfl⟩

end DyadicRank.StoredTrie
