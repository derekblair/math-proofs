import MathProofs.DyadicRank.StoredTrieCell

/-! Advance the first free address through the two child fields and
the leaf flag, retaining the root at the start of this record. -/
noncomputable section
namespace DyadicRank.StoredTrie
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load)
variable {A c x y tag : ℕ} {m : Bank}

structure Result where
  root : ℕ
  next : ℕ
  mem : Bank
  fee : ℕ

def buildRate (A : ℕ) := fee A A + fee A A + fee A 1

def place (A x y tag c : ℕ) (m : Bank) : Result :=
  let a := push A A x c m
  let b := push A A y a.2.1 a.1
  let t := push A 1 tag b.2.1 b.1
  ⟨c,t.2.1,t.1,a.2.2+b.2.2+t.2.2⟩

theorem place_spec (hx : x < 2^A) (hy : y < 2^A) (ht : tag < 2^1) (hc : 0 < c)
    (hm : c+stride A ≤ m.size) (ha : c+stride A < 2^A) :
    let z := place A x y tag c m
    z.next = c+stride A ∧ Cell A (c+stride A) z.mem c x y tag ∧
      Window c (c+stride A) m z.mem ∧ z.fee = buildRate A := by
  have hh : c+stride A = c+A+A+1 := by unfold stride; omega
  rw [hh] at hm ha
  obtain ⟨he,hp,hl,hf⟩ := push_spec hx (by omega : c+A ≤ m.size) (by omega : c+A < 2^A)
  obtain ⟨hi,hq,hr,hg⟩ := push_spec (c := c+A) hy ((by omega : c+A+A ≤ m.size).trans_eq
    hp.size.symm) (by omega : c+A+A < 2^A)
  obtain ⟨hj,hu,hv,hk⟩ := push_spec ht (hm.trans_eq (hq.size.trans hp.size).symm) ha
  dsimp only [place]
  rw [he,hi,hj,hf,hg,hk,hh]
  have hw := (hq.widen le_rfl (Nat.le_succ _)).trans
    (hu.widen (Nat.le_add_right _ _) le_rfl)
  refine ⟨rfl,?_,(hp.widen le_rfl (by omega)).trans (hw.widen (by omega) le_rfl),rfl⟩
  refine ⟨hc,hh.le,hh.trans_le (hm.trans_eq (hw.size.trans hp.size).symm),hh.trans_lt ha,?_,?_,hv⟩
  · rw [hw.read (Or.inl (le_refl (c+A))),hl]
  · rw [hu.read (Or.inl (le_refl (c+A+A))),hr]

end DyadicRank.StoredTrie
