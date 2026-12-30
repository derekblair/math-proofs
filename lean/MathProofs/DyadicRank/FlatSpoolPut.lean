import MathProofs.DyadicRank.FlatSpoolAdapt
import MathProofs.DyadicRank.FlatSpoolInsert
import MathProofs.DyadicRank.FlatInPlacePut

/-! Pay for the growth pass separately. All other contacts
use the price at a common upper bound on the written length. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)

theorem at_price {a b q x : ℕ} (h : x ≤ price a*q) (hl : a ≤ b) :
    x ≤ price b*q := h.trans (Nat.mul_le_mul_right q (by unfold price; omega))

def commitWord {w : ℕ} (m c j d live : ℕ) (s : Strip) (x : Word w) :=
  let t := resize m c j d live s
  let u := placeWord j d t.1 x
  (u.1,t.2+u.2)

theorem commitWord_spec {w F : ℕ} (m c j d live : ℕ) (b : Bank) (x : Word w)
    (hb : b.size ≤ F) (hz : stop 0 j d ≤ F) :
    let t := commitWord m c j d live b.toList x
    let r := write m c j d live b x
    t.1.1 = r.1.1 ∧ t.1.2 = r.1.2.data.toList ∧
      t.2 ≤ price F*r.2 + (3*F+(stop 0 j d-b.size)) := by
  obtain ⟨he,hs,hc⟩ := resize_spec m c j d live b
  obtain ⟨hi,hr,_,hp⟩ := placeWord_spec j d (adapt m c j d live b).1 x
  have hl := max_le hb hz
  have ha : (resize m c j d live b.toList).2 ≤
      (3*F+(stop 0 j d-b.size)) + price F*(adapt m c j d live b).2 :=
    hc.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hz) _)
      (Nat.mul_le_mul_right _ (by unfold price; omega)))
  have hu := at_price hp (hs.trans hl)
  dsimp only at hu
  dsimp only [commitWord,write]
  rw [he]
  refine ⟨hi,hr,?_⟩
  rw [Nat.mul_add]
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
