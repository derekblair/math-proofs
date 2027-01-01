import MathProofs.DyadicRank.StoredSinkDriverFamily

/-! The direct source includes collision accumulation, the initializer
of every padded call, all routed gates, copy-out and the unique stop.
The issue fee counts numbering and bank writes. Forming the naming
maps and the producers themselves remains a separate operation. -/
noncomputable section
namespace DyadicRank.StoredSink
open Route (Input)
open StoredSource (capacity Saved)
open StoredNumber (width translated)
open StoredNet (family coefficient)
open MomentLocal (quota)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p b r : ℕ} {N : Input n}

def wrapped (o : Order (Fin n)) (N : Input n) (p b L : ℕ) (q : Radix.PrimeTape.Entry)
    (d : Bank) : State (L+1) :=
  Driver.close L (P := family o N p b q) (Circuit.family o N p b q) d

theorem wrapped_eq (o : Order (Fin n)) (N : Input n) (p b L : ℕ)
    (q : Radix.PrimeTape.Entry) (d : Bank) :
    wrapped o N p b L q d = prepare L (family o N p b q) d :=
  Driver.close_eq L (P := family o N p b q) (Circuit.family o N p b q) d

theorem wrapped_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (q : Radix.PrimeTape.Entry)
    (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) (d : Bank) :
    let L := quota n (Arena.entries N) r p * coefficient n p b
    let P := family o N p b q
    let u := wrapped o N p b L q d
    let m := P.code.length+1
    capacity n p L ≤ d.size →
      Window 0 (0+m*StoredSource.width (width n p P.k)) d u.bank ∧
      Saved 0 m u.bank 0 (translated P).code ∧
      u.pos.val = m ∧ u.cost = fee L P ∧ u.cost ≤ price n p L := by
  obtain ⟨⟨_,_,hl,hk⟩,_⟩ := StoredNet.generate_spec o hn hr hp ha q hq ho
  intro L P u m hd
  dsimp only [u]
  rw [wrapped_eq]
  obtain ⟨hw,hs,he,hc⟩ := prepare_spec P hl hk hd
  exact ⟨hw,hs,he,(prepare_eq P hl hk d).2.2,hc⟩

end DyadicRank.StoredSink
