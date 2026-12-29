import MathProofs.DyadicRank.StoredTrafficImage

/-! A weight fetch computes a site address and probes one packed word.
The sign selects a unit for modular multiplication. Reserve the whole
decrement and a sign test and word selector even on nonnegative inputs. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open Radix.PrimeTape (splitWord split_concat)
open Tape.Ram (prepareMinus prepareMinus_spec)
open StoredJet (Site)
open StoredBias (addressCost offset offset_eq)
open StoredBatch.Packed (port)
open MomentPacked.Cursor (readAt get_eq)
open Sieve.Pinned (Rows convertWeight conversion)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p l M b q : ℕ} {a : Bank}

def reduce (b q h : ℕ) (v : Word (h+1)) :=
  let r := splitWord h 1 v
  let m := prepareMinus b q
  let u := Bits.times b q (if r.2.val = 1 then m.1.val else 1) h r.1.val
  (u.1,u.2+(m.2+(b+1)))

theorem reduce_eq [Fact q.Prime] (hq : q ≤ 2^b) (z : ℤ) (hz : |z| ≤ (M : ℤ)) :
    reduce b q (bits M) (field (bits M) z) =
      ((Bits.reduce b q (bits M) z).1,conversion b M+(b+2+(b+1))) := by
  rw [Int.abs_eq_natAbs] at hz
  have ht := (Int.ofNat_le.mp hz).trans_lt (lt_two_pow M)
  obtain ⟨hm,hc⟩ := prepareMinus_spec hq
  have hs : (sign z).val = 1 ↔ z < 0 := by
    by_cases h : z < 0 <;> simp [sign,h]
  have hv : (Bits.reduce b q (bits M) z).2 = conversion b M :=
    congrArg Prod.snd (Bits.reduce_spec b hq _ z ht)
  simp only [reduce,field,split_concat,narrow_ok _ _ ht,hm,hc,hs]
  exact Prod.ext rfl (congrArg (· + (b+2+(b+1))) hv)

def load (l M b q : ℕ) (a : Bank) (i : Site n p) :=
  let A := bits (top l n M p)
  let j := offset i
  let r := readAt A l (bits M+1) j.1 a
  let u := reduce b q (bits M) r.1
  (u.1,u.2+(j.2+MomentStream.price A r))

def fetch (l n M p b : ℕ) :=
  b+2+(b+1)+(addressCost n p + port (bits (top l n M p)) ((2+p)*n) (bits M+1))

theorem load_eq [Fact q.Prime] (hq : q ≤ 2^b) (w : Rows n p)
    (hw : ∀ j, Sieve.small M (w j)) (hi : Image l M w a) (i : Site n p) :
    load l M b q a i =
      ((convertWeight b q M w i).1,conversion b M+fetch l n M p b) := by
  have ha : l+(2+p)*n*(bits M+1) < 2^bits (top l n M p) := lt_two_pow _
  simp only [load,offset_eq,get_eq _ _ ha,hi.2 i,reduce_eq hq _ (hw i.1 i.2),
    fetch,MomentStream.price,port,Nat.add_assoc]
  <;> rfl

end DyadicRank.StoredTraffic
