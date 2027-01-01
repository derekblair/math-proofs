import MathProofs.DyadicRank.StoredTrafficCollect

/-! The signed output writer consumes the final physical slot reads.
All screened rounds share the same slot interval and the same value
width, independent of the program family used in the feed. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Batch (bits lt_two_pow)
open StoredJet (Site)
open StoredFast (oddBits oddWide OddBank odd_pos odd_fit odd_screen)
open StoredBias (store price answer credit)
open Radix (requests certified)
open Radix.Joint (Feed Good limit)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {W : Type} {n p r B H C j : ℕ} {a d : Bank}
  {ok : W → Prop} {f : Feed (Site n p) W} {w : W} {z : Site n p → ℤ}

def odd (B r : ℕ) (d : Bank) (f : Feed (Site n p) W) (w : W)
    (old : OddBank 2 B) (j : ℕ) (a : Bank) :=
  let σ := PrimeTable.direct
  let y := collect (oddWide 2 B) B r d f w (certified σ 2 B odd_pos) (odd_fit σ 2 B)
    (Radix.PrimeTape.Shift.supplied σ 2 B odd_pos) old
  let u := store j (bits B) y.1 a
  (u.1,(σ.run 2 (requests B)).2+(y.2+u.2))

set_option maxHeartbeats 1500000 in
theorem odd_spec (hd : r+(2+p)*n*oddWide 2 B ≤ d.size) (hw : ok w) (hz : ∀ i, |z i| ≤ (B : ℤ))
    (hf : ∀ q : Radix.PrimeTape.Entry, q.val ≤ 2^oddBits 2 B → (16 : ZMod q.val) ≠ 0 →
      Good ok f z H C q)
    (old : OddBank 2 B) (ha : j+(2+p)*n*(bits B+1) ≤ a.size) :
    let s := (2+p)*n
    let t := requests B
    let k := oddWide 2 B
    let u := odd B r d f w old j a
    Window j (j+s*(bits B+1)) a u.1 ∧
      (∀ i : Site n p, answer j (bits B) u.1 i = z i) ∧
      u.2 + credit B n p + rebate n p k t ≤ (PrimeTable.direct.run 2 t).2 +
        limit (oddBits 2 B) k t H C s + bits B + s*price j n p (bits B) + premium r n p k t := by
  let σ := PrimeTable.direct
  obtain ⟨hc,hs,hk,hg⟩ := odd_screen σ B
  have hb := odd_fit σ 2 B
  let y := collect (oddWide 2 B) B r d f w (certified σ 2 B odd_pos) hb
    (Radix.PrimeTape.Shift.supplied σ 2 B odd_pos) old
  obtain ⟨he,ht⟩ := collect_spec (f := f) (H := H) (C := C) hd hw hz hc hs hk
    (certified σ 2 B odd_pos) hb (Radix.PrimeTape.Shift.supplied σ 2 B odd_pos)
    (fun q hq hp => hf ⟨q,hp⟩ (hb q hq) (hg q hq)) old
  obtain ⟨hu,hi,hcst⟩ := StoredBias.store_spec y.1 ha
  refine ⟨hu,fun i => (hi i).trans ?_,?_⟩
  · exact (congrArg (Cache.readInt (b := bits B)) (he i)).trans
      (Cache.bias_ok _ _ ((hz i).trans_lt (Int.ofNat_lt.mpr (lt_two_pow B))))
  · have join (e x y z g b u v : ℕ) (h : x+y+z ≤ g+b+v) :
        e+(x+u)+y+z ≤ e+g+b+u+v := by omega
    change (σ.run 2 (requests B)).2+(y.2+(store j (bits B) y.1 a).2)+_+_ ≤ _
    rw [hcst]
    exact join _ _ _ _ _ _ _ _ ht

end DyadicRank.StoredTraffic
