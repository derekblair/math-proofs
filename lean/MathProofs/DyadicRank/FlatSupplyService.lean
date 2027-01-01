import MathProofs.DyadicRank.FlatSupplyIssue
import MathProofs.DyadicRank.FlatSupplyResume

/-! From two empty memories through a change of address width to
the signed output. The second layout fits every possible first image.
Probes and the specified arithmetic charges are added as in Section 210. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
open Route (Input)
open Sieve Sieve.Pinned
open Cache (readInts)
open Cache.Slots.Deferred.Direct
variable {A B m c s d n p : ℕ}

def switching (A B m c s d n h : ℕ) :=
  let y := stop 0 m c
  let v := stop 0 s d
  setup A 0 m c+(20*A+22)*y+setupFee n (universal n)+(h+2)*editLimit m c+
    (2*y+v)+((gateBill A m c s d).2+setup B 0 s d+(20*B+22)*v)+2*editLimit s d

set_option maxHeartbeats 1000000 in
theorem switching_profile (hz : stop 0 m c < 2^A) (hm : 0 < m) (hc : pageWidth n ≤ c)
    (hs : m ≤ s) (hd : c ≤ d) (hv : stop 0 s d < 2^B)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hM : 1 ≤ M) (hw : ∀ j, small M (w j))
    (ops : List Op) (hi : Op.drop 0 ∉ ops) :
    let r := issue A m c N p ops
    let t := migrate B 0 m c s d r.1.2
    let v := sendHere 0 s d t.1.2.data 0 σ M w (fees N p) (r.2+t.2.1+t.2.2)
    r.1.1 = some (0,fees N p) ∧ t.1.1 = true ∧
      r.1.2.data.size+t.1.2.meter.peak ≤ 2*stop 0 m c+3*stop 0 s d ∧
      ∃ z, ∃ q : Pool s d, v.1 = some z ∧ Image 0 q v.2 ∧ (∀ j, q.read 0 j = none) ∧
        readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
        z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
          switching A B m c s d n ops.length + sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨hr,hb,hf,a,h,f⟩ := issue_spec hz hm hc N p ops hi
  have hu := h.fits.bound.trans hd
  obtain ⟨hk,hp,ht⟩ := migrate_price hb h hs hu hv
  obtain ⟨he,_,q,g,e,_⟩ := f.migrate hb.toReady h hs hu hv
  let r := issue A m c N p ops
  let t := migrate B 0 m c s d r.1.2
  obtain ⟨z,hy,u,hy',hl,hu',_,hj,_⟩ :=
    e.resume_here g σ o hn M w hM hw (r.2+t.2.1+t.2.2)
  refine ⟨hr,he,hk,z,q.close 0,hy,u.image,hj,hy',hl,hu'.trans ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hf hp) ht) _) _) _

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
