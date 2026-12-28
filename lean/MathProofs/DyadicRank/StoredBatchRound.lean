import MathProofs.DyadicRank.StoredBatchSpace

/-! Supply the physical record bank as the CRT workspace. It is
returned dirty and can be used by the next selected prime. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Batch (bits lt_two_pow)
open Radix
open StoredJet (Family Site Implements divisor)
open StoredRam (FileOf common each)
open Tape.Ram (addrBits read)
open Tape.Formula (slot)
open Cache.Slots (transfer)
open Sieve.Pinned (Rows entry conversion convertWeight)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M b L R : ℕ} {o : Order (Fin n)} {N : Fin n → List (Fin n)}

def feed (b M L : ℕ) (P : Family n p) (w : Rows n p) : Joint.Feed (Site n p) Bank :=
  fun q d =>
    let A := bits (space n p b L)
    let z := convertWeight b q.val M w
    let u : FileOf (P q) → ℕ := Sum.elim (fun i => (z i).1) (fun _ => 0)
    let y := execute q.val b A 0 (P q).code (slot (Site n p) (P q).k 0) u d
    let point := fun i : Site n p =>
      let t := Bits.times b q.val (z i).1 b (read y.1 (Sum.inl i : FileOf (P q)))
      (t.1,(z i).2+(2*transfer (addrBits (FileOf (P q))) b+t.2))
    ⟨point,y.2.2,y.2.1⟩

set_option maxHeartbeats 1200000 in
theorem compare (P : Family n p) (w : Rows n p) (q : PrimeTape.Entry)
    (hq : q.val ≤ 2^b) (hl : (P q).code.length ≤ L) (hk : (P q).k+1 ≤ L)
    (d : Bank) (hd : space n p b L ≤ d.size) (M : ℕ) :
    let x := feed b M L P w q d
    let y := StoredBatch.feed b M P w q ()
    x.work.size = d.size ∧ x.opening ≤ y.opening + surcharge n p b L ∧ x.point = y.point := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  let z := convertWeight b q.val M w
  let u : FileOf (P q) → ℕ := Sum.elim (fun i => (z i).1) (fun _ => 0)
  obtain ⟨hs,hc⟩ := fits b (P q) hl hk
  obtain ⟨he,hw,ht⟩ := execute_eq hq (P q).code (hs.trans_lt (lt_two_pow _)) (hs.trans hd)
    (slot (Site n p) (P q).k 0) u
  refine ⟨hw.size,ht.trans (Nat.add_le_add le_rfl hc),?_⟩
  funext i
  dsimp only [feed,StoredBatch.feed,StoredRam.feed,StoredRam.run]
  rw [he]

theorem good {P : Family n p} (hn : ∀ x, x ∉ N x) (w : Rows n p)
    (hw : ∀ j, Sieve.small M (w j)) (q : PrimeTape.Entry)
    (hg : q.val.Coprime (divisor o N)) (hq : q.val ≤ 2^b)
    (hP : @Implements n p q.val ⟨q.property⟩ o N R (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
      (P q).code.length ≤ L ∧ (P q).k+1 ≤ L) :
    Joint.Good (fun d : Bank => space n p b L ≤ d.size) (feed b M L P w)
      (fun j => entry N w j.1 j.2)
      (common n p b L+surcharge n p b L) (conversion b M+each n p b L) q := by
  intro d hd
  obtain ⟨_,ht,hi⟩ := StoredBatch.good (o := o) (P := P) hn w hw q hg hq hP () trivial
  obtain ⟨he,hc,hv⟩ := compare P w q hq hP.2.2.1 hP.2.2.2 d hd M
  refine ⟨hd.trans_eq he.symm,hc.trans (Nat.add_le_add_right ht _),fun i => ?_⟩
  rw [hv]
  exact hi i

end DyadicRank.StoredBatch.Packed
