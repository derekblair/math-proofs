import MathProofs.DyadicRank.StoredFileSpace
import MathProofs.DyadicRank.StoredFastLiteral

/-! A signed recovery round carries two dirty banks between
primes. Read each scaled site's adjoint through its physical port. -/
noncomputable section
namespace DyadicRank.StoredFile
open Batch (bits lt_two_pow)
open Radix
open StoredJet (Site Family)
open StoredRam (FileOf common each)
open StoredBatch.Packed (space surcharge)
open StoredFast (Literal)
open Cache.Slots (transfer)
open Tape.Ram (addrBits)
open Tape.Formula (slot)
open Sieve.Pinned (Rows entry conversion convertWeight)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M L b : ℕ} {N : Fin n → List (Fin n)}

def feed (b M L : ℕ) (P : Family n p) (w : Rows n p) : Joint.Feed (Site n p) (Bank × Bank) :=
  fun q d =>
    let A := bits (capacity n p b L)
    let B := bits (space n p b L)
    let z := convertWeight b q.val M w
    let u : FileOf (P q) → ℕ := Sum.elim (fun i => (z i).1) (fun _ => 0)
    let y := execute A 0 b q.val B 0 (P q).code (slot (Site n p) (P q).k 0) u d.1 d.2
    let point := fun i : Site n p =>
      let v := read A 0 b y.1 (Sum.inl i : FileOf (P q))
      let t := Bits.times b q.val (z i).1 b v.1
      (t.1,(z i).2+(2*transfer (addrBits (FileOf (P q))) b+t.2)+v.2)
    ⟨point,y.2.2,(y.1,y.2.1)⟩

set_option maxHeartbeats 1600000 in
theorem compare (P : Family n p) (w : Rows n p) (q : PrimeTape.Entry)
    (hl : (P q).code.length ≤ L) (hk : (P q).k+1 ≤ L)
    (d : Bank × Bank) (hd : ready n p b L d) (M : ℕ) :
    let x := feed b M L P w q d
    let y := StoredBatch.Packed.feed b M L P w q d.2
    capacity n p b L ≤ x.work.1.size ∧ x.work.2 = y.work ∧
      x.opening ≤ y.opening + extra n p b L ∧
      ∀ i, (x.point i).1 = (y.point i).1 ∧ (x.point i).2 ≤ (y.point i).2 + site n p b L := by
  let B := bits (space n p b L)
  let z := convertWeight b q.val M w
  let u : FileOf (P q) → ℕ := Sum.elim (fun i => (z i).1) (fun _ => 0)
  obtain ⟨hs,hv,hc⟩ := fits b (P q) hl hk
  have ha := hs.trans_lt (lt_two_pow _)
  obtain ⟨hi,hw,he,ht⟩ := execute_eq ha (hs.trans hd.1) q.val B 0 (P q).code
    (slot (Site n p) (P q).k 0) u d.2
  refine ⟨hd.1.trans_eq hw.size.symm,he,ht.trans (Nat.add_le_add le_rfl hc),fun i => ?_⟩
  dsimp only [feed,StoredBatch.Packed.feed]
  rw [read_eq hi ha]
  exact ⟨rfl,Nat.add_le_add le_rfl hv⟩

theorem good_literal {P : Family n p} (w : Rows n p) (hw : ∀ j, Sieve.small M (w j))
    (q : PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (hP : Literal q.val N (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
      (P q).code.length ≤ L ∧ (P q).k+1 ≤ L) :
    Joint.Good (ready n p b L) (feed b M L P w) (fun j => entry N w j.1 j.2)
      (common n p b L+surcharge n p b L+extra n p b L)
      (conversion b M+each n p b L+site n p b L) q := by
  intro d hd
  obtain ⟨hu,hc,hi⟩ := StoredFast.good_literal (N := N) (P := P) w hw q hq hP d.2 hd.2
  obtain ⟨hv,he,ht,hx⟩ := compare P w q hP.2.2.1 hP.2.2.2 d hd M
  refine ⟨⟨hv,hu.trans_eq (congrArg Array.size he.symm)⟩,
    ht.trans (Nat.add_le_add_right hc _),fun i => ?_⟩
  exact ⟨(hx i).1.trans (hi i).1,(hx i).2.trans (Nat.add_le_add_right (hi i).2 _)⟩

end DyadicRank.StoredFile
