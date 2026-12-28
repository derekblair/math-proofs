import MathProofs.DyadicRank.StoredSourceSpace

/-! The source workspace is returned dirty. The other two banks
and every point response agree with direct staging from a list. -/
noncomputable section
namespace DyadicRank.StoredSource
open Batch (bits lt_two_pow)
open Radix.Joint (Feed Good)
open Radix.PrimeTape (Entry)
open StoredJet (Site Family)
open StoredRam (FileOf common each)
open StoredFile (read site)
open StoredBatch.Packed (space surcharge)
open Cache.Slots (transfer)
open Tape.Ram (addrBits)
open Tape.Formula (slot)
open Sieve.Pinned (Rows convertWeight conversion entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b L : ℕ}

def feed (b M L : ℕ) (P : Family n p) (w : Rows n p) :
    Feed (Site n p) (Bank × Bank × Bank) :=
  fun q d =>
    let D := bits (capacity n p L)
    let A := bits (StoredFile.capacity n p b L)
    let B := bits (space n p b L)
    let z := convertWeight b q.val M w
    let u : FileOf (P q) → ℕ := Sum.elim (fun i => (z i).1) (fun _ => 0)
    let y := execute D 0 A 0 b q.val B 0 (P q).code (slot (Site n p) (P q).k 0)
      u d.1 d.2.1 d.2.2
    let point := fun i : Site n p =>
      let v := read A 0 b y.2.1 (Sum.inl i : FileOf (P q))
      let t := Bits.times b q.val (z i).1 b v.1
      (t.1,(z i).2+(2*transfer (addrBits (FileOf (P q))) b+t.2)+v.2)
    ⟨point,y.2.2.2,(y.1,y.2.1,y.2.2.1)⟩

set_option maxHeartbeats 1400000 in
theorem feed_eq (P : Family n p) (w : Rows n p) (q : Entry)
    (hp : Tape.Ram.SimpleCode (P q).code) (hl : (P q).code.length ≤ L) (hk : (P q).k+1 ≤ L)
    (d : Bank × Bank × Bank) (hd : ready n p b L d) (M : ℕ) :
    let x := feed b M L P w q d
    let y := StoredStage.feed b M L P w q d.2
    x.work.1.size = d.1.size ∧ x.work.2 = y.work ∧ x.point = y.point ∧
      x.opening ≤ y.opening+extra n p L := by
  let z := convertWeight b q.val M w
  let u : FileOf (P q) → ℕ := Sum.elim (fun i => (z i).1) (fun _ => 0)
  obtain ⟨hs,ht⟩ := fits (P q) hl hk
  obtain ⟨hu,hf,hr,hc⟩ := execute_eq (bits (StoredFile.capacity n p b L)) 0 b q.val
    (bits (space n p b L)) 0 (P q).code hp (hs.trans_lt (lt_two_pow _)) (hs.trans hd.1)
    (slot (Site n p) (P q).k 0) u d.2.1 d.2.2
  refine ⟨hu,congrArg₂ Prod.mk hf hr,?_,hc.trans_le (Nat.add_le_add le_rfl ht)⟩
  dsimp only [feed,StoredStage.feed]
  rw [hf]

theorem good_literal {N : Fin n → List (Fin n)} {M : ℕ} {P : Family n p}
    (w : Rows n p) (hw : ∀ j, Sieve.small M (w j)) (q : Entry) (hq : q.val ≤ 2^b)
    (hP : StoredFast.Literal q.val N (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
      (P q).code.length ≤ L ∧ (P q).k+1 ≤ L) :
    Good (ready n p b L) (feed b M L P w) (fun j => entry N w j.1 j.2)
      (common n p b L+surcharge n p b L+StoredFile.extra n p b L+extra n p L)
      (conversion b M+each n p b L+site n p b L) q := by
  intro d hd
  obtain ⟨hu,hc,hv⟩ := StoredStage.good_literal (N := N) (P := P) w hw q hq hP d.2 hd.2
  obtain ⟨hs,he,hf,ht⟩ := feed_eq P w q hP.2.1 hP.2.2.1 hP.2.2.2 d hd M
  refine ⟨⟨hd.1.trans_eq hs.symm,he.symm ▸ hu⟩,ht.trans (Nat.add_le_add_right hc _),?_⟩
  rw [hf]
  exact hv

end DyadicRank.StoredSource
