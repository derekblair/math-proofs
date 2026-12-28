import MathProofs.DyadicRank.StoredStageExecute
import MathProofs.DyadicRank.StoredFileFeed

/-! Replace the staging part of the two-bank feed. The exact credit
depends on the actual length and register width at the given prime. -/
noncomputable section
namespace DyadicRank.StoredStage
open Batch (bits lt_two_pow)
open Radix.Joint (Feed Good)
open Radix.PrimeTape (Entry)
open StoredJet (Site Family)
open StoredRam (FileOf common each)
open StoredFile (capacity ready read extra site)
open StoredBatch.Packed (space fits surcharge)
open Cache.Slots (transfer)
open Tape.Ram (addrBits)
open Tape.Formula (slot)
open Sieve.Pinned (Rows convertWeight conversion entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b L : ℕ}

def feed (b M L : ℕ) (P : Family n p) (w : Rows n p) : Feed (Site n p) (Bank × Bank) :=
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

def gain (b : ℕ) (P : Family n p) (q : Entry) :=
  saved b (addrBits (FileOf (P q))) (P q).code.length

set_option maxHeartbeats 1200000 in
theorem feed_eq (P : Family n p) (w : Rows n p) (q : Entry)
    (hq : q.val ≤ 2^b) (hl : (P q).code.length ≤ L) (hk : (P q).k+1 ≤ L)
    (d : Bank × Bank) (hd : ready n p b L d) (M : ℕ) :
    let x := feed b M L P w q d
    let y := StoredFile.feed b M L P w q d
    x.work = y.work ∧ x.point = y.point ∧ x.opening+gain b P q = y.opening := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  let z := convertWeight b q.val M w
  let u : FileOf (P q) → ℕ := Sum.elim (fun i => (z i).1) (fun _ => 0)
  obtain ⟨hs,_⟩ := fits b (P q) hl hk
  obtain ⟨hf,hr,hc⟩ := execute_eq hq (P q).code (hs.trans_lt (lt_two_pow _))
    (hs.trans hd.2) (bits (capacity n p b L)) 0 (slot (Site n p) (P q).k 0) u d.1
  refine ⟨congrArg₂ Prod.mk hf hr,?_,hc⟩
  dsimp only [feed,StoredFile.feed]
  rw [hf]

theorem good_literal {N : Fin n → List (Fin n)} {M : ℕ} {P : Family n p}
    (w : Rows n p) (hw : ∀ j, Sieve.small M (w j)) (q : Entry) (hq : q.val ≤ 2^b)
    (hP : StoredFast.Literal q.val N (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
      (P q).code.length ≤ L ∧ (P q).k+1 ≤ L) :
    Good (ready n p b L) (feed b M L P w) (fun j => entry N w j.1 j.2)
      (common n p b L+surcharge n p b L+extra n p b L)
      (conversion b M+each n p b L+site n p b L) q := by
  intro d hd
  obtain ⟨hu,hc,hv⟩ := StoredFile.good_literal (N := N) (P := P) w hw q hq hP d hd
  obtain ⟨he,hf,ht⟩ := feed_eq P w q hq hP.2.2.1 hP.2.2.2 d hd M
  refine ⟨he.symm ▸ hu,((Nat.le_add_right _ _).trans_eq ht).trans hc,?_⟩
  rw [hf]
  exact hv

end DyadicRank.StoredStage
