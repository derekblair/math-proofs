import MathProofs.DyadicRank.StoredOncePrepare

/-! All prime calls share an immutable source. Their only mutable
workspaces are the register and frame banks. -/
noncomputable section
namespace DyadicRank.StoredOnce
open Batch (bits lt_two_pow)
open Radix.Joint (Feed Good)
open Radix.PrimeTape (Entry)
open StoredJet (Site Program)
open StoredRam (FileOf common each)
open StoredFile (read site ready)
open StoredBatch.Packed (space surcharge)
open StoredSource (capacity Saved)
open Cache.Slots (transfer)
open Tape.Ram (addrBits)
open Tape.Formula (File slot)
open Sieve.Pinned (Rows convertWeight conversion entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b L : ℕ} {src : Bank}

def feed (b M L m k : ℕ) (w : Rows n p) (src : Bank) : Feed (Site n p) (Bank × Bank) :=
  fun q d =>
    let D := bits (capacity n p L)
    let A := bits (StoredFile.capacity n p b L)
    let B := bits (space n p b L)
    let z := convertWeight b q.val M w
    let u : File (Site n p) k → ℕ := Sum.elim (fun i => (z i).1) (fun _ => 0)
    let y := execute D m A 0 b q.val B 0 (slot (Site n p) k 0) u src d.1 d.2
    let point := fun i : Site n p =>
      let v := read A 0 b y.1 (Sum.inl i : File (Site n p) k)
      let t := Bits.times b q.val (z i).1 b v.1
      (t.1,(z i).2+(2*transfer (addrBits (File (Site n p) k)) b+t.2)+v.2)
    ⟨point,y.2.2,(y.1,y.2.1)⟩

set_option maxHeartbeats 1400000 in
theorem feed_eq (P : Program n p) (w : Rows n p) (q : Entry)
    (hp : Tape.Ram.SimpleCode P.code) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (hs : Saved 0 (P.code.length+1) src 0 P.code) (d : Bank × Bank) (b M : ℕ) :
    let x := feed b M L (P.code.length+1) P.k w src q d
    let y := StoredStage.feed b M L (fun _ => P) w q d
    x.work = y.work ∧ x.point = y.point ∧ x.opening ≤ y.opening+eachRead n p L := by
  let z := convertWeight b q.val M w
  let u : FileOf P → ℕ := Sum.elim (fun i => (z i).1) (fun _ => 0)
  have ha := (StoredSource.fits P hl hk).1
  obtain ⟨hf,hr,hc⟩ := execute_eq (bits (StoredFile.capacity n p b L)) 0 b q.val
    (bits (space n p b L)) 0 P.code hp (ha.trans_lt (lt_two_pow _)) hs
    (slot (Site n p) P.k 0) u d.1 d.2
  refine ⟨congrArg₂ Prod.mk hf hr,?_,hc.trans_le (Nat.add_le_add le_rfl (fits P hl hk).2)⟩
  dsimp only [feed,StoredStage.feed]
  rw [hf]

theorem good_literal {N : Fin n → List (Fin n)} {M : ℕ} {P : Program n p}
    (w : Rows n p) (hw : ∀ j, Sieve.small M (w j))
    (hs : Saved 0 (P.code.length+1) src 0 P.code) (q : Entry) (hq : q.val ≤ 2^b)
    (hP : StoredFast.Literal q.val N P ∧ Tape.Ram.SimpleCode P.code ∧
      P.code.length ≤ L ∧ P.k+1 ≤ L) :
    Good (ready n p b L) (feed b M L (P.code.length+1) P.k w src)
      (fun j => entry N w j.1 j.2)
      (common n p b L+surcharge n p b L+StoredFile.extra n p b L+eachRead n p L)
      (conversion b M+each n p b L+site n p b L) q := by
  intro d hd
  obtain ⟨hu,hc,hv⟩ :=
    StoredStage.good_literal (N := N) (P := fun _ => P) w hw q hq hP d hd
  obtain ⟨he,hf,ht⟩ := feed_eq P w q hP.2.1 hP.2.2.1 hP.2.2.2 hs d b M
  refine ⟨he.symm ▸ hu,ht.trans (Nat.add_le_add_right hc _),?_⟩
  rw [hf]
  exact hv

end DyadicRank.StoredOnce
