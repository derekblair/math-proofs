import MathProofs.DyadicRank.StoredTrafficPacked

/-! A miss may give a different program at each prime. Replace its
source image in the same slice. The signed input is still immutable. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Radix
open StoredJet (Site Family)
open Sieve.Pinned (Rows entry conversion)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b M L l : ℕ} {N : Route.Input n} {u : Bank}

def changing (b M L : ℕ) (P : Family n p) (l : ℕ) (u : Bank) :
    Joint.Feed (Site n p) (Bank × Bank × Bank) :=
  fun q d =>
    let T := P q
    let y := StoredOnce.prepare L T d.1
    let z := feed n p b M L (T.code.length+1) T.k l u y.1 q d.2
    ⟨z.point,z.opening+y.2,(y.1,z.work)⟩

theorem full_source (n p L : ℕ) :
    StoredOnce.eachRead n p L+StoredOnce.first n p L = StoredSource.extra n p L := by
  unfold StoredOnce.eachRead StoredOnce.first StoredSource.extra StoredSource.charge
  ring

theorem changing_good {P : Family n p} (w : Rows n p) (hw : ∀ j, Sieve.small M (w j))
    (hi : Image l M w u) (q : PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (hP : StoredFast.Literal q.val N (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
      (P q).code.length ≤ L ∧ (P q).k+1 ≤ L) :
    Joint.Good (StoredSource.ready n p b L) (changing b M L P l u)
      (fun j => entry N w j.1 j.2)
      (StoredRam.common n p b L+StoredBatch.Packed.surcharge n p b L+StoredFile.extra n p b L+
        StoredSource.extra n p L+opening l n M p b)
      (conversion b M+StoredRam.each n p b L+StoredFile.site n p b L+fetch l n M p b) q := by
  intro d hd
  obtain ⟨hw',hs,hc⟩ := StoredOnce.prepare_spec (P q) hP.2.2.1 hP.2.2.2 hd.1
  obtain ⟨hd',ht,hv⟩ :=
    good_literal (N := N) (P := P q) (L := L) w hw hi hs q hq hP d.2 hd.2
  refine ⟨⟨hd.1.trans_eq hw'.size.symm,hd'⟩,(Nat.add_le_add ht hc).trans_eq ?_,hv⟩
  rw [← full_source]
  ac_rfl

end DyadicRank.StoredTraffic
