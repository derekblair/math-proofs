import MathProofs.DyadicRank.StoredTrafficFeed

/-! Lift the physical input reader to the shared-prime contract. One
conversion was already charged per reply. Only the opening owes an
additional conversion, while both calls owe the input port price. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Radix
open StoredJet (Program)
open StoredRam (common each)
open StoredSource (Saved)
open StoredFile (ready site)
open StoredBatch.Packed (surcharge)
open Sieve.Pinned (Rows entry conversion)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b M L l : ℕ} {N : Fin n → List (Fin n)} {u src : Bank}

theorem good_literal {P : Program n p} (w : Rows n p) (hw : ∀ j, Sieve.small M (w j))
    (hi : Image l M w u) (hs : Saved 0 (P.code.length+1) src 0 P.code)
    (q : PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (hP : StoredFast.Literal q.val N P ∧ Tape.Ram.SimpleCode P.code ∧
      P.code.length ≤ L ∧ P.k+1 ≤ L) :
    Joint.Good (ready n p b L) (feed n p b M L (P.code.length+1) P.k l u src)
      (fun j => entry N w j.1 j.2)
      (common n p b L+surcharge n p b L+StoredFile.extra n p b L+
        StoredOnce.eachRead n p L+opening l n M p b)
      (conversion b M+each n p b L+site n p b L+fetch l n M p b) q := by
  intro d hd
  obtain ⟨ha,hc,hv⟩ := StoredOnce.good_literal (N := N) (P := P) w hw hs q hq hP d hd
  obtain ⟨he,ht,hr⟩ := feed_eq w hw hi q hq L (P.code.length+1) P.k src d
  refine ⟨he.symm ▸ ha,ht.trans_le (Nat.add_le_add_right hc _),fun i => ?_⟩
  rw [hr i]
  exact ⟨(hv i).1,Nat.add_le_add_right (hv i).2 _⟩

def cost (l n M p b t : ℕ) := t*((2+p)*n)*(conversion b M+2*fetch l n M p b)

theorem add_input (l n M p b k t H C r : ℕ) :
    Joint.limit b k t (H+r+opening l n M p b) (C+fetch l n M p b) ((2+p)*n) =
      Joint.limit b k t H C ((2+p)*n) + (t*r+cost l n M p b t) := by
  unfold Joint.limit opening cost
  ring

end DyadicRank.StoredTraffic
