import MathProofs.DyadicRank.StoredIssueCount
import MathProofs.DyadicRank.StoredIssueFeed

/-! Start the record counter at one for the end marker. Both the
source writer and the sweeps consume the result of the same pass.
The counter width comes from the common length bound. -/
noncomputable section
namespace DyadicRank.StoredIssue
open Radix
open Batch (bits lt_two_pow)
open StoredJet (Site)
open StoredPhysical (overhead query save)
open StoredTraffic (Image)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b M L G l : ℕ} {W : Type} {N : Route.Input n} {u : Bank}

def counted (b M L : ℕ) (F : Generator n p W) (l : ℕ) (u : Bank) :
    Joint.Feed (Site n p) (W × Bank × Bank × Bank) :=
  fun q v =>
    let z := F q v.1
    let P := z.1
    let m := tally (bits (L+1)) P.code 1
    let y := StoredNumber.save (bits (StoredSource.capacity n p L)) 0 m.1 P.code
      (Arena.narrow (bits m.1) 0) v.2.1
    let a := StoredPhysical.feed n p b M L m.1 P.k l u y.1 q v.2.2
    ⟨a.point,a.opening+y.2+z.2.2+m.2,(z.2.1,y.1,a.work)⟩

theorem counted_eq (b M : ℕ) (F : Generator n p W) (l : ℕ) (u : Bank)
    (q : PrimeTape.Entry) (v : W × Bank × Bank × Bank)
    (hl : (F q v.1).1.code.length ≤ L) :
    let a := feed b M L F l u q v
    counted b M L F l u q v =
      { a with opening := a.opening+(F q v.1).1.code.length*bits (L+1) } := by
  have he := tally_spec (A := bits (L+1)) (c := 1) (F q v.1).1.code
    (lt_of_le_of_lt (by omega) (lt_two_pow (L+1)))
  rw [Nat.add_comm 1] at he
  dsimp only [counted]
  rw [he]
  rfl

theorem counted_good {ok : W → Prop} {F : Generator n p W} (w : Rows n p)
    (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hf : Issues ok N b L G F) (q : PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (ho : (16 : ZMod q.val) ≠ 0) :
    Joint.Good (ready ok n p b L) (counted b M L F l u) (fun i => entry N w i.1 i.2)
      (overhead l n M p b L (save n p L+G+L*bits (L+1))) (query l n M p b L) q := by
  intro v hv
  have hl := (hf q hq ho v.1 hv.1).1.2.2.1
  obtain ⟨hd,ht,he⟩ := feed_good w hw hi hf q hq ho v hv
  rw [counted_eq b M F l u q v hl]
  exact ⟨hd,(Nat.add_le_add ht (Nat.mul_le_mul_right _ hl)).trans_eq (Nat.add_assoc _ _ _),he⟩

end DyadicRank.StoredIssue
