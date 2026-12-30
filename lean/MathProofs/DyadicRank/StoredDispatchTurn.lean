import MathProofs.DyadicRank.StoredDispatchCut
import MathProofs.DyadicRank.StoredIssueCount
import MathProofs.DyadicRank.StoredWordPanelNet

/-! A single orientation supplies both the rectangle and the carry for
its child. The counter result, including the inherited index, travels
with the generated code. -/
noncomputable section
namespace DyadicRank.StoredDispatch
open Batch (bits)
open StoredJet (Site)
open StoredBuild (Lists Carry)
open StoredPivot (cutFee)
open StoredHead (decisionFee precision)
open StoredStream (clean)
open Route (Input Panel panel)
open Sieve.Pinned (middleInputs)
variable {n p b r q U D d k : ℕ} [Fact q.Prime] {x : Work} {N : Input n} {f : Source n}

structure Side (n p : ℕ) where
  body : StoredNet.Net (Site n p) Unit
  carry : Carry n (Site n p)
  next : ℕ
  span : ℕ

def turn (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n)
    (P Q : Panel n) (xs ys : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) (x : Work) :
    Side n p × Work × ℕ :=
  let a := columns (Site n p) b q r f P xs ys x
  let u := StoredIssue.rectangle D b q xs ys
    (fun i => StoredStream.across B P Q C a.1 (middleInputs n p i)) k a.1
  (⟨u.1,StoredStream.lower B Q C a.1,u.2.1,StoredCut.span k a.1.length⟩,a.2.1,a.2.2+u.2.2)

def side (b q : ℕ) [Fact q.Prime] (N : Input n) (B : Lists n)
    (s t : Finset (Fin n)) (k : ℕ) (C : Carry n (Site n p)) : Side n p :=
  let a := StoredBuild.factors (Site n p) q b N s t
  let body := StoredNet.rectangle q b s t
    (fun i => StoredBuild.across B s t C a (middleInputs n p i))
    (StoredCut.span k a.length) (Nat.succ_pos _)
  ⟨body,StoredBuild.lower B t C a,k+a.length,StoredCut.span k a.length⟩

def test (n p D : ℕ) := decisionFee (precision n p D) p

set_option maxHeartbeats 1600000 in
theorem turn_spec (hq : q ≤ 2^b) (hf : Covers N q U f) (hr : 1 ≤ r)
    (B : Lists n) (xs ys : List (Fin n)) (hs : xs.Nodup) (ht : ys.Nodup)
    (hl : xs.length+ys.length ≤ n) (ha : StoredCut.rank N xs.toFinset ys.toFinset ≤ r)
    (C : Carry n (Site n p)) (hk : k+(d+1+1)*n+1 ≤ D) (hx : Ready n b r x) :
    let s := xs.toFinset
    let t := ys.toFinset
    let z := turn D b q r f B (panel (clean N) xs ys).1 (panel (clean N) ys xs).1 xs ys k C x
    z.1 = side b q N B s t k C ∧ Kept n b r x z.2.1 ∧
      z.1.next+(d+1)*n+1 ≤ D ∧ z.2.2 ≤ cutFee q N s t * cutRate n b r U +
        (test n p D + 2*(xs.length+ys.length)*bits n) := by
  obtain ⟨he,hw,hc⟩ := columns_spec (Site n p) hq hf hr xs ys hs ht hl ha hx
  have ha' := count_le (Site n p) q b N xs.toFinset ys.toFinset
  rw [List.toFinset_card_of_nodup hs] at ha'
  have hn := ha'.trans (show xs.length ≤ n by omega)
  obtain ⟨hnext,_,hi,_⟩ := StoredCut.widths hn hn hk
  dsimp only [turn]
  rw [he,StoredIssue.rectangle_eq b q xs ys _ _ hs ht hn hi]
  refine ⟨?_,hw,hnext,Nat.add_le_add hc (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (by omega)) _)⟩
  simp only [side,StoredStream.across_eq,StoredStream.lower_eq]

end DyadicRank.StoredDispatch
