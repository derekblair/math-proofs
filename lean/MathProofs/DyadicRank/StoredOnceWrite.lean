import MathProofs.DyadicRank.StoredOnceDeliver

/-! One write followed by all prime replays and addressed delivery.
The first bank is only touched by preparation and source reads. -/
noncomputable section
namespace DyadicRank.StoredOnce
open Radix
open Batch (bits)
open StoredJet (Site Program)
open StoredFast (Literal oddBits OddBank)
open StoredBias (credit fixed rate addressCost)
open StoredBatch.Packed (port)
open WordSieve (bound)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p M Q j : ℕ} {N : Fin n → List (Fin n)}

def write (M L : ℕ) (P : Program n p) (w : Rows n p) (d : Bank × Bank × Bank)
    (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let u := prepare L P d.1
  let v := deliver M L (P.code.length+1) P.k w u.1 d.2 old j a
  (v.1,v.2+u.2)

set_option maxHeartbeats 1800000 in
theorem write_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (C : ℕ) (hQ : n ≤ Q) (P : Program n p)
    (hP : ∀ q : PrimeTape.Entry, q.val ≤ 2^oddBits 2 (bound n M p) →
      (16 : ZMod q.val) ≠ 0 → Literal q.val N P ∧ Tape.Ram.SimpleCode P.code ∧
        P.code.length ≤ Q*C ∧ P.k+1 ≤ Q*C)
    (d : Bank × Bank × Bank) (hd : StoredSource.ready n p (oddBits 2 (bound n M p)) (Q*C) d)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let u := write M (Q*C) P w d old j a
    let s := (2+p)*n
    let top := j+s*(bits B+1)
    Window j top a u.1 ∧
      (∀ i : Site n p, StoredBias.read j (bits B) u.1 i =
        (entry N w i.1 i.2,addressCost n p + port (bits top) s (bits B+1))) ∧
      u.2 + credit B n p ≤ fixed n M p (Q*C) + Q*rate n M p Q C j +
        extra n p (Q*C) (requests B) := by
  have h3 := hP ⟨3,by decide⟩ (three_fits (bound n M p)) (by decide : (16 : ZMod 3) ≠ 0)
  obtain ⟨_,hs,hc⟩ := prepare_spec P h3.2.2.1 h3.2.2.2 hd.1
  obtain ⟨hu,hi,ht⟩ := deliver_spec o hn w hm hw C hQ P hP hs d.2 hd.2 old a ha
  have join (x y c r u v : ℕ) (hx : x+c ≤ r+u) (hy : y ≤ v) :
      x+y+c ≤ r+(v+u) := by omega
  exact ⟨hu,hi,join _ _ _ _ _ _ ht hc⟩

end DyadicRank.StoredOnce
