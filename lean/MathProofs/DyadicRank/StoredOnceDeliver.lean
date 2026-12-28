import MathProofs.DyadicRank.StoredOnceFeed

/-! From a previously saved image, every prime round pays a
read charge. No source write is nested inside the prime sweep. -/
noncomputable section
namespace DyadicRank.StoredOnce
open Radix
open Batch (bits)
open StoredJet (Site Program)
open StoredSource (Saved)
open StoredFast (Literal oddBits OddBank)
open StoredBias (credit fixed rate price addressCost)
open StoredBatch.Packed (port)
open WordSieve (bound)
open Sieve.Pinned (Rows entry tape_entry_bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p M Q j : ℕ} {N : Fin n → List (Fin n)} {src : Bank}

def deliver (M L m k : ℕ) (w : Rows n p) (src : Bank) (d : Bank × Bank)
    (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let B := bound n M p
  StoredBias.odd B (feed (oddBits 2 B) M L m k w src) d old j a

set_option maxHeartbeats 1800000 in
theorem deliver_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (C : ℕ) (hQ : n ≤ Q) (P : Program n p)
    (hP : ∀ q : PrimeTape.Entry, q.val ≤ 2^oddBits 2 (bound n M p) →
      (16 : ZMod q.val) ≠ 0 → Literal q.val N P ∧ Tape.Ram.SimpleCode P.code ∧
        P.code.length ≤ Q*C ∧ P.k+1 ≤ Q*C)
    (hsrc : Saved 0 (P.code.length+1) src 0 P.code)
    (d : Bank × Bank) (hd : StoredFile.ready n p (oddBits 2 (bound n M p)) (Q*C) d)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let u := deliver M (Q*C) (P.code.length+1) P.k w src d old j a
    let s := (2+p)*n
    let top := j+s*(bits B+1)
    Window j top a u.1 ∧
      (∀ i : Site n p, StoredBias.read j (bits B) u.1 i =
        (entry N w i.1 i.2,addressCost n p + port (bits top) s (bits B+1))) ∧
      u.2 + credit B n p ≤ fixed n M p (Q*C) + Q*rate n M p Q C j +
        requests B*eachRead n p (Q*C) := by
  let B := bound n M p
  let b := oddBits 2 B
  obtain ⟨hu,hi,ht⟩ := StoredBias.odd_spec (ok := StoredFile.ready n p b (Q*C))
    (f := feed b M (Q*C) (P.code.length+1) P.k w src) (z := fun i => entry N w i.1 i.2)
    hd (tape_entry_bound o N hn w hm hw)
    (fun q hq ho => good_literal (N := N) (P := P) (L := Q*C) w hw hsrc q hq (hP q hq ho))
    old ha
  have hc := StoredFile.price_bound M p C hQ
  have hs := Nat.mul_le_mul_right (price j n p (bits B)) (Nat.mul_le_mul_left (2+p) hQ)
  refine ⟨hu,?_,ht.trans ?_⟩
  · intro i
    rw [StoredBias.read_eq]
    exact Prod.ext (hi i) rfl
  · rw [StoredSource.add_source,← Nat.add_assoc _ _ (requests B*eachRead n p (Q*C))]
    refine (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hc _) _) hs).trans_eq ?_
    dsimp only [fixed,rate,B]
    ring

end DyadicRank.StoredOnce
