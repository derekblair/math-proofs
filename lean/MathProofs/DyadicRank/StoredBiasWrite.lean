import MathProofs.DyadicRank.StoredBiasOdd
import MathProofs.DyadicRank.StoredFileFeed
import MathProofs.DyadicRank.StoredFilePrice

/-! Joint delivery with both the physical register and record banks.
The family interface allows a different generator at the same length
bound. No cost for obtaining that family is included here. -/
noncomputable section
namespace DyadicRank.StoredBias
open Radix
open Batch (bits)
open StoredJet (Site Family)
open StoredFast (Literal oddBits OddBank)
open WordSieve (bound)
open Sieve.Pinned (Rows entry tape_entry_bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p M Q j : ℕ} {N : Fin n → List (Fin n)}

def write (M L : ℕ) (P : Family n p) (w : Rows n p) (d : Bank × Bank)
    (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let B := bound n M p
  odd B (StoredFile.feed (oddBits 2 B) M L P w) d old j a

def fixed (n M p L : ℕ) := StoredFile.fixed n M p L + bits (bound n M p)

def rate (n M p Q C j : ℕ) :=
  StoredFile.rate n M p Q C + (2+p)*price j n p (bits (bound n M p))

set_option maxHeartbeats 1600000 in
theorem write_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (C : ℕ) (hQ : n ≤ Q) (P : Family n p)
    (hP : ∀ q : PrimeTape.Entry, q.val ≤ 2^oddBits 2 (bound n M p) →
      (16 : ZMod q.val) ≠ 0 → Literal q.val N (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
        (P q).code.length ≤ Q*C ∧ (P q).k+1 ≤ Q*C)
    (d : Bank × Bank) (hd : StoredFile.ready n p (oddBits 2 (bound n M p)) (Q*C) d)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let u := write M (Q*C) P w d old j a
    Window j (j+(2+p)*n*(bits B+1)) a u.1 ∧
      (∀ i : Site n p, answer j (bits B) u.1 i = entry N w i.1 i.2) ∧
      u.2 + credit B n p ≤ fixed n M p (Q*C) + Q*rate n M p Q C j := by
  let B := bound n M p
  let b := oddBits 2 B
  obtain ⟨hu,hi,ht⟩ := odd_spec (ok := StoredFile.ready n p b (Q*C))
    (f := StoredFile.feed b M (Q*C) P w) (z := fun i => entry N w i.1 i.2)
    hd (tape_entry_bound o N hn w hm hw)
    (fun q hq ho => StoredFile.good_literal (N := N) (P := P) (L := Q*C) w hw q hq (hP q hq ho))
    old ha
  have hc := StoredFile.price_bound M p C hQ
  have hs := Nat.mul_le_mul_right (price j n p (bits B)) (Nat.mul_le_mul_left (2+p) hQ)
  refine ⟨hu,hi,ht.trans ((Nat.add_le_add (Nat.add_le_add_right hc _) hs).trans_eq ?_)⟩
  dsimp only [fixed,rate,B]
  ring

end DyadicRank.StoredBias
