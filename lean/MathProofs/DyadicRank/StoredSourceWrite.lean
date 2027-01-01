import MathProofs.DyadicRank.StoredSourceFeed
import MathProofs.DyadicRank.StoredBiasWrite
import MathProofs.DyadicRank.StoredBiasRead

/-! A family can be regenerated separately at each prime. The
source charge then pays for both writing and reading the program
at every prime, with just one reusable source interval. -/
noncomputable section
namespace DyadicRank.StoredSource
open Radix
open Batch (bits)
open StoredJet (Site Family)
open StoredFast (Literal oddBits OddBank)
open StoredBias (credit fixed rate price addressCost)
open StoredBatch.Packed (port)
open WordSieve (bound)
open Sieve.Pinned (Rows entry tape_entry_bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p M Q j : ℕ} {N : Fin n → List (Fin n)}

def write (M L : ℕ) (P : Family n p) (w : Rows n p) (d : Bank × Bank × Bank)
    (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let B := bound n M p
  StoredBias.odd B (feed (oddBits 2 B) M L P w) d old j a

theorem add_source (b k t H C s u : ℕ) :
    Joint.limit b k t (H+u) C s = Joint.limit b k t H C s+t*u := by
  unfold Joint.limit
  ring

set_option maxHeartbeats 1800000 in
theorem write_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (C : ℕ) (hQ : n ≤ Q) (P : Family n p)
    (hP : ∀ q : PrimeTape.Entry, q.val ≤ 2^oddBits 2 (bound n M p) →
      (16 : ZMod q.val) ≠ 0 → Literal q.val N (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
        (P q).code.length ≤ Q*C ∧ (P q).k+1 ≤ Q*C)
    (d : Bank × Bank × Bank) (hd : ready n p (oddBits 2 (bound n M p)) (Q*C) d)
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
        requests B*extra n p (Q*C) := by
  let B := bound n M p
  let b := oddBits 2 B
  obtain ⟨hu,hi,ht⟩ := StoredBias.odd_spec (ok := ready n p b (Q*C))
    (f := feed b M (Q*C) P w) (z := fun i => entry N w i.1 i.2)
    hd (tape_entry_bound o N hn w hm hw)
    (fun q hq ho => good_literal (N := N) (P := P) (L := Q*C) w hw q hq (hP q hq ho))
    old ha
  have hc := StoredFile.price_bound M p C hQ
  have hs := Nat.mul_le_mul_right (price j n p (bits B)) (Nat.mul_le_mul_left (2+p) hQ)
  refine ⟨hu,?_,ht.trans ?_⟩
  · intro i
    rw [StoredBias.read_eq]
    exact Prod.ext (hi i) rfl
  · rw [add_source,← Nat.add_assoc]
    refine (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right hc _) _) hs).trans_eq ?_
    dsimp only [fixed,rate,B]
    ring

end DyadicRank.StoredSource
