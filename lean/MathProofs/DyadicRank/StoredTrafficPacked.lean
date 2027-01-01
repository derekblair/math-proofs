import MathProofs.DyadicRank.StoredTrafficOdd

/-! Packed inputs, reusable source, file, frame bank and in-place CRT
slots. The writer debits the actual slot traffic and credits the old
flat allowance. No separate cache of converted weights is assumed. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Radix
open Batch (bits)
open StoredJet (Site Program)
open StoredFast (Literal oddBits oddWide OddBank)
open StoredBias (credit fixed rate addressCost price)
open StoredBatch.Packed (port)
open WordSieve (bound)
open Sieve.Pinned (Rows entry tape_entry_bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p M Q j : ℕ} {N : Fin n → List (Fin n)}

def packed (M L : ℕ) (P : Program n p) (l : ℕ) (u : Bank) (d : Bank × Bank × Bank)
    (r : ℕ) (scratch : Bank) (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let B := bound n M p
  let y := StoredOnce.prepare L P d.1
  let f := feed n p (oddBits 2 B) M L (P.code.length+1) P.k l u y.1
  let z := odd B r scratch f d.2 old j a
  (z.1,z.2+y.2)

set_option maxHeartbeats 2200000 in
theorem packed_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    {l : ℕ} {u : Bank} (hi : Image l M w u)
    (C : ℕ) (hQ : n ≤ Q) (P : Program n p)
    (hP : ∀ q : PrimeTape.Entry, q.val ≤ 2^oddBits 2 (bound n M p) →
      (16 : ZMod q.val) ≠ 0 → Literal q.val N P ∧ Tape.Ram.SimpleCode P.code ∧
        P.code.length ≤ Q*C ∧ P.k+1 ≤ Q*C)
    (d : Bank × Bank × Bank) (hd : StoredSource.ready n p (oddBits 2 (bound n M p)) (Q*C) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (bound n M p) ≤ scratch.size)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let v := packed M (Q*C) P l u d r scratch old j a
    let s := (2+p)*n
    let top := j+s*(bits B+1)
    Window j top a v.1 ∧
      (∀ i : Site n p, StoredBias.read j (bits B) v.1 i =
        (entry N w i.1 i.2,addressCost n p + port (bits top) s (bits B+1))) ∧
      v.2 + credit B n p + rebate n p (oddWide 2 B) (requests B) ≤
        fixed n M p (Q*C) + Q*rate n M p Q C j +
        StoredOnce.extra n p (Q*C) (requests B) + cost l n M p (oddBits 2 B) (requests B) +
        premium r n p (oddWide 2 B) (requests B) := by
  let B := bound n M p
  let b := oddBits 2 B
  have h3 := hP ⟨3,by decide⟩ (StoredOnce.three_fits B) (by decide : (16 : ZMod 3) ≠ 0)
  obtain ⟨_,hsrc,hc⟩ := StoredOnce.prepare_spec P h3.2.2.1 h3.2.2.2 hd.1
  obtain ⟨hu,hv,ht⟩ := odd_spec (ok := StoredFile.ready n p b (Q*C))
    (f := feed n p b M (Q*C) (P.code.length+1) P.k l u (StoredOnce.prepare (Q*C) P d.1).1)
    (z := fun i => entry N w i.1 i.2) hs hd.2 (tape_entry_bound o N hn w hm hw)
    (fun q hq ho => good_literal (N := N) (P := P) (L := Q*C) w hw hi hsrc q hq (hP q hq ho))
    old ha
  have hp := StoredFile.price_bound M p C hQ
  have hr := Nat.mul_le_mul_right (price j n p (bits B)) (Nat.mul_le_mul_left (2+p) hQ)
  have join (x y a b : ℕ) : x+y+a+b = x+a+b+y := by omega
  refine ⟨hu,?_,(join _ _ _ _).trans_le ((Nat.add_le_add ht hc).trans ?_)⟩
  · intro i
    rw [StoredBias.read_eq]
    exact Prod.ext (hv i) rfl
  · rw [add_input,← Nat.add_assoc _ _ (requests B * _ + cost _ _ _ _ _ _)]
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right hp _) _) hr) _) _).trans_eq ?_
    dsimp only [fixed,rate,StoredOnce.extra,B]
    ring

end DyadicRank.StoredTraffic
