import MathProofs.DyadicRank.StoredTrafficFamily

/-! The per-field fallback uses the same packed input and CRT
charges. The source write is now inside the repeated opening. -/
noncomputable section
namespace DyadicRank.StoredTraffic
open Radix
open Batch (bits)
open StoredJet (Site Family)
open StoredFast (Literal oddBits oddWide OddBank)
open StoredBias (credit fixed rate addressCost price)
open StoredBatch.Packed (port)
open WordSieve (bound)
open Sieve.Pinned (Rows entry tape_entry_bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p M Q j : ℕ} {N : Route.Input n}

def vary (M L : ℕ) (P : Family n p) (l : ℕ) (u : Bank) (d : Bank × Bank × Bank)
    (r : ℕ) (scratch : Bank) (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let B := bound n M p
  odd B r scratch (changing (oddBits 2 B) M L P l u) d old j a

set_option maxHeartbeats 2200000 in
theorem vary_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    {l : ℕ} {u : Bank} (hi : Image l M w u)
    (C : ℕ) (hQ : n ≤ Q) (P : Family n p)
    (hP : ∀ q : PrimeTape.Entry, q.val ≤ 2^oddBits 2 (bound n M p) →
      (16 : ZMod q.val) ≠ 0 → Literal q.val N (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
        (P q).code.length ≤ Q*C ∧ (P q).k+1 ≤ Q*C)
    (d : Bank × Bank × Bank) (hd : StoredSource.ready n p (oddBits 2 (bound n M p)) (Q*C) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (bound n M p) ≤ scratch.size)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let v := vary M (Q*C) P l u d r scratch old j a
    let s := (2+p)*n
    let top := j+s*(bits B+1)
    Window j top a v.1 ∧
      (∀ i : Site n p, StoredBias.read j (bits B) v.1 i =
        (entry N w i.1 i.2,addressCost n p + port (bits top) s (bits B+1))) ∧
      v.2 + credit B n p + rebate n p (oddWide 2 B) (requests B) ≤
        fixed n M p (Q*C) + Q*rate n M p Q C j + requests B*StoredSource.extra n p (Q*C) +
        cost l n M p (oddBits 2 B) (requests B) + premium r n p (oddWide 2 B) (requests B) := by
  let B := bound n M p
  let b := oddBits 2 B
  obtain ⟨hu,hv,ht⟩ := odd_spec (ok := StoredSource.ready n p b (Q*C))
    (f := changing b M (Q*C) P l u) (z := fun i => entry N w i.1 i.2)
    hs hd (tape_entry_bound o N hn w hm hw)
    (fun q hq ho => changing_good (N := N) (P := P) (L := Q*C) w hw hi q hq (hP q hq ho))
    old ha
  have hp := StoredFile.price_bound M p C hQ
  have hr := Nat.mul_le_mul_right (price j n p (bits B)) (Nat.mul_le_mul_left (2+p) hQ)
  refine ⟨hu,?_,ht.trans ?_⟩
  · intro i
    rw [StoredBias.read_eq]
    exact Prod.ext (hv i) rfl
  · rw [add_input,← Nat.add_assoc _ _ (requests B * _ + cost _ _ _ _ _ _)]
    refine (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right hp _) _) hr) _).trans_eq ?_
    dsimp only [fixed,rate,B]
    ring

end DyadicRank.StoredTraffic
