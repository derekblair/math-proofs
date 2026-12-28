import MathProofs.DyadicRank.StoredQuotAdmission
import MathProofs.DyadicRank.StoredOnceWrite

/-! The flag records admission. On refusal the output bank is
unchanged and only the inspection schedule is charged. On success
a single generated program serves every odd prime. -/
noncomputable section
namespace DyadicRank.StoredQuot
open Radix
open Batch (bits)
open StoredJet (Site)
open StoredFast (oddBits OddBank)
open StoredBias (credit fixed addressCost)
open StoredBatch.Packed (port)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Route (Input)
variable {n p M j U : ℕ} {N : Input n}

def run (N : Input n) (M U : ℕ) (w : Rows n p) (d : Bank × Bank × Bank)
    (old : OddBank 2 (WordSieve.bound n M p)) (j : ℕ) (a : Bank) : Bool × Bank × ℕ :=
  match attempt N p U with
  | none => (false,a,checkFee N (labels N) U)
  | some P =>
    let u := StoredOnce.write M (U*rate p) P w d old j a
    (true,u.1,u.2+setup N p U)

theorem refused (h : U < count N (labels N)) (w : Rows n p) (d : Bank × Bank × Bank)
    (old : OddBank 2 (WordSieve.bound n M p)) (a : Bank) :
    run N M U w d old j a = (false,a,checkFee N (labels N) U) := by
  rw [run,attempt_eq,ite_eq_right (not_le.mpr h)]

def price (n e M p U j : ℕ) :=
  let L := U*rate p
  fixed n M p L + U*StoredBias.rate n M p U (rate p) j +
    StoredOnce.extra n p L (requests (WordSieve.bound n M p)) +
    (checkPrice n e U + emitPrice n e p U)

set_option maxHeartbeats 2000000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (hp : 0 < p) (hu : capacity N ≤ U)
    (d : Bank × Bank × Bank)
    (hd : StoredSource.ready n p (oddBits 2 (WordSieve.bound n M p)) (U*rate p) d)
    (old : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let B := WordSieve.bound n M p
    let u := run N M U w d old j a
    let s := (2+p)*n
    let top := j+s*(bits B+1)
    u.1 = true ∧ Window j top a u.2.1 ∧
      (∀ i : Site n p, StoredBias.read j (bits B) u.2.1 i =
        (entry N w i.1 i.2,addressCost n p + port (bits top) s (bits B+1))) ∧
      u.2.2 + credit B n p ≤ price n (Arena.entries N) M p U j := by
  obtain ⟨hq,he⟩ := max_le_iff.mp (max_le_iff.mp hu).1
  obtain ⟨hz,hi,hc⟩ := StoredOnce.write_spec o hn w hm hw (rate p)
    (Nat.le_trans (Nat.le_succ n) hq) (generate N p) (fun q _ _ => ready hn hp hu q.val)
    d hd old a ha
  dsimp only
  rw [run,admitted p hu]
  refine ⟨rfl,hz,hi,?_⟩
  dsimp only
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hc (setup_bound N p hq he)

end DyadicRank.StoredQuot
