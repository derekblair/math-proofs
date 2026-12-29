import MathProofs.DyadicRank.StoredCoverPrice
import MathProofs.DyadicRank.StoredSynthRun

/-! On a double miss use the finite per-field construction.
The result type and bank layout are common to both paths.
Candidate work in the fallback is kept separate. -/
noncomputable section
namespace DyadicRank.StoredCover
open Radix
open Batch (bits)
open StoredJet (Site)
open StoredFast (oddBits OddBank)
open StoredBias (credit fixed addressCost)
open StoredBatch.Packed (port)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Route (Input)
open WordSieve (bound)
variable {n p M j U C : ℕ} {N : Input n}

def run (N : Input n) (M U C : ℕ) (w : Rows n p) (d : Bank × Bank × Bank)
    (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) : Bank × ℕ :=
  let L := U*C
  match select N p U with
  | some P =>
    let u := StoredOnce.write M L P w d old j a
    (u.1,u.2 + setup N p U)
  | none =>
    let u := StoredSource.write M L (StoredSynth.dispatch N p L) w d old j a
    (u.1,u.2 + StoredSynth.prepare N p + setup N p U)

def reply (N : Input n) (M : ℕ) (w : Rows n p) (j : ℕ) (a : Bank) (u : Bank × ℕ) :=
  let B := bound n M p
  let s := (2+p)*n
  let top := j+s*(bits B+1)
  Window j top a u.1 ∧ ∀ i : Site n p, StoredBias.read j (bits B) u.1 i =
    (entry N w i.1 i.2,addressCost n p + port (bits top) s (bits B+1))

def base (n M p U C j : ℕ) := fixed n M p (U*C) + U*StoredBias.rate n M p U C j

set_option maxHeartbeats 2000000 in
theorem hit_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (hp : 0 < p) (hu : capacity N ≤ U) (hc : rate p ≤ C)
    (d : Bank × Bank × Bank) (hd : StoredSource.ready n p (oddBits 2 (bound n M p)) (U*C) d)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let u := run N M U C w d old j a
    reply N M w j a u ∧ u.2 + credit (bound n M p) n p ≤ base n M p U C j +
      StoredOnce.extra n p (U*C) (requests (bound n M p)) + price n (Arena.entries N) p U := by
  obtain ⟨hq,he⟩ := max_le_iff.mp (max_le_iff.mp hu).1
  obtain ⟨P,ht,hv,hs,hl,hk⟩ := ready hn hp hu
  have hx := Nat.mul_le_mul_left U hc
  obtain ⟨hz,hi,hy⟩ := StoredOnce.write_spec o hn w hm hw C
    ((Nat.le_succ _).trans hq) P (fun q _ _ => ⟨hv q.val,hs,hl.trans hx,hk.trans hx⟩)
    d hd old a ha
  dsimp only
  rw [run,ht]
  refine ⟨⟨hz,hi⟩,?_⟩
  dsimp only
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hy (setup_bound N p hq he)

end DyadicRank.StoredCover
