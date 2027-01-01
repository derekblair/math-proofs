import MathProofs.DyadicRank.StoredChainHit
import MathProofs.DyadicRank.StoredChainSearch

/-! A fixed common allowance for the three tests and for the
per-field fallback. The latter still owes the separate search counts. -/
noncomputable section
namespace DyadicRank.StoredChain
open Radix
open Batch (bits)
open StoredFast (oddBits oddWide OddBank)
open StoredTraffic (Image rebate)
open StoredCover (reply)
open Sieve.Pinned (Rows walks)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M U C j l ρ : ℕ} {N : Route.Input n} {u : Bank}

open MomentLocal (quota)

def coefficient (d p b : ℕ) := max (commonRate p) (StoredFast.coefficient d p b)

def total (N : Route.Input n) (p M Q C j l r : ℕ) :=
  let t := requests (WordSieve.bound n M p)
  let S := price n (Arena.entries N) p Q
  if test N = true ∨ StoredCover.load N ≤ Q then
    bill n M p Q C j l r (StoredOnce.extra n p (Q*C) t) + S
  else
    bill n M p Q C j l r (t*StoredSource.extra n p (Q*C)) +
      (max Q (walks N)*StoredSynth.setupRate n p + S)

set_option maxHeartbeats 2800000 in
theorem rank_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i)) (hi : Image l M w u)
    (hr : 1 ≤ ρ) (hp : 3 ≤ p) (hb : bounded (Sparse.host N) ρ (depth o) o.vertices)
    (d : Bank × Bank × Bank)
    (hd : StoredSource.ready n p (oddBits 2 (WordSieve.bound n M p))
      (quota n (Arena.entries N) ρ p * coefficient (depth o) p (oddBits 2 (WordSieve.bound n M p))) d)
    (r : ℕ) (scratch : Bank) (hs : r+(2+p)*n*oddWide 2 (WordSieve.bound n M p) ≤ scratch.size)
    (old : OddBank 2 (WordSieve.bound n M p)) (a : Bank)
    (ha : j+(2+p)*n*(bits (WordSieve.bound n M p)+1) ≤ a.size) :
    let B := WordSieve.bound n M p
    let Q := quota n (Arena.entries N) ρ p
    let C := coefficient (depth o) p (oddBits 2 B)
    let v := run N p M Q C l u d r scratch old j a
    reply N M w j a v ∧ v.2 + StoredBias.credit B n p + rebate n p (oddWide 2 B) (requests B) ≤
      total N p M Q C j l r := by
  let B := WordSieve.bound n M p
  let b := oddBits 2 B
  let Q := quota n (Arena.entries N) ρ p
  let C := coefficient (depth o) p b
  have hh : 0 < p := by omega
  obtain ⟨hq,he⟩ := MomentLocal.quota_base n (Arena.entries N) hr hp
  have iff_admit : (test N = true ∨ StoredCover.load N ≤ Q) ↔ admitted N Q :=
    or_congr (test_iff N) Iff.rfl
  dsimp only [total]
  by_cases h : test N = true ∨ StoredCover.load N ≤ Q
  · rw [ite_eq_left h]
    exact hit_spec o hn w hm hw hi hh hq he (iff_admit.mp h)
      (le_max_left (commonRate p) (StoredFast.coefficient (depth o) p b)) d hd r scratch hs old a ha
  rw [ite_eq_right h,run,miss (mt iff_admit.mpr h)]
  have hl : Q * StoredFast.coefficient (depth o) p b ≤ Q*C :=
    Nat.mul_le_mul_left _ (le_max_right _ _)
  obtain ⟨hz,hv,hy⟩ := StoredTraffic.vary_spec o hn w hm hw hi C ((Nat.le_succ n).trans hq)
    (StoredSynth.dispatch N p (Q*C)) (StoredSynth.dispatch_ready o hn hr hp hb hl)
    d hd r scratch hs old a ha
  have ht := StoredSynth.prepare_bound (N := N) hh
    (hq.trans (le_max_left Q (walks N))) (he.trans (le_max_left _ _)) (le_max_right _ _)
  exact ⟨⟨hz,hv⟩,add_setup hy (Nat.add_le_add ht (setup_bound N p hq he)) rfl⟩

end DyadicRank.StoredChain
