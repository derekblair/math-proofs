import MathProofs.DyadicRank.StoredCoverRun

/-! Uniform construction on every bounded-rank input, with a
separate charge for searches. Only a double miss permits one. -/
noncomputable section
namespace DyadicRank.StoredCover
open Radix
open Batch (bits)
open StoredFast (oddBits OddBank)
open StoredBias (credit)
open Sieve.Pinned (Rows walks)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Route (Input)
open WordSieve (bound)
open MomentLocal (quota)
variable {n p M j r : ℕ} {N : Input n}

def coefficient (d p b : ℕ) := max (rate p) (StoredFast.coefficient d p b)

def surcharge (N : Input n) (p U L t : ℕ) :=
  if load N ≤ U then StoredOnce.extra n p L t
  else t*StoredSource.extra n p L + max U (walks N)*StoredSynth.setupRate n p

set_option maxHeartbeats 2200000 in
theorem rank_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (d : Bank × Bank × Bank)
    (hd : StoredSource.ready n p (oddBits 2 (bound n M p))
      (quota n (Arena.entries N) r p * coefficient (depth o) p (oddBits 2 (bound n M p))) d)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (hu : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let Q := quota n (Arena.entries N) r p
    let C := coefficient (depth o) p (oddBits 2 B)
    let u := run N M Q C w d old j a
    reply N M w j a u ∧ u.2 + credit B n p ≤ base n M p Q C j +
      surcharge N p Q (Q*C) (requests B) + price n (Arena.entries N) p Q := by
  let B := bound n M p
  let b := oddBits 2 B
  let Q := quota n (Arena.entries N) r p
  let C := coefficient (depth o) p b
  have hh : 0 < p := by omega
  dsimp only [surcharge]
  by_cases h : load N ≤ Q
  · rw [ite_eq_left h]
    exact hit_spec o hn w hm hw hh ((within hr hp).mpr h)
      (le_max_left (rate p) (StoredFast.coefficient (depth o) p b)) d hd old a hu
  rw [ite_eq_right h,run,miss (lt_of_not_ge h)]
  obtain ⟨hq,he⟩ := MomentLocal.quota_base n (Arena.entries N) hr hp
  have hl : Q * StoredFast.coefficient (depth o) p b ≤ Q*C :=
    Nat.mul_le_mul_left _ (le_max_right _ _)
  obtain ⟨hz,hi,hy⟩ := StoredSource.write_spec o hn w hm hw C ((Nat.le_succ n).trans hq)
    (StoredSynth.dispatch N p (Q*C)) (StoredSynth.dispatch_ready o hn hr hp ha hl) d hd old a hu
  have ht := StoredSynth.prepare_bound (N := N) hh
    (hq.trans (le_max_left Q (walks N))) (he.trans (le_max_left _ _)) (le_max_right _ _)
  refine ⟨⟨hz,hi⟩,?_⟩
  dsimp only
  rw [Nat.add_right_comm,Nat.add_right_comm _ (StoredSynth.prepare N p),← Nat.add_assoc (base _ _ _ _ _ _)]
  exact Nat.add_le_add (Nat.add_le_add hy ht) (setup_bound N p hq he)

end DyadicRank.StoredCover
