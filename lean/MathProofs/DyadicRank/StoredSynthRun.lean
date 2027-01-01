import MathProofs.DyadicRank.StoredSynthWrite
import MathProofs.DyadicRank.StoredSynthPrice
import MathProofs.DyadicRank.StoredSynthVisits
import MathProofs.DyadicRank.StoredBiasRead

/-! Add the shared survey and emission schedule to the bank run.
Count exhaustive tests separately. The last implication gives a
sufficient condition for a run without a single candidate test. -/
noncomputable section
namespace DyadicRank.StoredSynth
open Radix
open Batch (bits)
open StoredJet (Site)
open StoredFast (oddBits OddBank oddLength odd_pos coefficient)
open StoredBias (credit fixed rate addressCost)
open StoredBatch.Packed (port)
open MomentLocal (quota)
open WordSieve (bound)
open Sieve.Pinned (Rows entry walks)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p r M j : ℕ} {N : Fin n → List (Fin n)}

def run (N : Fin n → List (Fin n)) (M L : ℕ) (w : Rows n p)
    (d : Bank × Bank) (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  let u := write N M L w d old j a
  (u.1,u.2 + prepare N p)

set_option maxHeartbeats 2000000 in
theorem run_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (d : Bank × Bank)
    (hd : StoredFile.ready n p (oddBits 2 (bound n M p)) (oddLength o N M r p) d)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (hu : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let Q := quota n (Arena.entries N) r p
    let C := coefficient (depth o) p (oddBits 2 B)
    let u := run N M (Q*C) w d old j a
    let s := (2+p)*n
    let top := j+s*(bits B+1)
    let qs := (PrimeTable.direct.run 2 (requests B)).1
    let T := trials s (cutoff n p (Q*C))
    Window j top a u.1 ∧
      (∀ i : Site n p, StoredBias.read j (bits B) u.1 i =
        (entry N w i.1 i.2,addressCost n p + port (bits top) s (bits B+1))) ∧
      u.2 + credit B n p ≤ fixed n M p (Q*C) + Q*rate n M p Q C j +
        max Q (walks N)*setupRate n p ∧
      tests N p (Q*C) qs ≤ requests B*T ∧
      visits N p (Q*C) qs ≤ requests B*((T+1)*(2^oddBits 2 B)^s) ∧
      (walks N ≤ Q → tests N p (Q*C) qs = 0 ∧ visits N p (Q*C) qs = 0) := by
  let B := bound n M p
  let Q := quota n (Arena.entries N) r p
  let L := oddLength o N M r p
  obtain ⟨hz,hi,hc⟩ := write_spec o hn w hm hw hr hp ha d hd old a hu
  obtain ⟨hq,he⟩ := MomentLocal.quota_base n (Arena.entries N) hr hp
  have ht := prepare_bound (p := p) (N := N) (by omega)
    (hq.trans (le_max_left Q (walks N))) (he.trans (le_max_left _ _)) (le_max_right _ _)
  have hs := tests_bound N p L (PrimeTable.direct.run 2 (requests B)).1
  have hv := visits_bound N p L _ (StoredFast.odd_fit PrimeTable.direct 2 B)
  rw [PrimeTape.Shift.supplied PrimeTable.direct 2 B odd_pos] at hs hv
  refine ⟨hz,?_,?_,hs,hv,?_⟩
  · intro i
    rw [StoredBias.read_eq]
    exact Prod.ext (hi i) rfl
  · dsimp only [run]
    rw [Nat.add_right_comm]
    exact Nat.add_le_add hc ht
  · intro h
    have hQ : 1 ≤ Q := (show 1 ≤ n+1 by omega).trans hq
    exact ⟨tests_zero (depth o) (oddBits 2 B) hr hp h _,
      visits_zero N p L _ (bypass (depth o) (oddBits 2 B) (by omega) hQ h)⟩

end DyadicRank.StoredSynth
