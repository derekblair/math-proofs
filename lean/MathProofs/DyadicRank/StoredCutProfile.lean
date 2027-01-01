import MathProofs.DyadicRank.StoredCutBudget
import MathProofs.DyadicRank.StoredBatchPrice

/-! Signed recovery from a supplied bit slice. All sites share the
same staged program at a prime. The screening term stays additive. -/
noncomputable section
namespace DyadicRank.StoredCut
open StoredBatch.Packed (space profile fixedCost rate)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open MomentLocal (quota)
open WordSieve (bits)
variable {n p M r Q : ℕ} {N : Fin n → List (Fin n)}

def size (o : Order (Fin n)) (M p Q : ℕ) :=
  Q*coefficient (depth o) p (bits n M p)

def spaceFor (o : Order (Fin n)) (M p Q : ℕ) :=
  space n p (bits n M p) (size o M p Q)

def Recovers (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M Q : ℕ) (w : Rows n p) (d : Bank) (old : StoredJet.Bank n M p) :=
  let C := coefficient (depth o) p (bits n M p)
  let y := profile σ o N M (Q*C) (family o N M p) w d old
  y.1 = (fun j => entry N w j.1 j.2) ∧
    y.2 ≤ fixedCost σ o N M p (Q*C) + Q*rate n M p Q C

theorem recover (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hq : n+1 ≤ Q) (hc : room o N p r Q)
    (d : Bank) (hd : spaceFor o M p Q ≤ d.size) (old : StoredJet.Bank n M p) :
    Recovers σ o N M Q w d old :=
  StoredBatch.Packed.ranked σ o hn w hm hw ((Nat.le_succ _).trans hq)
    (ready σ o hn (program_bound o hr ha hc (by omega))) d hd old

theorem uniform (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (hp : 1 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (d : Bank) (hd : spaceFor o M p (budget n (Arena.entries N) r p) ≤ d.size)
    (old : StoredJet.Bank n M p) :
    Recovers σ o N M (budget n (Arena.entries N) r p) w d old := by
  obtain ⟨hq,hc⟩ := room_of_volume o hr ha le_rfl hp
  exact recover σ o hn w hm hw hr ha hq hc d hd old

theorem fast (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hc : mass o N p ≤ quota n (Arena.entries N) r p*stretch (depth o) p)
    (d : Bank) (hd : spaceFor o M p (quota n (Arena.entries N) r p) ≤ d.size)
    (old : StoredJet.Bank n M p) :
    Recovers σ o N M (quota n (Arena.entries N) r p) w d old :=
  recover σ o hn w hm hw hr ha (MomentLocal.quota_base n _ hr hp).1
    (room_fast o hr hp hc) d hd old

theorem large_rank (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, Sieve.small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hs : (n+1)*r ≤ MomentGrid.rankScale r p)
    (d : Bank) (hd : spaceFor o M p (quota n (Arena.entries N) r p) ≤ d.size)
    (old : StoredJet.Bank n M p) :
    Recovers σ o N M (quota n (Arena.entries N) r p) w d old := by
  have hv : volume n p r ≤ MomentGrid.rankScale r p := (min_le_right _ _).trans hs
  have hq : budget n (Arena.entries N) r p ≤ quota n (Arena.entries N) r p :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hv) _
  obtain ⟨hl,hc⟩ := room_of_volume o hr ha hq (by omega)
  exact recover σ o hn w hm hw hr ha hl hc d hd old

end DyadicRank.StoredCut
