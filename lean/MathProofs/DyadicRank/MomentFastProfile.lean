import MathProofs.DyadicRank.MomentFastPins
import MathProofs.DyadicRank.MomentScaleProfile

/-! Specialize to the representative-pin profile and its dense output.
The number of retained representatives is intentionally visible. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve
open Sieve.Pinned (Rows Role)
variable {n r p : ℕ}

theorem runPins_fast (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (live : Finset (Coordinate n p)) (old : BankWord n M p) :
    let y := runPins PrimeTable.framedTree A α o N hr hr' M w live old
    y.1 = pinValues N w live ∧ y.2 ≤ pinsFast n A α (Arena.entries N) r M p live.card := by
  obtain ⟨he,hc⟩ := runPins_rank PrimeTable.framedTree A α o N hr hr' hn M w hm hw hp live old
  exact ⟨he,hc.trans (pinsRankLimit_rows A α o N M live.card hr' hp)⟩

def compactFast (A α e r M : ℕ) (w : Rows n p) :=
  frontLimit α M w +
    if (profileGuard M w).1 then pinsFast n A α e r M p (profileKeys M w).card else 0

set_option maxHeartbeats 1000000 in
theorem writeCompact_fast (A α : ℕ) (o : Order (Fin n))
    (N : Input n) (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (old : BankWord n M p) :
    let t := writeCompact PrimeTable.framedTree A α o N hr hr' M w old
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧
      t.2 ≤ compactFast A α (Arena.entries N) r M w + sendFee (outputBits n M p+1) ((2+p)*n) := by
  obtain ⟨he,hs,hc⟩ :=
    writeCompact_rank PrimeTable.framedTree A α o N hr hr' hn M w hm hw hp old
  refine ⟨he,hs,hc.trans (Nat.add_le_add_right ?_ _)⟩
  unfold compactRankLimit compactFast
  apply Nat.add_le_add_left
  split
  · exact pinsRankLimit_rows A α o N M _ hr' hp
  · exact le_rfl

end DyadicRank.Cache.Slots.Deferred.Direct
