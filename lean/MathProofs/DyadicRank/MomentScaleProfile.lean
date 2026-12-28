import MathProofs.DyadicRank.MomentScalePins
import MathProofs.DyadicRank.ProfileOutput

/-! Keep the guard, representative count and final dense copy in the
signed profile statement. Each retained pin still needs a field solve. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve
open Sieve.Pinned (Rows Role)
variable {n r p : ℕ}

def compactRankLimit (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M : ℕ) (w : Rows n p) :=
  frontLimit α M w +
    if (profileGuard M w).1 then pinsRankLimit σ A α o N r M p (profileKeys M w).card else 0

set_option maxHeartbeats 1000000 in
theorem compactProfile_rank (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n))
    (N : Input n) (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (old : BankWord n M p) :
    let y := compactProfile σ A α o N hr hr' M w old
    y.1 = (fun j => Pinned.entry N w j.1 j.2) ∧
      y.2 ≤ compactRankLimit σ A α o N r M w := by
  by_cases hg : (profileGuard M w).1 = true
  · obtain ⟨he,hc⟩ := runPins_rank σ A α o N hr hr' hn M w hm hw hp (profileKeys M w) old
    simp only [compactProfile,compactRankLimit,frontLimit,ite_eq_left hg,probeBill_eq α hw,
      profileGuard_fee,(keyPass_spec M w).2.2,he]
    exact ⟨expandKeys_eq N hw hg,
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (testColumns_le hw) _) _) hc⟩
  · simp only [compact_reject σ A α o N hr hr' M w hw old hg,compactRankLimit,frontLimit,
      ite_eq_right hg,Nat.add_zero]
    exact ⟨funext (fun j => (guard_zero N hw hg j).symm),le_rfl⟩

set_option maxHeartbeats 1000000 in
theorem writeCompact_rank (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n))
    (N : Input n) (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (hp : 3 ≤ p) (old : BankWord n M p) :
    let t := writeCompact σ A α o N hr hr' M w old
    readInts (Role p) (Fin n) t.1 = Matrix.of (Pinned.entry N w) ∧
      t.1.size = (2+p)*n ∧
      t.2 ≤ compactRankLimit σ A α o N r M w + sendFee (outputBits n M p+1) ((2+p)*n) :=
  sendProfile_spec o N hn w hm hw (compactProfile σ A α o N hr hr' M w old)
    0 (compactRankLimit σ A α o N r M w) (compactProfile_rank σ A α o N hr hr' hn M w hm hw hp old)

end DyadicRank.Cache.Slots.Deferred.Direct
