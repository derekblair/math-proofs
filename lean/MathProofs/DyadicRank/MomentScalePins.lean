import MathProofs.DyadicRank.MomentScaleOpening
import MathProofs.DyadicRank.JointProfiles

/-! Open once per prime. Only the second scaled charge in the joint
budget is repeated for every retained pin. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve
open Sieve.Pinned (Rows)
open MomentGrid (rankScale scale_pos)
variable {n r p : ℕ}

def pinsRankLimit (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p s : ℕ) :=
  let d := depth o
  let addr := ramWidth n d α
  let D := divisors d o.vertices (boards 0 o (restore n (Arena.compile o N)))
  let b := WordSieve.bits n M p
  let t := Radix.requests (WordSieve.bound n M p)
  let H := rankScale r p * openUnit n b (word n (Arena.entries N)) addr
  let C := rankScale r p * (inputTraffic n b M p addr + MomentGrid.injectBound n d b M α 1 p)
  hostBudget A α o N r M p + (σ.run D t).2 +
    Radix.Joint.limit b (WordSieve.wide n M p) t H C s

theorem jointBudget_scale (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n))
    (N : Input n) (M s : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    jointBudget σ A α o N r M p
      (MomentGrid.injectBound n (depth o) (WordSieve.bits n M p) M α r p) s ≤
      pinsRankLimit σ A α o N r M p s := by
  let b := WordSieve.bits n M p
  let w := word n (Arena.entries N)
  let addr := ramWidth n (depth o) α
  have hd : depth o = Nat.clog 2 n := by rw [depth,length_eq]
  have ho : opening n b w addr r (depth o) ≤ rankScale r p * openUnit n b w addr :=
    (congrArg (opening n b w addr r) hd).trans_le (opening_scale n b w addr hr hp)
  have hi := Nat.le_mul_of_pos_left (inputTraffic n b M p addr) (scale_pos hr hp)
  have hc := Nat.add_le_add hi (MomentGrid.injectBound_scale n (depth o) b M α hr hp)
  rw [← mul_add] at hc
  dsimp only [jointBudget,pinsRankLimit,Radix.Joint.limit]
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ ho) _)
    (Nat.mul_le_mul_left s (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _))) _) _

theorem runPins_rank (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hr' : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 3 ≤ p)
    (live : Finset (Coordinate n p)) (old : BankWord n M p) :
    let y := runPins σ A α o N hr hr' M w live old
    y.1 = pinValues N w live ∧ y.2 ≤ pinsRankLimit σ A α o N r M p live.card := by
  obtain ⟨he,hc⟩ := runPins_spec σ A α o N hr hr' hn M w hm hw live old
  exact ⟨he,hc.trans (jointBudget_scale σ A α o N M live.card hr' hp)⟩

end DyadicRank.Cache.Slots.Deferred.Direct
