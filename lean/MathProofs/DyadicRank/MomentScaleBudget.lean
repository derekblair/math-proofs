import MathProofs.DyadicRank.MomentScaleOpening
import MathProofs.DyadicRank.DirectQuery

/-! A signed run with p paths and m internal roles. Only the repeated
opening, input and field work is priced with the common multiplier. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier
open MomentGrid (rankScale scale_pos)
variable {n r p : ℕ}

def rankBudget (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M m p c : ℕ) :=
  let d := depth o
  let addr := ramWidth n d α
  let D := divisors d o.vertices (boards 0 o (restore n (Arena.compile o N)))
  let b := WordSieve.bits n M m
  let w := word n (Arena.entries N)
  let C := rankScale r p * (openUnit n b w addr + inputTraffic n b M m addr + c)
  hostBudget A α o N r M m +
    (Radix.requests (WordSieve.bound n M m)*C + setupColumns σ n D M m +
      Radix.PrimeTape.fee b (Radix.requests (WordSieve.bound n M m)))

theorem budget_scale (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (M m : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) {c u : ℕ} (hc : c ≤ rankScale r p * u) :
    budget σ A α o N r M m c ≤ rankBudget σ A α o N r M m p u := by
  let b := WordSieve.bits n M m
  let w := word n (Arena.entries N)
  let addr := ramWidth n (depth o) α
  have hd : depth o = Nat.clog 2 n := by rw [depth,length_eq]
  have ho : opening n b w addr r (depth o) ≤ rankScale r p * openUnit n b w addr :=
    (congrArg (opening n b w addr r) hd).trans_le (opening_scale n b w addr hr hp)
  have hi := Nat.le_mul_of_pos_left (inputTraffic n b M m addr) (scale_pos hr hp)
  dsimp only [budget,rankBudget]
  refine Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ?_) _) _) _
  exact (Nat.add_le_add (Nat.add_le_add ho hi) hc).trans_eq (by rw [← mul_add,← mul_add])

def injectRankLimit (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (r M p : ℕ) :=
  rankBudget σ A α o N r M p p
    (MomentGrid.injectBound n (depth o) (WordSieve.bits n M p) M α 1 p)

theorem injectLimit_scale (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n))
    (N : Input n) (M : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    injectLimit σ A α o N r M p ≤ injectRankLimit σ A α o N r M p :=
  budget_scale σ A α o N M p hr hp
    (MomentGrid.injectBound_scale n (depth o) (WordSieve.bits n M p) M α hr hp)

end DyadicRank.Cache.Slots.Deferred.Direct
