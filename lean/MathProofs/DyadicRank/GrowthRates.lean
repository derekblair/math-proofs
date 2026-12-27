import MathProofs.DyadicRank.GrowthRead
import MathProofs.DyadicRank.NeighborRates

/-! Charge only work additional to the forward discovery fee.
The ordinary key write and position increment are already there.
Initialization pays one transfer per slot of the new block. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Growth
open Route (Input)
open Packed (headWidth)
open Neighbor (keyPort)
open Cache.Slots.Deferred (cursorWidth)
variable {n : ℕ}

/-- Live length, including the branch that requests no input. -/
def length (N : Input n) (p : ℕ) := if p = 0 then 0 else Linked.arcs N

theorem length_eq (N : Input n) (p : ℕ) : (Forward.source N p).1.data.size = length N p := by
  by_cases hp : p = 0
  · subst p
    rfl
  · rw [length,if_neg hp]
    exact (Forward.source_spec N hp).1.data.trans (Forward.arcs_eq N)

theorem totals (N : Input n) (p : ℕ) :
    let a := source N p
    let d := length N p
    let c := a.block.data.size
    a.used.val = d ∧ d ≤ c ∧ c ≤ 2*d ∧ Exact a.block.meter c ∧
      a.block.meter.requests = cursorWidth d ∧ a.block.meter.peak ≤ 3*d := by
  have h := source_spec N p
  have hb := h.block
  have hu := h.used
  have hl := hb.live
  have hc := hb.bound
  rw [length_eq] at hl hc hu
  have he := hb.stats
  have hk := he.overlap
  refine ⟨hu,hl.trans_eq hb.size.symm,hb.size.trans_le hc,?_,he.requests hl hc,?_⟩
  · rw [hb.size]
    exact he
  · omega

/-- Each request adds one width-sized adder, a request and a
retirement, and one final failed borrow with its branch. -/
def fee (n d : ℕ) (a : Meter) :=
  let H := headWidth n
  let T := keyPort n
  d*(H+1) + a.requests*(2*H+3) + a.copies*(2*T+H+1) + a.fills*T

def surcharge (N : Input n) (p : ℕ) :=
  let a := source N p
  fee n a.used.val a.block.meter

def limit (N : Input n) (p : ℕ) := (30*cursorWidth n+11)*length N p

theorem fee_balance (n d c : ℕ) (a : Meter) (h : Exact a c) :
    fee n d a + (7*cursorWidth n+1)*a.requests =
      (2*cursorWidth n+1)*d + (14*cursorWidth n+5)*c := by
  calc
    _ = (2*cursorWidth n+1)*d + (8*cursorWidth n+3)*(a.copies+a.requests) +
        (3*cursorWidth n+1)*(a.fills+a.requests) := by
      simp only [fee,keyPort,headWidth,Cache.Slots.transfer]
      ring
    _ = _ := by rw [h.moved,h.initialized]; ring

theorem surcharge_le (N : Input n) (p : ℕ) : surcharge N p ≤ limit N p := by
  obtain ⟨hu,_,hc,he,_,_⟩ := totals N p
  simp only [surcharge,limit,hu]
  have hb := fee_balance n (length N p) _ _ he
  refine (Nat.le_add_right _ _).trans (hb.trans_le ?_)
  calc
    _ ≤ (2*cursorWidth n+1)*length N p + (14*cursorWidth n+5)*(2*length N p) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _
    _ = _ := by ring

theorem zero_fee (N : Input n) : surcharge N 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [limit,length,if_true,mul_zero] using surcharge_le N 0

end DyadicRank.Sieve.Pinned.Discovery.Growth
