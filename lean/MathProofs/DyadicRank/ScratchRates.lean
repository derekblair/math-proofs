import MathProofs.DyadicRank.ScratchReserve
import MathProofs.DyadicRank.GrowthRates

/-! Additional work beyond the growing-neighbor schedule. Sizing
reads one key and one extra span per distinct arc. Count both
initial fills and every pair of cursor resets. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
open Packed (headWidth)
open Neighbor (vertexFee spanPort keyPort stampPort)
variable {n p : ℕ}

def surveyFee (n d : ℕ) :=
  let h := headWidth n
  vertexFee n + h + n*(spanPort n + (h+1) + h + (2*h+1)) +
    d*(2*h+1 + keyPort n + spanPort n + 2*h)

/-- Clip the endpoint reservation, test for a vertex, request
and retire both blocks, initialize their slots, reset per row. -/
def setupFee (n b : ℕ) :=
  let g := cursorWidth n
  let h := headWidth n
  (2*h+1) + (g+1) + 4 + b*Linked.nodePort n + min n b*stampPort n + n*(h+g)

def fee (n p d b : ℕ) :=
  if p = 0 then 0 else surveyFee n d + setupFee n b

def surcharge (N : Input n) (p : ℕ) := fee n p (Growth.length N p) (slots N p)

def ceiling (n d : ℕ) :=
  let g := cursorWidth n
  (8*g+7) + n*(20*g+5) + d*(21*g+4)

def limit (N : Input n) (p : ℕ) :=
  if p = 0 then 0 else ceiling n (Linked.arcs N)

theorem zero_fee (N : Input n) : surcharge N 0 = 0 := by
  simp only [surcharge,fee,ite_true]

theorem fee_eq (n d b : ℕ) (hp : p ≠ 0) :
    let g := cursorWidth n
    fee n p d b = (8*g+7) + n*(18*g+4) + d*(16*g+3) + b*(5*g+1) + min n b*(2*g+1) := by
  simp only [fee,ite_eq_right hp,surveyFee,setupFee,vertexFee,spanPort,keyPort,
    Linked.nodePort,stampPort,headWidth,Cache.Slots.transfer]
  ring

theorem fee_le (n d b : ℕ) (hp : p ≠ 0) (hb : b ≤ d) : fee n p d b ≤ ceiling n d := by
  let g := cursorWidth n
  rw [fee_eq n d b hp]
  calc
    _ ≤ (8*g+7) + n*(18*g+4) + d*(16*g+3) + d*(5*g+1) + n*(2*g+1) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _)
        (Nat.mul_le_mul_right _ (min_le_left n b))
    _ = ceiling n d := by unfold g ceiling; ring

theorem surcharge_le (N : Input n) (p : ℕ) : surcharge N p ≤ limit N p := by
  by_cases hp : p = 0
  · subst p
    simp only [zero_fee,limit,ite_true,le_refl]
  · simp only [surcharge,limit,Growth.length,slots,ite_eq_right hp]
    exact fee_le _ _ _ hp ((survey_le N hp).trans (min_le_left _ _))

theorem limit_le (N : Input n) (hp : 0 < p) :
    limit N p ≤ ceiling n (rawCount N) := by
  rw [limit,ite_eq_right hp.ne']
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Linked.arcs_le N)) _

end DyadicRank.Sieve.Pinned.Discovery.Scratch
