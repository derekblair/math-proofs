import MathProofs.DyadicRank.ReservationReplay
import MathProofs.DyadicRank.ScratchRates

/-! The second traversal needs neither index construction nor
another head initialization. Only one pass ever follows links. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
open Packed (headWidth dataWidth imageCount)
open Neighbor (vertexFee scanFee stampPort)
open Linked (arcs nodeCount probeRate pushRate endRate)
variable {n : ℕ}

def scanFeeExtra (n p d w c t : ℕ) :=
  let g := cursorWidth n
  1 + vertexFee n + n*(1+(g+1)+headWidth n+g) + scanFee n d w +
    w*probeRate n + c*pushRate n + t*(endRate n p+stampPort n+g+1)

def extra (n p d w c t e : ℕ) :=
  let h := headWidth n
  let l := dataWidth n
  3*(h+l)+2+(h+1) + e*(h+l+Forward.width n) +
    if 0 < e then (if p = 0 then Neighbor.emptyFee n else scanFeeExtra n p d w c t) else 0

def surcharge (N : Input n) (p : ℕ) :=
  let b := (prepare N).1
  extra n p (arcs N) (walks N) (nodeCount b) (touchedCount b) (eligible N p).card

def credit (N : Input n) (p : ℕ) := imageCount N p * Forward.width n

def limit (N : Input n) (p : ℕ) :=
  if p = 0 then surcharge N p else
    let w := walks N
    extra n p (rawCount N) w w w (w/p)

theorem scan_eq (n p d w c t : ℕ) :
    let g := cursorWidth n
    scanFeeExtra n p d w c t = 1+vertexFee n+n*(4*g+2)+(n+2*d+w)*(7*g+2)+
      w*(2*g+4)+c*(17*g+4)+t*(15*g+max g (cursorWidth p)+7) := by
  simp only [scanFeeExtra,scanFee,Neighbor.spanPort,Neighbor.keyPort,stampPort,headWidth,
    probeRate,pushRate,endRate,Linked.headPort,Linked.nodePort,Cache.Slots.transfer]
  ring

theorem extra_zero (n p d w c t : ℕ) : extra n p d w c t 0 = 17*cursorWidth n+3 := by
  simp only [extra,ite_eq_right (Nat.lt_irrefl 0),headWidth,dataWidth]
  ring

theorem surcharge_le (N : Input n) (p : ℕ) : surcharge N p ≤ limit N p := by
  by_cases hp : p = 0
  · simp only [limit,ite_eq_left hp,le_refl]
  have he := (Packed.counts_degree N (Nat.pos_of_ne_zero hp)).1
  have hd := Linked.arcs_le N
  have hc := Linked.nodes_le N
  have ht := touched_le N
  simp only [limit,surcharge,extra,ite_eq_right hp]
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _) ?_
  by_cases h : 0 < (eligible N p).card
  · rw [ite_eq_left h,ite_eq_left (h.trans_le he)]
    simp only [scanFeeExtra,scanFee]
    gcongr
  · rw [ite_eq_right h]
    exact Nat.zero_le _

end DyadicRank.Sieve.Pinned.Discovery.Reservation
