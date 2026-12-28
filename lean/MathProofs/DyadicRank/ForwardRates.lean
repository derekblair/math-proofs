import MathProofs.DyadicRank.ForwardCounts
import MathProofs.DyadicRank.NeighborRates

/-! Charge each input symbol and stamp as it arrives. The directory,
compact data and linked sweep retain their previous transfer widths. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Forward
open Route (Input)
open Neighbor (vertexFee stampPort spanPort keyPort emptyFee withIndex)
open Cache.Slots.Deferred (cursorWidth)
open Linked (arcs nodeCount)
open Packed (headWidth imageCount)
variable {n p : ℕ}

def makeFee (n m d : ℕ) :=
  let g := cursorWidth n
  vertexFee n + n*(stampPort n+2*spanPort n+g+2) +
    m*(g+1+stampPort n+g+1) + d*(stampPort n+keyPort n+headWidth n)

def cost (n p m d w c t u e : ℕ) :=
  withIndex n p (makeFee n m d) d w c t u e

def price (N : Input n) (p : ℕ) :=
  if p = 0 then emptyFee n else
    let b := (prepare N).1
    cost n p (rawCount N) (arcs N) (walks N) (nodeCount b) (touchedCount b)
      (imageCount N p) (eligible N p).card

def budget (N : Input n) (p : ℕ) :=
  if p = 0 then emptyFee n else
    let m := rawCount N
    let w := walks N
    cost n p m m w w w w (w/p)

theorem price_le (N : Input n) (p : ℕ) : price N p ≤ budget N p := by
  by_cases hp : p = 0
  · simp only [price,budget,ite_eq_left hp,le_refl]
  have hd := Linked.arcs_le N
  have hc := Linked.nodes_le N
  have ht := touched_le N
  obtain ⟨he,hu⟩ := Packed.counts_degree N (Nat.pos_of_ne_zero hp)
  simp only [price,budget,ite_eq_right hp,cost,withIndex,makeFee,Neighbor.scanFee]
  gcongr

def spoolFee (n R m : ℕ) :=
  n*(R+1) + m*(2*Cache.Slots.transfer R (cursorWidth n)+2*R+1)

theorem price_gap (N : Input n) (hp : 0 < p) (R : ℕ) :
    Neighbor.price N p R = price N p + spoolFee n R (rawCount N) := by
  simp only [Neighbor.price,price,ite_eq_right hp.ne',Neighbor.cost,cost,withIndex,
    Neighbor.makeFee,Neighbor.rawRate,makeFee,spoolFee]
  ring

end DyadicRank.Sieve.Pinned.Discovery.Forward
