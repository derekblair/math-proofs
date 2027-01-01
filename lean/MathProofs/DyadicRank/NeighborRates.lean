import MathProofs.DyadicRank.NeighborSweep

/-! Charges for the stamp and span index, followed by linked discovery.
The number of distinct arcs is read from the final size. In particular
the price does not require a second pass to count the degrees. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Route (Input)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth)
open Linked (arcs arcs_le nodeCount headPort probeRate pushRate endRate pullRate)
open Packed (headWidth imageCount counts_degree)
variable {n p : ℕ}

def vertexFee (n : ℕ) := cursorWidth n+1+n*(2*cursorWidth n+1)
def spanPort (n : ℕ) := transfer (cursorWidth n) (2*headWidth n)
def keyPort (n : ℕ) := transfer (headWidth n) (cursorWidth n)
def stampPort (n : ℕ) := transfer (cursorWidth n) (cursorWidth n)

/-- Request a raw row once. A list tag precedes each word and one
more ends the row. Both the copy and the reverse scan pay a port. -/
def rawRate (n R : ℕ) :=
  let g := cursorWidth n
  g+1 + 2*transfer R g + 2*R+1 + stampPort n+g+1

def makeFee (n R m d : ℕ) :=
  let g := cursorWidth n
  vertexFee n + n*(stampPort n+2*spanPort n+g+2+(R+1)) +
    m*rawRate n R + d*(stampPort n+keyPort n+headWidth n)

/-- Each first hop opens a second interval, even if it is empty.
The final borrow on the touched vector costs g+1 per source. -/
def scanFee (n d w : ℕ) :=
  (n+d)*(spanPort n+headWidth n+1) + (d+w)*(2*headWidth n+1+keyPort n)

def withIndex (n p prep d w c t u e : ℕ) :=
  let g := cursorWidth n
  1 + prep + vertexFee n + n*(1+headPort n+(g+1)) + scanFee n d w +
    w*probeRate n + c*pushRate n + t*(endRate n p+stampPort n+g+1) +
    u*pullRate n + e*(g+1)

def cost (n p R m d w c t u e : ℕ) :=
  withIndex n p (makeFee n R m d) d w c t u e

def emptyFee (n : ℕ) :=
  1 + vertexFee n + n*(1+vertexFee n+n*(cursorWidth n+1))

def price (N : Input n) (p R : ℕ) :=
  if p = 0 then emptyFee n else
    let b := (prepare N).1
    cost n p R (rawCount N) (arcs N) (walks N) (nodeCount b) (touchedCount b)
      (imageCount N p) (eligible N p).card

def budget (N : Input n) (p R : ℕ) :=
  if p = 0 then emptyFee n else
    let m := rawCount N
    let w := walks N
    cost n p R m m w w w w (w/p)

theorem price_le (N : Input n) (p R : ℕ) : price N p R ≤ budget N p R := by
  by_cases h : p = 0
  · simp only [price,budget,ite_eq_left h,le_refl]
  have hd := arcs_le N
  have hc := Linked.nodes_le N
  have ht := touched_le N
  obtain ⟨he,hu⟩ := counts_degree N (Nat.pos_of_ne_zero h)
  simp only [price,budget,ite_eq_right h,cost,withIndex,makeFee,scanFee]
  gcongr

/-- Each extra raw bit affects two transfers, two cursor operations
and the last borrow of each row. All later widths are unchanged. -/
theorem price_width (N : Input n) (hp : 0 < p) (R k : ℕ) :
    price N p (R+k) = price N p R + k*(n+4*rawCount N) := by
  simp only [price,ite_eq_right hp.ne',cost,withIndex,makeFee,rawRate,transfer]
  ring

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
