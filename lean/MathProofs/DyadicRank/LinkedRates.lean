import MathProofs.DyadicRank.LinkedSpace

/-! Separate prices for visiting, linking and consuming an image.
A rejected bucket pays for its head but no node reads. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
open Packed Finset
open Route (Input Panel height)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ}

def headPort (n : ℕ) := transfer (cursorWidth n) (3*cursorWidth n)
def nodePort (n : ℕ) := transfer (2*cursorWidth n) (3*cursorWidth n)
def probeRate (n : ℕ) := 2*cursorWidth n+4
def pushRate (n : ℕ) := 2*headPort n+nodePort n+4*cursorWidth n+1
def pullRate (n : ℕ) := nodePort n+cursorWidth n+1

/-- First touch, read and clear of the head, both tests and branches.
The checked scan of the touched vector is charged separately. -/
def endRate (n p : ℕ) :=
  let g := cursorWidth n
  transfer g g+g + 2*headPort n+g+max g (cursorWidth p)+2

def rowCost (n p d w m t scanFee : ℕ) :=
  height n+6 + d*(height n+4) + w*probeRate n + m*pushRate n + t*endRate n p + scanFee

def rowFee (b : Panel n) (p : ℕ) (x : Fin n) :=
  if p = 0 then 2+n*(height n+5) else
    let es := events b x
    let t := (group x es).touched.length
    rowCost n p (keys b x).length es.length (accepted x es) t (rangeFee n (cursorWidth n) t)

def headInit (n p : ℕ) := if p = 0 then 0 else n*headPort n

/-- The first failed decrement is charged once per nontrivial chain.
At arity zero the writer receives empty pairs without this loop. -/
def terminal (n p e : ℕ) := if p = 0 then 0 else e*(cursorWidth n+1)

def price (N : Input n) (p : ℕ) :=
  let b := host N p
  b.2 + headInit n p + 1 + (∑ x, rowFee b.1 p x) + imageCount N p * pullRate n +
    terminal n p (eligible N p).card

def nodeCount (b : Panel n) := ∑ x, accepted x (events b x)

theorem nodes_le (N : Input n) : nodeCount (prepare N).1 ≤ walks N := by
  rw [← events_total]
  exact sum_le_sum fun x _ => accepted_le x _

def costAt (n p prep d w m t u e : ℕ) :=
  prep + n*headPort n + 1 + n*(height n+6+(cursorWidth n+1)) + d*(height n+4) +
    w*probeRate n + m*pushRate n + t*(endRate n p + reverseRate n (cursorWidth n)) +
    u*pullRate n + e*(cursorWidth n+1)

theorem price_zero (N : Input n) : price N 0 = zeroFee n := by
  simp only [price,terminal,headInit,host,rowFee,imageCount,ite_true,sum_const,card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul,zeroFee]
  ring

theorem price_positive (N : Input n) (hp : 0 < p) :
    let b := prepare N
    price N p = costAt n p b.2 (arcs N) (walks N) (nodeCount b.1)
      (touchedCount b.1) (imageCount N p) (eligible N p).card := by
  rw [← events_total]
  simp only [price,terminal,headInit,host,rowFee,ite_eq_right hp.ne',costAt,rowCost,rangeFee,
    arcs,nodeCount,touchedCount,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul,← Finset.sum_mul]
  ring

def budget (N : Input n) (p : ℕ) :=
  let w := walks N
  let prep := (n+rawCount N)*Route.step n + n*(height n+2)
  if p = 0 then zeroFee n else costAt n p prep (rawCount N) w w w w (w/p)

theorem price_le (N : Input n) (p : ℕ) : price N p ≤ budget N p := by
  by_cases h : p = 0
  · subst p
    simpa only [budget,ite_true] using (price_zero N).le
  have hp := Nat.pos_of_ne_zero h
  rw [price_positive N hp]
  simp only [budget,ite_eq_right h,costAt]
  have hd := arcs_le N
  have hw := prepare_cost N
  have hm := nodes_le N
  have ht := touched_le N
  obtain ⟨he,hu⟩ := counts_degree N hp
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ he)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hu)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ ht)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hm)
  apply Nat.add_le_add_right
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hd)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hw _) _) _

end DyadicRank.Sieve.Pinned.Discovery.Linked
