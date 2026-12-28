import MathProofs.DyadicRank.MomentTicketVolume

/-! Count records before making a product. The transpose supplies the
distinct incoming endpoints. Each of the two sets of incident labels
can be discarded at the end of its middle vertex. -/
noncomputable section
namespace DyadicRank.MomentTicket
open Batch (bits)
open Finset
open MomentTwin (Plan transpose mem_transpose)
open Route (Input)
open Sieve.Pinned (sources)
variable {n : ℕ}

def count (P : Plan n) (N : Input n) :=
  let T := (transpose N).1
  ∑ a,
    let X := (T a).toFinset
    let Y := (N a).toFinset
    let l := (X.image P.left).card
    let r := (Y.image P.right).card
    l*r + X.card*r + Y.card*l

theorem incoming_eq (N : Input n) (a : Fin n) :
    ((transpose N).1 a).toFinset = sources N a := by
  ext x
  simp only [List.mem_toFinset,mem_transpose,sources,mem_filter,mem_univ,true_and]

theorem count_eq (P : Plan n) (N : Input n) : count P N = issues P N := by
  simp only [count,issues,incoming,outgoing,incoming_eq]

def width (h : ℕ) := 2+3*h

theorem digits (P : Plan n) (N : Input n) :
    bits (issues P N) ≤ width (bits n) := by
  have h : bits 3 = 2 := by decide
  exact (Batch.bits_mono (issues_walks P N)).trans
    ((Batch.bits_mul _ _).trans (Nat.add_le_add h.le (MomentChoice.walks_digits N)))

def meter (P : Plan n) (N : Input n) := Arena.narrow (width (bits n)) (count P N)

theorem meter_eq (P : Plan n) (N : Input n) : (meter P N).val = issues P N := by
  rw [meter,count_eq]
  exact Arena.narrow_ok _ _ ((Batch.lt_two_pow _).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (digits P N)))

end DyadicRank.MomentTicket
