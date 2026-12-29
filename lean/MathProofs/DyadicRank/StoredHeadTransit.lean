import MathProofs.DyadicRank.StoredHeadRestore
import MathProofs.DyadicRank.StoredPivotFactor
import MathProofs.DyadicRank.StoredHeadPoll

/-! Save every current pointer, even for a stopped row. Restore
from the bit bank in the supplied candidate order. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open Batch (bits)
open MomentStream (inputCost)
open StoredPivot (order order_length)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [LinearOrder I] [Fintype I] {A B : ℕ} {s : Bank}

def shelf (A d : ℕ) := d * bits (2^A)

def toll (A B : ℕ) := stamp B (2^A) + inputCost B (bits (2^A))

def transit (B : ℕ) (s : Bank) (c : I → Option (Word A)) :=
  let z := write ((order I).map c) (addr B 0) s
  let r := restore (2^A) z.1 (order I) (addr B 0)
  (r.1,z.1,z.2.2+r.2)

theorem transit_spec (c : I → Option (Word A)) (hs : shelf A (Fintype.card I) ≤ s.size)
    (hb : shelf A (Fintype.card I) < 2^B) :
    let z := transit B s c
    z.1 = c ∧ Window 0 (shelf A (Fintype.card I)) s z.2.1 ∧
      z.2.2 = Fintype.card I * toll A B := by
  have he : 0+((order I).map c).length*bits (2^A) = shelf A (Fintype.card I) := by
    rw [List.length_map,order_length,Nat.zero_add,shelf]
  obtain ⟨hw,hr,_,hc⟩ := write_spec ((order I).map c) (he.trans_le hs) (he.trans_lt hb)
  obtain ⟨hv,ht⟩ := restore_spec c (order I) hr
  rw [he] at hw
  refine ⟨funext fun i => hv i (by simp [order]),hw,?_⟩
  simp only [transit,hc,ht,List.length_map,order_length,toll,Nat.mul_add]

end DyadicRank.StoredHead
