import MathProofs.DyadicRank.StoredOrderControlScan
import MathProofs.DyadicRank.StoredOrderOpen

/-! Construct a single seed from the count word and share it across
both passes. The extra adder is paid even on a malformed order. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Batch (bits lt_two_pow)
open StoredInput (size width read order_room)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)

def seeded (n e : ℕ) (d : Bank) (hd : size n e ≤ d.size) : Option (Order (Fin n)) × Bank × ℕ :=
  let x := read n e d
  let m : Arena.Word (bits n) := ⟨n,lt_two_pow n⟩
  let t := fromCount (width n e) (MomentStream.size n e) m x.1 d
  let y := if h : t.1 = true then
    some (make x.1 (by
      apply (validate_spec x.1 ((order_room n e).trans hd)
        ((order_room n e).trans_lt (lt_two_pow _))).1.mp
      dsimp only [t] at h
      rw [fromCount_eq _ _ m rfl] at h
      exact h))
    else none
  (y,t.2.1,x.2+t.2.2)

theorem seeded_eq (n e : ℕ) (d : Bank) (hd : size n e ≤ d.size) :
    let z := parse n e d hd
    seeded n e d hd = (z.1,z.2.1,z.2.2+bits n) := by
  have h := fromCount_eq (width n e) (MomentStream.size n e)
    (⟨n,lt_two_pow n⟩ : Arena.Word (bits n)) rfl (read n e d).1 d
  dsimp only [seeded,parse]
  refine Prod.ext ?_ (Prod.ext (congrArg (fun r => r.2.1) h) ?_)
  · split <;> split
    · rfl
    · rename_i ht hv
      exact (hv ((congrArg Prod.fst h).symm.trans ht)).elim
    · rename_i ht hv
      exact (ht ((congrArg Prod.fst h).trans hv)).elim
    · rfl
  · dsimp only
    rw [h]
    dsimp only
    omega

end DyadicRank.StoredOrder
