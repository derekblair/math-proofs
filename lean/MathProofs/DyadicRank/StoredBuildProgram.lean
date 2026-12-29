import MathProofs.DyadicRank.StoredBuildBudget

/-! Either the actual sum of local volumes or its uniform
majorant suffices. The same construction works in characteristic two. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Route (Input)
open Radix.PrimeTape (Entry)
open StoredCut (room budget)
variable {n b p r Q : ℕ} {N : Input n}

theorem local_ready (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (hc : room o N p r Q) (hu : 1 ≤ Q)
    (q : Entry) (hq : q.val ≤ 2^b) :
    let P := family o N p r b q
    let L := Q*coefficient (depth o) p b
    StoredFast.Literal q.val N P ∧ Tape.Ram.SimpleCode P.code ∧ P.code.length ≤ L ∧ P.k+1 ≤ L := by
  obtain ⟨hs,hcost⟩ := build_spec o N p b q
  obtain ⟨ht,hl,hk⟩ := Block.program_spec _ hs
  have h := hcost.trans (cost_bound o hr ha hc hu)
  exact ⟨literal o hn p r q hq,ht,hl.trans h,hk.trans h⟩

theorem ready (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r)
    (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (q : Entry) (hq : q.val ≤ 2^b) :
    let P := family o N p r b q
    let L := limit n (Arena.entries N) (depth o) p r b
    StoredFast.Literal q.val N P ∧ Tape.Ram.SimpleCode P.code ∧ P.code.length ≤ L ∧ P.k+1 ≤ L := by
  obtain ⟨hu,hc⟩ := StoredCut.room_of_volume (p := p) o hr ha le_rfl (by omega)
  exact local_ready o hn hr ha hc ((Nat.succ_pos n).trans_le hu) q hq

end DyadicRank.StoredBuild
