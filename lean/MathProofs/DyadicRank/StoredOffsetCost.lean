import MathProofs.DyadicRank.StoredOffsetBuild

/-! Count all child offsets, including unchanged ones. Reserve one
translation per emitted label, even for sites and repeated labels.
The cost of a leaf's own port map is separate. -/
noncomputable section
namespace DyadicRank.StoredOffset
open Batch (bits)
open StoredJet (Program)
open StoredSink (labels ports)
open StoredSink.Links (plus_size minus_size)
variable {n p k L : ℕ} {P : Program n p}

def Tree.pushes : {P : Program n p} → Tree P → ℕ
  | _, .leaf _ => 0
  | _, .plus l r => l.pushes+r.pushes+2
  | _, .minus l => l.pushes+1

theorem Tree.pushes_le (v : Tree P) : v.pushes ≤ 2*P.code.length := by
  induction v with
  | leaf _ => exact Nat.zero_le _
  | plus l r hl hr =>
    simp only [pushes,StoredPad.plus,List.length_append,StoredBuild.Block.move,List.length_map,
      List.length_singleton]
    omega
  | minus l hl =>
    simp only [pushes,StoredPad.minus,List.length_append,StoredBuild.Block.move,List.length_map,
      List.length_cons,List.length_nil]
    omega

def Tree.cost : {P : Program n p} → Tree P → Frame k P.k → ℕ
  | P, .leaf _, _ => labels P.code*(bits k+1)
  | _, @Tree.plus _ _ P Q l r, a =>
    let b := push a (by decide : 0 ≤ 1) (plus_size P Q le_rfl).1
    let c := push a (by decide : 1 ≤ 1) (plus_size P Q le_rfl).2.1
    b.2+l.cost b.1+(c.2+r.cost c.1)+3*(bits k+1)
  | _, @Tree.minus _ _ P l, a =>
    let b := push a (by decide : 0 ≤ 1) (minus_size P le_rfl).1
    b.2+l.cost b.1+4*(bits k+1)

theorem Tree.cost_eq (v : Tree P) (a : Frame k P.k) :
    v.cost a = v.pushes*bits k + labels P.code*(bits k+1) := by
  induction v with
  | leaf _ => simp only [cost,pushes,Nat.zero_mul,Nat.zero_add]
  | @plus P Q l r hl hr =>
    simp only [cost,pushes,hl,hr]
    rw [(push_spec a (by decide : 0 ≤ 1) (plus_size P Q le_rfl).1).2,
      (push_spec a (by decide : 1 ≤ 1) (plus_size P Q le_rfl).2.1).2]
    simp only [StoredPad.plus,StoredSink.Links.append,StoredSink.Links.route,labels,ports]
    ring
  | @minus P l hl =>
    simp only [cost,pushes,hl]
    rw [(push_spec a (by decide : 0 ≤ 1) (minus_size P le_rfl).1).2]
    simp only [StoredPad.minus,StoredSink.Links.append,StoredSink.Links.route,labels,ports]
    ring

def allowance (L : ℕ) := 2*L*bits L+L*3*(bits L+1)

theorem Tree.cost_le (v : Tree P) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    v.cost (root P.k) ≤ allowance L := by
  have hb := Batch.bits_mono (show P.k ≤ L by omega)
  rw [cost_eq]
  exact Nat.add_le_add (Nat.mul_le_mul (v.pushes_le.trans (Nat.mul_le_mul_left _ hl)) hb)
    (Nat.mul_le_mul ((StoredSink.labels_le P.code).trans (Nat.mul_le_mul_right _ hl))
      (Nat.succ_le_succ hb))

end DyadicRank.StoredOffset
