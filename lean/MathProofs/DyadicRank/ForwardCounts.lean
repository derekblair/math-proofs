import MathProofs.DyadicRank.ForwardInput
import MathProofs.DyadicRank.LinkedCounts

/-! Reversing the raw rows may permute jobs and their images.
Membership, every signed summand and all discovery counts survive. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Forward
open Route (Input)
open Finset
variable {n p : ℕ}

theorem entry_eq (N : Input n) (w : Rows n p) (s : Role p) (a : Fin n) :
    entry (mirror N) w s a = entry N w s a := by
  simp only [entry,summand,mirror,List.mem_reverse]

theorem allowed_eq (N : Input n) (x y : Fin n) :
    allowed (mirror N) x y = allowed N x y := by
  ext a
  simp only [mem_allowed,mirror,List.mem_reverse]

theorem eligible_eq (N : Input n) (p : ℕ) : eligible (mirror N) p = eligible N p := by
  simp only [eligible,allowed_eq]

theorem images_eq (N : Input n) (p : ℕ) :
    Packed.imageCount (mirror N) p = Packed.imageCount N p := by
  simp only [Packed.imageCount,eligible_eq,allowed_eq]

theorem row_eq (N : Input n) (x : Fin n) :
    (mirror N x).toFinset = (N x).toFinset := by
  ext a
  simp only [List.mem_toFinset,mirror,List.mem_reverse]

theorem arcs_eq (N : Input n) : Linked.arcs (mirror N) = Linked.arcs N := by
  simp only [Linked.arcs,keys_length,row_eq]

theorem walks_eq (N : Input n) : walks (mirror N) = walks N := by
  have hs (a : Fin n) : sources (mirror N) a = sources N a := by
    ext x
    simp only [sources,mem_filter,mirror,List.mem_reverse]
  simp only [walks,hs,row_eq]

theorem nodes_eq (N : Input n) :
    Linked.nodeCount (prepare (mirror N)).1 = Linked.nodeCount (prepare N).1 := by
  simp only [Linked.nodeCount_eq,allowed_eq]

private theorem touched_iff (N : Input n) (x y : Fin n) :
    y ∈ (group x (events (prepare N).1 x)).touched ↔ 0 < (allowed N x y).card := by
  obtain ⟨hd,he⟩ := bucket_spec N x y
  rw [(group_indexed x (events (prepare N).1 x)).1.2 y,← he,List.toFinset_card_of_nodup hd]
  exact List.length_pos_iff.symm

theorem touches_eq (N : Input n) :
    touchedCount (prepare (mirror N)).1 = touchedCount (prepare N).1 := by
  unfold touchedCount
  refine sum_congr rfl fun x _ => ?_
  rw [← List.toFinset_card_of_nodup (group_indexed x (events (prepare (mirror N)).1 x)).1.1,
    ← List.toFinset_card_of_nodup (group_indexed x (events (prepare N).1 x)).1.1]
  apply congrArg Finset.card
  ext y
  rw [List.mem_toFinset,List.mem_toFinset,touched_iff,touched_iff,allowed_eq]

end DyadicRank.Sieve.Pinned.Discovery.Forward
