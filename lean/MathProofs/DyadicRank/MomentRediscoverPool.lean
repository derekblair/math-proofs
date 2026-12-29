import MathProofs.DyadicRank.MomentRediscoverRows

/-! A common pool of traces may use a different cut witness for
each vertex and each direction. Only the proof uses the pool. -/
noncomputable section
namespace DyadicRank.MomentRediscover
open Finset
open MomentPrune (Masks prune)
open MomentTwin (canonical Undirected)
open MomentTransfer (expand_bound)
open MomentTrace (VC bound count_vc)
open Route (Input)
variable {n : ℕ} {N : Input n} {s : Masks n} {A : Finset (Finset (Fin n))}

theorem class_counts (h : Undirected N) (ha : ∅ ∈ A) (hl : Visible N (prune s N) A)
    (hr : Visible N (prune (reverseMasks s) N) A) :
    let C := canonical (prune s N)
    (univ.image C.left).card + 2 ≤ 3*A.card ∧ (univ.image C.right).card + 2 ≤ 3*A.card := by
  have hc (x : Fin n) : Sieve.Pinned.sources (prune s N) x ∈ MomentTransfer.expand (reverseMasks s) A := by
    rw [columns h]
    exact visible_mem hr x
  exact ⟨(Nat.add_le_add_right (left_count (visible_mem hl)) 2).trans (expand_bound _ ha),
    (Nat.add_le_add_right (right_count hc) 2).trans (expand_bound _ ha)⟩

abbrev Region (n : ℕ) := Finset (Fin n) × Finset (Fin n)

def pool (N : Input n) (D : Finset (Region n)) :=
  insert ∅ (D.biUnion fun a => MomentTrace.rows N a.1 a.2)

def Covers (G : Input n) (D : Finset (Region n)) :=
  ∀ x, (G x).toFinset = ∅ ∨ ∃ a ∈ D, x ∈ a.1 ∧ (G x).toFinset ⊆ a.2

theorem Covers.visible {G : Input n} {D : Finset (Region n)} (h : Covers G D) :
    Visible N G (pool N D) := by
  intro x
  rcases h x with he|⟨a,ha,hx,ht⟩
  · exact Or.inl he
  · exact Or.inr ⟨a.2,ht,mem_insert_of_mem (mem_biUnion.mpr
      ⟨a,ha,mem_image_of_mem _ hx⟩)⟩

theorem pool_bound (N : Input n) (D : Finset (Region n)) (r v : Region n → ℕ)
    (hr : ∀ a ∈ D, (cut (Sparse.host N) a.1 a.2).rank ≤ r a)
    (hv : ∀ a ∈ D, VC (MomentTrace.rows N a.1 a.2) (v a)) :
    (pool N D).card ≤ (∑ a ∈ D, bound (r a) (v a)) + 1 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine le_trans card_biUnion_le ?_
  exact sum_le_sum fun a ha => count_vc N _ _ (hr a ha) (hv a ha)

end DyadicRank.MomentRediscover
