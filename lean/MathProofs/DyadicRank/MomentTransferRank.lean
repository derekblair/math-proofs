import MathProofs.DyadicRank.MomentTransferRows

/-! Three disjoint sender classes also give a linear rank bound.
The restrictions commute with taking the ambient sibling block. -/
noncomputable section
namespace DyadicRank.MomentTransfer
open Finset Matrix
open MomentPrune (Masks prune mem_prune keep_iff)
open Route (Input)
open Sparse (host)
variable {n d r : ℕ} {vs : List (Fin n)} {N : Input n}

set_option maxHeartbeats 1000000 in
theorem cut_eq (s : Masks n) (N : Input n) (l t : Finset (Fin n)) :
    let A := cut (host N) l t
    cut (host (prune s N)) l t =
      cut A (s.src \ s.mid) s.mid + cut A (s.mid \ s.src) s.dst +
        cut A (s.src ∩ s.mid) (s.mid ∪ s.dst) := by
  ext x y
  by_cases hx : x ∈ s.src <;> by_cases hz : x ∈ s.mid <;>
    by_cases hy : y ∈ s.mid <;> by_cases hd : y ∈ s.dst <;>
    simp [cut,mask,host,Matrix.mul_diagonal,Matrix.diagonal_mul,mem_prune,keep_iff,hx,hz,hy,hd]

theorem restricted (A : Mat (Fin n)) (l t : Finset (Fin n)) :
    (cut A l t).rank ≤ A.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem triple_rank (s : Masks n) {l t : Finset (Fin n)}
    (h : (cut (host N) l t).rank ≤ r) : (cut (host (prune s N)) l t).rank ≤ 3*r := by
  rw [cut_eq]
  have hr := fun a b => (restricted _ a b).trans h
  rw [show 3*r = r+r+r by omega]
  exact (rank_subadd _ _).trans (Nat.add_le_add
    ((rank_subadd _ _).trans (Nat.add_le_add (hr _ _) (hr _ _))) (hr _ _))

theorem bounded_prune (s : Masks n) (h : bounded (host N) r d vs) :
    bounded (host (prune s N)) (3*r) d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    intro hv
    obtain ⟨hl,hr,ha,hb⟩ := h hv
    exact ⟨triple_rank s hl,triple_rank s hr,ih ha,ih hb⟩

end DyadicRank.MomentTransfer
