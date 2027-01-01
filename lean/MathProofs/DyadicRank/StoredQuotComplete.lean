import MathProofs.DyadicRank.StoredQuotBipartite
import MathProofs.DyadicRank.MomentTailSharp

/-! The unaugmented guard can fail by an unbounded factor even
on sibling rank one. This statement concerns the guard alone. -/
noncomputable section
namespace DyadicRank.StoredQuot
open Finset Matrix
open MomentTail (complete complete_loopless complete_counts)
open MomentTwin (canonical_valid Undirected)
open Sparse (host)
variable {n : ℕ}

theorem complete_rank {s t : Finset (Fin n)} (h : Disjoint s t) :
    (cut (host (complete n)) s t).rank ≤ 1 := by
  rw [rank_cut]
  have he : (host (complete n)).submatrix (fun i : s => i.val) (fun j : t => j.val) =
      vecMulVec (fun _ : s => (1 : ℚ)) (fun _ : t => (1 : ℚ)) := by
    ext i j
    have hn : j.val ≠ i.val := fun e => disjoint_left.mp h i.property (e ▸ j.property)
    simp [host,complete,vecMulVec_apply,hn]
  rw [he]
  exact rank_vecMulVec_le _ _

theorem complete_bounded (d : ℕ) (vs : List (Fin n)) (hv : vs.Nodup) :
    bounded (host (complete n)) 1 d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    obtain ⟨hl,hr,hs⟩ := shores hv
    exact fun _ => ⟨complete_rank hs,complete_rank hs.symm,ih _ hl,ih _ hr⟩

theorem complete_count (n : ℕ) : count (complete n) (labels (complete n)) = n*(n-1)^2 := by
  have hs : Undirected (complete n) := by intro x y; simp [complete,ne_comm]
  have hi (x y : Fin n) (h : (complete n x).toFinset = (complete n y).toFinset) : y = x := by
    by_contra he
    have hy : y ∈ (complete n x).toFinset := by simp [complete,he]
    rw [h,List.mem_toFinset] at hy
    exact complete_loopless y hy
  have hc := canonical_valid (complete n)
  have hl : (reps (MomentTwin.canonical (complete n)).left).toFinset = univ := by
    ext x
    simp only [(reps_spec _).2,mem_univ,iff_true]
    exact hi _ _ (hc.1 x)
  have hr : (reps (MomentTwin.canonical (complete n)).right).toFinset = univ := by
    ext x
    simp only [(reps_spec _).2,mem_univ,iff_true]
    exact hi _ _ ((hs.column x).symm.trans ((hc.2 x).trans (hs.column _)))
  rw [count_eq,labels_eq,hl,hr]
  simp only [inter_univ]
  exact (complete_counts n).2

end DyadicRank.StoredQuot
