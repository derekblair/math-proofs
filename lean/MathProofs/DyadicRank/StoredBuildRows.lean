import MathProofs.DyadicRank.StoredBuildProject
import MathProofs.DyadicRank.MomentTwinCanonical

/-! Scatter twice outside the prime loop. Filtering either stored
direction recovers the exact sorted list used by a projection. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula
open Route (Input)
open MomentTwin (transpose transpose_eq transpose_length transpose_bound transposePrice)
variable {n : ℕ} {I : Type}

structure Lists (n : ℕ) where
  rows : Input n
  cols : Input n

def prepare (N : Input n) : Lists n × ℕ :=
  let t := transpose N
  let u := transpose t.1
  (⟨u.1,t.1⟩,t.2+u.2)

theorem prepare_bound (N : Input n) :
    (prepare N).2 ≤ 2*transposePrice n (Arena.entries N) (Batch.bits n) := by
  rw [prepare,two_mul]
  exact Nat.add_le_add (transpose_bound N) ((transpose_bound _).trans
    (MomentTwin.transpose_mono _ _ (transpose_length N)))

def screen (l : List (Fin n)) (s : Finset (Fin n)) :=
  l.filter fun i => decide (i ∈ s)

theorem screen_eq (N : Input n) (x : Fin n) (s : Finset (Fin n)) :
    screen ((transpose N).1 x) s = (StoredCut.inSet N x ∩ s).sort (· ≤ ·) := by
  let l := screen ((transpose N).1 x) s
  have he : l.toFinset = StoredCut.inSet N x ∩ s := by
    ext i
    simp [l,screen,StoredCut.inSet,MomentTwin.mem_transpose]
  have hd : l.Nodup := by
    unfold l screen
    rw [transpose_eq]
    exact ((List.nodup_finRange n).filter _).filter _
  have ho : l.Pairwise (· ≤ ·) := by
    unfold l screen
    rw [transpose_eq]
    exact List.Pairwise.filter _ (List.Pairwise.filter _
      ((List.pairwise_lt_finRange n).imp (fun h => le_of_lt h)))
  rw [← he]
  exact ((List.toFinset_sort (· ≤ ·) hd).mpr ho).symm

theorem row_eq (N : Input n) (x : Fin n) (s : Finset (Fin n)) :
    screen ((prepare N).1.rows x) s = (StoredCut.outSet N x ∩ s).sort (· ≤ ·) := by
  have h : StoredCut.inSet (transpose N).1 x = StoredCut.outSet N x := MomentTwin.twice N x
  exact (screen_eq (transpose N).1 x s).trans (by rw [h])

end DyadicRank.StoredBuild
