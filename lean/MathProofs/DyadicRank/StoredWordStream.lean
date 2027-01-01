import MathProofs.DyadicRank.StoredWordMerge
import MathProofs.DyadicRank.StoredBuildRows

/-! Each sorted support is a subsequence of the sorted union.
The sum of the supplied row lengths bounds the fuel needed by
the comparison loop, even if several rows are identical. -/
noncomputable section
namespace DyadicRank.StoredStream
open Finset
open StoredPivot (active)
variable {I : Type} [Fintype I] {n : ℕ}

def sorted (R : I → Finset (Fin n)) (i : I) := (R i).sort (· ≤ ·)

theorem sorted_eq (R : I → Finset (Fin n)) :
    sorted R = pending R ((active R).sort (· ≤ ·)) := by
  funext i
  let l := pending R ((active R).sort (· ≤ ·)) i
  have he : l.toFinset = R i := by
    ext j
    simp only [l,pending,List.mem_toFinset,List.mem_filter,mem_sort,decide_eq_true_eq]
    exact ⟨And.right,fun hj => ⟨mem_biUnion.mpr ⟨i,mem_univ _,hj⟩,hj⟩⟩
  have hd : l.Nodup := (sort_nodup _ _).filter _
  have hp : l.Pairwise (· ≤ ·) := List.Pairwise.filter _ (pairwise_sort _ _)
  change (R i).sort (· ≤ ·) = l
  rw [← he]
  exact (List.toFinset_sort (· ≤ ·) hd).mpr hp

theorem prepared (N : Route.Input n) (s t : Finset (Fin n)) (u : Finset s) (i : u) :
    StoredBuild.screen ((StoredBuild.prepare N).1.rows i.val.val) t =
      sorted (fun x : u => Sparse.support N s t x.val) i :=
  StoredBuild.row_eq N i.val.val t

def fuel (L : I → List (Fin n)) := ∑ i, (L i).length

theorem enough (R : I → Finset (Fin n)) : (active R).card ≤ fuel (sorted R) := by
  simp only [fuel,sorted,length_sort]
  exact card_biUnion_le

def stream [LinearOrder I] (L : I → List (Fin n)) := merge (fuel L) L

theorem stream_spec [LinearOrder I] (R : I → Finset (Fin n)) :
    (stream (sorted R)).1 = ((active R).sort (· ≤ ·)).map (packet R) ∧
    (stream (sorted R)).2 ≤ (active R).card * (2*Fintype.card I*width n) := by
  have hk : ((active R).sort (· ≤ ·)).length ≤ fuel (sorted R) := by
    rw [length_sort]
    exact enough R
  have h := merge_spec R ((active R).sort (· ≤ ·)) (pairwise_sort _ _) (sort_nodup _ _)
    (fun _ hj => by simpa using hj) _ hk
  rw [length_sort,← sorted_eq] at h
  exact h

end DyadicRank.StoredStream
