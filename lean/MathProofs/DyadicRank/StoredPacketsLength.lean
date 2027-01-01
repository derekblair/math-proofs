import MathProofs.DyadicRank.StoredPacketsRead
import MathProofs.DyadicRank.StoredHeadCells

/-! Each hit contributes one identifier. Two words per key and a
final stop word bound the remaining storage. -/
noncomputable section
namespace DyadicRank.StoredPackets
open Finset
open StoredPivot (active hits order hit_mass)
open StoredStream (packet)
open StoredHead (slots)
variable {I : Type} [LinearOrder I] [Fintype I] {n : ℕ}

theorem flags_length (f : I → Fin n) (t : Finset I) :
    (flags f t (order I)).length = t.card+1 := by
  have hn : (order I).Nodup := sort_nodup _ _
  have h := List.toFinset_card_of_nodup (hn.filter (fun i => decide (i ∈ t)))
  rw [mask_eq] at h
  simp [flags,StoredHead.line,h]

theorem packed_length (f : I → Fin n) (as : List (Fin n × Finset I)) :
    (packed f as).length = (as.map fun a => a.2.card).sum + 2*as.length + 1 := by
  induction as with
  | nil => simp [packed]
  | cons a as ih =>
    simp only [packed,List.length_cons,List.length_append,flags_length,ih,
      List.map_cons,List.sum_cons]
    omega

def packets (R : I → Finset (Fin n)) := ((active R).sort (· ≤ ·)).map (packet R)

theorem words_le (f : I → Fin n) (R : I → Finset (Fin n)) :
    (packed f (packets R)).length ≤ Sparse.mass R univ + 2*(active R).card + 1 := by
  rw [packed_length,packets,List.map_map,List.length_map,length_sort,
    ← List.sum_toFinset _ (sort_nodup _ _),sort_toFinset]
  exact Nat.add_le_add_right (Nat.add_le_add_right (hit_mass R) _) _

theorem words_mass (f : I → Fin n) (R : I → Finset (Fin n)) :
    (packed f (packets R)).length ≤ 3*Sparse.mass R univ + 1 := by
  have ha : (active R).card ≤ Sparse.mass R univ := card_biUnion_le
  exact (words_le f R).trans (by omega)

theorem words_slots (f : I → Fin n) (R : I → Finset (Fin n)) (hi : 0 < Fintype.card I) :
    (packed f (packets R)).length ≤ 3*slots R := by
  have hs : (active R).card+1 ≤ slots R := Nat.le_mul_of_pos_right _ hi
  have hm := StoredHead.cells_le R
  rw [StoredHead.cells_eq] at hm
  exact (words_le f R).trans (by omega)

end DyadicRank.StoredPackets
