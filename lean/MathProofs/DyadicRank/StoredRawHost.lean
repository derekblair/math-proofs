import MathProofs.DyadicRank.StoredRawFile
import MathProofs.DyadicRank.StoredProjectHost

/-! The input rows are in the supplied vertex order, with targets
renamed but repetitions intact. Compaction sorts the targets, so
compare adjacency matrices rather than literal output lists. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw
open StoredPad (hostList extra)
variable {n r : ℕ} (o : Order (Fin n)) (G : Route.Input n) (a : Fin n)

def positioned : Rows := fun x =>
  if h : x < n then (G (vertex o ⟨x,h⟩)).map (fun y => o.vertices.idxOf y) else []

theorem positioned_volume : volume (positioned o G) (List.range n) = Arena.entries G := by
  have h (vs : List (Fin n)) : volume (positioned o G) (pos vs) =
      ((vs.map (vertex o)).map fun x => (G x).length).sum := by
    induction vs with
    | nil => rfl
    | cons x xs ih =>
      simp only [volume,pos,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih,positioned,dite_eq_left x.isLt,List.length_map]
  specialize h (List.finRange n)
  rw [pos_finRange,vertex_list,← List.sum_toFinset _ o.nodup,o.covers] at h
  exact h

theorem positioned_host : host n (compact (positioned o G)) = host n (ordered o G) := by
  ext i j
  simp only [host,Matrix.of_apply,compact,clean_mem,positioned,ordered,dite_eq_left i.isLt,
    List.mem_dedup]

theorem positioned_bound (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices) :
    Siblings n (compact (positioned o G)) r := by
  rw [Siblings,positioned_host]
  exact ordered_bound o G hb

def expanded := positioned (StoredPad.order o) (hostList G a)

theorem expanded_volume : volume (expanded o G a) (List.range (n+n)) =
    Arena.entries G + 2*n := by
  have he : (∑ x, (hostList G a (extra x)).length) = n := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp [StoredPad.extra_row]
    · intro x _ hx
      simp [StoredPad.extra_row,hx]
  rw [expanded,positioned_volume,Arena.entries,StoredPad.sum_sides,he]
  simp only [StoredPad.old_row,List.length_cons,List.length_map,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one,Arena.entries]
  omega

theorem expanded_bound (hr : 1 ≤ r)
    (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices) :
    Siblings (n+n) (compact (expanded o G a)) r :=
  positioned_bound _ _ (StoredPad.rank_bound o a hr hb)

theorem fee_le (s : Shape) (w : ℕ) (hr : 1 ≤ r) :
    fee w s.n s.e ≤ 9*w*Project.scale s r*s.logSize := by
  have hl := s.log_min
  have hb := s.data_le.2.2.1
  have hx := Nat.mul_le_mul (show 2 ≤ 9*s.logSize by omega)
    ((Nat.le_succ s.n).trans (Nat.le_mul_of_pos_right (s.n+1) (Nat.one_le_pow 2 r hr)))
  have hy := Nat.mul_le_mul (show 5+6*Batch.bits s.e ≤ 9*s.logSize by omega)
    (Nat.le_mul_of_pos_left s.e hr)
  exact (Nat.mul_le_mul_left w (Nat.add_le_add hx hy)).trans_eq (by unfold Project.scale; ring)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw
