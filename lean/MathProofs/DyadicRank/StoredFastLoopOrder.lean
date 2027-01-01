import MathProofs.DyadicRank.StoredFastLoopSiblings
import MathProofs.DyadicRank.StoredPadRank
import Mathlib.Data.List.Dedup

/-! Reindex a raw directed host by the supplied permutation. Keep
one occurrence of each target. This list specification gives the
support, volume and sibling bounds needed by the selection grid. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
open Matrix
variable {n d r : ℕ} (o : Order (Fin n)) (G : Route.Input n)

def vertex (i : Fin n) := o.vertices.get ⟨i.val, by rw [Arena.length_eq]; exact i.isLt⟩

def ordered : Rows := fun x =>
  if h : x < n then ((G (vertex o ⟨x,h⟩)).map (fun y => o.vertices.idxOf y)).dedup else []

theorem ordered_simple : simple (ordered o G) (List.range n) := by
  intro x hx
  rw [ordered, dite_eq_left (List.mem_range.mp hx)]
  exact List.nodup_dedup _

theorem vertex_list : (List.finRange n).map (vertex o) = o.vertices := by
  apply List.ext_getElem
  · simp [Arena.length_eq]
  · intro i hi hj
    simp [vertex]

theorem vertex_inj : Function.Injective (vertex o) := by
  intro i j he
  exact Fin.ext (congrArg (@Fin.val o.vertices.length) (o.nodup.get_inj_iff.mp he))

theorem ordered_mem (x y : Fin n) :
    y.val ∈ ordered o G x.val ↔ vertex o y ∈ G (vertex o x) := by
  have hi : o.vertices.idxOf (vertex o y) = y.val :=
    o.nodup.idxOf_getElem y.val (by rw [Arena.length_eq]; exact y.isLt)
  rw [ordered, dite_eq_left x.isLt, List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨z,hz,he⟩
    rwa [← (List.idxOf_inj (Arena.covered o z)).mp (he.trans hi.symm)]
  · exact fun h => ⟨_,h,hi⟩

theorem volume_le : volume (ordered o G) (List.range n) ≤ Arena.entries G := by
  have h (vs : List (Fin n)) : volume (ordered o G) (pos vs) ≤
      ((vs.map (vertex o)).map fun x => (G x).length).sum := by
    induction vs with
    | nil => exact le_refl 0
    | cons x xs ih =>
      simp only [volume,pos,List.map_cons,List.sum_cons] at ih ⊢
      apply Nat.add_le_add _ ih
      rw [ordered,dite_eq_left x.isLt]
      exact (List.dedup_sublist _).length_le.trans_eq (List.length_map ..)
  specialize h (List.finRange n)
  rw [pos_finRange,vertex_list,← List.sum_toFinset _ o.nodup,o.covers] at h
  exact h

theorem rename_cut (xs ys : List (Fin n)) :
    (cut (host n (ordered o G)) xs.toFinset ys.toFinset).rank ≤
      (cut (Sparse.host G) (xs.map (vertex o)).toFinset (ys.map (vertex o)).toFinset).rank := by
  let C := cut (Sparse.host G) (xs.map (vertex o)).toFinset (ys.map (vertex o)).toFinset
  have he : cut (host n (ordered o G)) xs.toFinset ys.toFinset =
      C.submatrix (vertex o) (vertex o) := by
    ext i j
    simp [C,cut,mask,Matrix.mul_diagonal,Matrix.diagonal_mul,host,Sparse.host,
      ordered_mem, (vertex_inj o).eq_iff]
  rw [he]
  exact Matrix.rank_submatrix_le ..

theorem rename_bound (vs : List (Fin n))
    (hb : DyadicRank.bounded (Sparse.host G) r d (vs.map (vertex o))) :
    DyadicRank.bounded (host n (ordered o G)) r d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    intro hl
    obtain ⟨ha,hb,hx,hy⟩ := hb (by simpa using hl)
    simp only [DyadicRank.left,DyadicRank.right,List.length_map,← List.map_take,
      ← List.map_drop] at ha hb hx hy
    exact ⟨(rename_cut o G _ _).trans ha,(rename_cut o G _ _).trans hb,ih _ hx,ih _ hy⟩

theorem ordered_bound (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices) :
    DyadicRank.bounded (host n (ordered o G)) r (Nat.clog 2 n) (List.finRange n) := by
  apply rename_bound
  rw [vertex_list]
  rwa [depth,Arena.length_eq] at hb

end DyadicRank.StoredBit.FastLoop.Pivot
