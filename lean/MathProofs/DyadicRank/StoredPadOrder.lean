import MathProofs.DyadicRank.StoredPadHost
import MathProofs.DyadicRank.FromLists

/-! Copy the order twice. The old dyadic hierarchy is the whole
left subtree. A mapped list inherits each directed cut bound. -/
noncomputable section
namespace DyadicRank.StoredPad
open Finset Matrix
variable {n r d : ℕ}

def order (o : Order (Fin n)) : Order (Fin (n+n)) where
  vertices := o.vertices.map old ++ o.vertices.map extra
  nodup := by
    refine List.nodup_append.mpr ⟨List.Nodup.map old_injective o.nodup,
      List.Nodup.map extra_injective o.nodup,?_⟩
    intro x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact old_ne_extra i j
  covers := by
    ext v
    refine iff_of_true ?_ (mem_univ v)
    rw [List.mem_toFinset,List.mem_append]
    rcases cases_vertex v with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact Or.inl (List.mem_map.mpr ⟨i,Arena.covered o i,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨i,Arena.covered o i,rfl⟩)

theorem halves (o : Order (Fin n)) :
    left (order o).vertices = o.vertices.map old ∧
    right (order o).vertices = o.vertices.map extra := by
  have hl : (o.vertices.map old).length = (order o).vertices.length / 2 := by
    rw [List.length_map,Arena.length_eq,Arena.length_eq]
    omega
  exact ⟨List.take_left' (l₂ := o.vertices.map extra) hl,List.drop_left' hl⟩

theorem depth_order (o : Order (Fin n)) (hn : 0 < n) : depth (order o) = depth o + 1 := by
  simp only [depth,Arena.length_eq]
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n+n),
    show (n+n+2-1)/2 = n by omega]

theorem pull_cut (A : Mat (Fin n)) (B : Mat (Fin (n+n))) (f : Fin n → Fin (n+n))
    (hh : ∀ x y, B (f x) (f y) = A x y) (xs ys : List (Fin n)) :
    (cut B (xs.map f).toFinset (ys.map f).toFinset).rank ≤
      (cut A xs.toFinset ys.toFinset).rank := by
  have back (vs : List (Fin n)) (i : (vs.map f).toFinset) :
      ∃ x : Fin n, x ∈ vs.toFinset ∧ f x = i.val := by
    obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.mem_toFinset.mp i.property)
    exact ⟨x,List.mem_toFinset.mpr hx,he⟩
  choose u hu using back xs
  choose v hv using back ys
  have he : B.submatrix (fun i : (xs.map f).toFinset => i.val)
      (fun j : (ys.map f).toFinset => j.val) = (cut A xs.toFinset ys.toFinset).submatrix u v := by
    ext i j
    rw [submatrix_apply,submatrix_apply,cut_apply A (hu i).1 (hv j).1,← hh,
      (hu i).2,(hv j).2]
  rw [rank_cut,he]
  exact rank_submatrix_le _ _ _

theorem map_bound {A : Mat (Fin n)} {B : Mat (Fin (n+n))} (f : Fin n → Fin (n+n))
    (hh : ∀ x y, B (f x) (f y) = A x y) {vs : List (Fin n)} (h : bounded A r d vs) :
    bounded B r d (vs.map f) := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    intro hl
    rw [List.length_map] at hl
    obtain ⟨ha,hb,hx,hy⟩ := h hl
    have hf : left (vs.map f) = (left vs).map f := by rw [left,left,List.length_map,List.map_take]
    have hg : right (vs.map f) = (right vs).map f := by rw [right,right,List.length_map,List.map_drop]
    rw [hf,hg]
    exact ⟨(pull_cut A B f hh _ _).trans ha,(pull_cut A B f hh _ _).trans hb,ih hx,ih hy⟩

end DyadicRank.StoredPad
