import MathProofs.DyadicRank.StoredPadOrder

/-! The two new sibling rectangles are outer products. Everything
under the right child vanishes, including when its anchor is present. -/
noncomputable section
namespace DyadicRank.StoredPad
open Matrix
open Route (Input)
open Sparse (host)
variable {n r : ℕ} {N : Input n}

theorem root_cuts (N : Input n) (a : Fin n) (vs : List (Fin n)) :
    let B := host (hostList N a)
    let s := (vs.map old).toFinset
    let t := (vs.map extra).toFinset
    (cut B s t).rank ≤ 1 ∧ (cut B t s).rank ≤ 1 := by
  let B := host (hostList N a)
  let s := (vs.map old).toFinset
  let t := (vs.map extra).toFinset
  let u : s → ℚ := fun _ => 1
  let v : t → ℚ := fun j => if j.val = extra a then 1 else 0
  have hf : B.submatrix (fun i : s => i.val) (fun j : t => j.val) = vecMulVec u v := by
    ext i j
    obtain ⟨x,_,hx⟩ := List.mem_map.mp (List.mem_toFinset.mp i.property)
    obtain ⟨y,_,hy⟩ := List.mem_map.mp (List.mem_toFinset.mp j.property)
    simp only [B,host,submatrix_apply,of_apply,vecMulVec_apply,u,v,← hx,← hy,
      old_extra,extra_injective.eq_iff,one_mul]
  have hb : B.submatrix (fun j : t => j.val) (fun i : s => i.val) = vecMulVec v u := by
    ext j i
    obtain ⟨x,_,hx⟩ := List.mem_map.mp (List.mem_toFinset.mp i.property)
    obtain ⟨y,_,hy⟩ := List.mem_map.mp (List.mem_toFinset.mp j.property)
    simp only [B,host,submatrix_apply,of_apply,vecMulVec_apply,u,v,← hx,← hy,
      extra_old,extra_injective.eq_iff,mul_one]
  change (cut B s t).rank ≤ 1 ∧ (cut B t s).rank ≤ 1
  rw [rank_cut,rank_cut,hf,hb]
  exact ⟨rank_vecMulVec_le _ _,rank_vecMulVec_le _ _⟩

theorem zero_bound (d : ℕ) (vs : List (Fin n)) : bounded (0 : Mat (Fin n)) r d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    intro _
    exact ⟨by simp [cut],by simp [cut],ih _,ih _⟩

theorem rank_bound (o : Order (Fin n)) (a : Fin n) (hr : 1 ≤ r)
    (ha : bounded (host N) r (depth o) o.vertices) :
    bounded (host (hostList N a)) r (depth (order o)) (order o).vertices := by
  rw [depth_order o (Nat.zero_lt_of_lt a.isLt)]
  intro _
  rw [(halves o).1,(halves o).2]
  obtain ⟨hf,hb⟩ := root_cuts N a o.vertices
  refine ⟨hf.trans hr,hb.trans hr,map_bound old ?_ ha,map_bound extra ?_ (zero_bound _ _)⟩
  · intro x y
    simp [host,old_old]
  · intro x y
    simp [host,extra_extra]

end DyadicRank.StoredPad
