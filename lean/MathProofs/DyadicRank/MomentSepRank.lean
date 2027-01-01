import MathProofs.DyadicRank.MomentSepCostGlobal

/-! On disjoint shores, restoring a set of universal vertices
adds two rectangles. Hub rows cover every retained column.
Among ordinary rows, only the hub columns need restoration. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset Matrix
open MomentIsland (part mem_part)
open MomentJoint (Universal)
open MomentTwin (Undirected)
open Route (Input)
open Sparse (host)
variable {n l d : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Fin n → Bool}
  {b : Bool} {vs : List (Fin n)}

def mark (U : Finset (Fin n)) (x : Fin n) : ℚ := if x ∈ U then 1 else 0

theorem restore_entry (hu : Undirected N) (hh : ∀ x ∈ S, Universal N x)
    (hc : Closed N S f) (b : Bool) {x y : Fin n} (hne : x ≠ y) :
    host (side N S f b) x y = host (part (erase N S) f b) x y +
      mark S x * mark (covered S f b) y + mark (active S f b) x * mark S y := by
  by_cases hx : x ∈ S
  · simp [host,mem_side,mem_part,MomentSep.erase,mark,covered,active,hx,hh x hx y hne.symm]
  by_cases hy : y ∈ S
  · have hm := (hu y x).mp (hh y hy x hne)
    simp [host,mem_side,mem_part,MomentSep.erase,mark,active,hx,hy,hm]
  by_cases hm : y ∈ N x
  · simp [host,mem_side,mem_part,MomentSep.erase,mark,hx,hy,hm,hc x y hm hx hy]
  · simp [host,mem_side,mem_part,MomentSep.erase,mark,hx,hy,hm]

theorem outer_step {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℚ)
    (u : I → ℚ) (v : J → ℚ) : (A + vecMulVec u v).rank ≤ A.rank + 1 := by
  have hs : (A + vecMulVec u v).rank ≤ A.rank + (vecMulVec u v).rank := by
    rw [Matrix.rank,Matrix.rank,Matrix.rank,Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  exact hs.trans (Nat.add_le_add_left (rank_vecMulVec_le u v) _)

theorem restore_cut (hu : Undirected N) (hh : ∀ x ∈ S, Universal N x)
    (hc : Closed N S f) {s t : Finset (Fin n)} (hd : Disjoint s t)
    (hr : (cut (host (part (erase N S) f b)) s t).rank ≤ l) :
    (cut (host (side N S f b)) s t).rank ≤ l+2 := by
  rw [rank_cut] at hr ⊢
  let A := (host (part (erase N S) f b)).submatrix (fun i : s => i.val) (fun j : t => j.val)
  let u := fun i : s => mark S i.val
  let v := fun j : t => mark (covered S f b) j.val
  let w := fun i : s => mark (active S f b) i.val
  let z := fun j : t => mark S j.val
  have he : (host (side N S f b)).submatrix (fun i : s => i.val) (fun j : t => j.val) =
      A + vecMulVec u v + vecMulVec w z := by
    ext i j
    have hne : i.val ≠ j.val :=
      fun e => disjoint_left.mp hd i.property (e.symm ▸ j.property)
    exact restore_entry hu hh hc b hne
  rw [he]
  exact (outer_step _ w z).trans (Nat.succ_le_succ
    ((outer_step A u v).trans (Nat.succ_le_succ hr)))

theorem restore_rank (hu : Undirected N) (hh : ∀ x ∈ S, Universal N x)
    (hc : Closed N S f) (hv : vs.Nodup)
    (hr : bounded (host (part (erase N S) f b)) l d vs) :
    bounded (host (side N S f b)) (l+2) d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    intro hs
    obtain ⟨ha,hb,hl,ht⟩ := hr hs
    obtain ⟨hx,hy,hd⟩ := shores hv
    exact ⟨restore_cut hu hh hc hd ha,restore_cut hu hh hc hd.symm hb,ih hx hl,ih hy ht⟩

end DyadicRank.MomentSep
