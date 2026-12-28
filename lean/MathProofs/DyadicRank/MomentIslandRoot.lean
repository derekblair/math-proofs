import MathProofs.DyadicRank.MomentIslandRank
import MathProofs.DyadicRank.MomentIslandRows

/-! Make the colour table directly from the right half of the
supplied order. Both the row and rank hypotheses can then be
stated on the original input. -/
noncomputable section
namespace DyadicRank.MomentIsland
open Finset
open Route (Input)
open Sparse (host)
variable {n r : ℕ} {N : Input n}

def side (o : Order (Fin n)) := Route.member (Route.mask (right o.vertices))

theorem side_iff (o : Order (Fin n)) (x : Fin n) :
    side o x = true ↔ x ∈ right o.vertices :=
  Route.mask_mem _ _

theorem side_cost (o : Order (Fin n)) :
    (Route.mask (right o.vertices)).cost ≤ n * Route.step n := by
  refine (Route.pack_cost (fun _ => true) (right o.vertices)).trans (Nat.mul_le_mul_right _ ?_)
  rw [right,List.length_drop,Arena.length_eq]
  exact Nat.sub_le _ _

theorem side_left (o : Order (Fin n)) : ∀ x ∈ left o.vertices, side o x = false := by
  intro x hx
  cases h : side o x with
  | false => rfl
  | true =>
    exact (disjoint_left.mp (shores o.nodup).2.2 (List.mem_toFinset.mpr hx)
      (List.mem_toFinset.mpr ((side_iff o x).mp h))).elim

theorem side_right (o : Order (Fin n)) : ∀ x ∈ right o.vertices, side o x = true :=
  fun x => (side_iff o x).mpr

theorem side_test_iff (o : Order (Fin n)) (N : Input n) :
    test N (side o) = true ↔
      (∀ x ∈ left o.vertices, ∀ y ∈ right o.vertices, y ∉ N x) ∧
      (∀ x ∈ right o.vertices, ∀ y ∈ left o.vertices, y ∉ N x) := by
  rw [test_iff]
  constructor
  · intro hc
    constructor
    · intro x hx y hy he
      exact Bool.false_ne_true ((side_left o x hx).symm.trans ((hc x y he).trans (side_right o y hy)))
    · intro x hx y hy he
      exact Bool.false_ne_true ((side_left o y hy).symm.trans ((hc x y he).symm.trans (side_right o x hx)))
  · rintro ⟨hl,hr⟩ x y he
    have split_at (a : Fin n) : a ∈ left o.vertices ∨ a ∈ right o.vertices := by
      rw [← List.mem_append,join]
      exact o.mem a
    rcases split_at x with hx | hx <;> rcases split_at y with hy | hy
    · exact (side_left o x hx).trans (side_left o y hy).symm
    · exact (hl x hx y hy he).elim
    · exact (hr x hx y hy he).elim
    · exact (side_right o x hx).trans (side_right o y hy).symm

theorem side_rows (o : Order (Fin n)) :
    (univ.filter fun x => side o x = false) = (left o.vertices).toFinset := by
  ext x
  simp only [mem_filter,mem_univ,true_and,List.mem_toFinset]
  refine ⟨fun h => ?_,side_left o x⟩
  have hx := o.mem x
  rw [← join o.vertices,List.mem_append] at hx
  exact hx.resolve_right fun hr => Bool.false_ne_true (h.symm.trans (side_right o x hr))

theorem side_rank (o : Order (Fin n)) (hc : Closed N (side o))
    (hr : bounded (host N) r (depth o - 1) (right o.vertices)) :
    bounded (host (part N (side o) true)) r (depth o) o.vertices := by
  cases h : depth o with
  | zero => trivial
  | succ d =>
    rw [h] at hr
    exact bounded_right hc (side_left o) hr

end DyadicRank.MomentIsland
