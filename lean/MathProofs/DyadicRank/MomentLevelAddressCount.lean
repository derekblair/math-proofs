import MathProofs.DyadicRank.MomentLevelAddressCover
import MathProofs.DyadicRank.MomentLevelTraffic

/-! Preserve the raw length across the level filters on loopless
inputs. A repeated neighbor contributes once per occurrence. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Finset
open Route (Input)
variable {n : ℕ}

theorem kept_once (o : Order (Fin n)) (x y : Fin n) (hne : x ≠ y) :
    (∑ j ∈ range (depth o), if keeps o x y j then 1 else 0 : ℕ) = 1 := by
  refine Nat.le_antisymm (at_most_once o x y) ?_
  obtain ⟨j,hj,he⟩ := address_match o hne
  rw [← card_filter]
  exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,he⟩⟩

theorem row_kept_eq (o : Order (Fin n)) (x : Fin n) (ys : List (Fin n)) (hn : x ∉ ys) :
    (∑ j ∈ range (depth o), (ys.filter fun y => keeps o x y j).length) = ys.length := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hx : x ≠ y := fun e => hn (List.mem_cons.mpr (Or.inl e))
    have ht : x ∉ ys := fun e => hn (List.mem_cons.mpr (Or.inr e))
    have he (j : ℕ) :
        ((y::ys).filter fun t => keeps o x t j).length =
          (ys.filter fun t => keeps o x t j).length + (if keeps o x y j then 1 else 0) := by
      cases h : keeps o x y j <;> simp [List.filter_cons,h]
    simp only [he,sum_add_distrib,List.length_cons]
    rw [ih ht,kept_once o x y hx]

theorem total_kept_eq (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x) :
    (∑ j ∈ range (depth o), Arena.entries (layer N (address j o.vertices))) = Arena.entries N := by
  unfold Arena.entries
  rw [sum_comm]
  exact sum_congr rfl fun x _ => row_kept_eq o x (N x) (hn x)

end DyadicRank.MomentLevel
