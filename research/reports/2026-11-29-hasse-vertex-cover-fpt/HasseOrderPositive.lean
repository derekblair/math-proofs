import HasseOrderVisits
import HasseEvaluation

/-! Every surviving order has a positive coefficient. In particular,
zero is impossible in the final division on a production call. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT Odometer

theorem Points.fixedNat_pos (I : Input) (j : ℕ) (hv : Loop.valid I j = true) :
    0 < Ctrl.fixedNat (Points.order I j) := by
  have compat := (Loop.valid_iff I j).mp hv
  rw [violations_nil] at compat
  have ok : (Points.order I j).Pairwise (fun a b => ¬ b < a) :=
    pick_pairwise (Exec.core I) (compat.imp fun h => h.2)
  have perm : (Points.order I j).Perm (chosen I).toList :=
    (pick_perm _ (core_nodup I) (Loop.tuple_nodup hv) (Loop.tuple_lt I j)
      (Loop.length_tuple I j)).trans (Exec.core_perm I)
  have nd := perm.nodup_iff.mpr (chosen I).nodup_toList
  have hit : ∀ ⦃a b : Vertex I⦄, a ⋖ b → a ∈ Points.order I j ∨ b ∈ Points.order I j := by
    intro a b edge
    rw [perm.mem_iff, perm.mem_iff, Finset.mem_toList, Finset.mem_toList]
    exact chosen_cover I edge
  have eq := Ctrl.fixedNat_eq (Points.order I j)
  rw [Exec.fixed_eq, fixed_solve _ nd hit ok] at eq
  rw [Nat.cast_injective (R := ℚ) eq]
  exact Loop.fixedExt_pos _ nd ok

theorem Points.interpNat_pos (I : Input) (j : ℕ) (hv : Loop.valid I j = true) :
    0 < Cons.interpNat (Points.order I j) := by
  have pos := Points.fixedNat_pos I j hv
  rw [Cons.fixedNat_interpNat] at pos
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad, zero_mul] at pos
  exact (lt_irrefl _ pos)

theorem Loop.visits_le_count (I : Input) : (Exec.candidates I).card ≤ count I := by
  rw [← Loop.visits_eq, ← Ctrl.terms_eq]
  refine Finset.sum_le_sum fun j _ => ?_
  cases hv : Loop.valid I j with
  | false => exact le_rfl
  | true => exact Points.fixedNat_pos I j hv

end HasseCounting.Stack
