import MathProofs.HasseJump.AnchorItems
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-! # A bijection from anchors, roots and their labelled predecessors -/

namespace HasseJump.AnchorOrder.Family
variable {K m : ℕ} {E : Type} (F : Family K E) (r : E ≃ Fin m) (p T : ℕ)

def index : Fin K ⊕ E → Fin (cutoff (F.data r p T))
  | .inl i => ⟨i.val,by rw [cutoff_data]; omega⟩
  | .inr e => ⟨K + (r e).val,by rw [cutoff_data]; exact Nat.add_lt_add_left (r e).isLt K⟩

theorem index_bijective : Function.Bijective (F.index r p T) := by
  constructor
  · rintro (i|e) (j|f) eq
    · have values := congrArg Fin.val eq
      exact congrArg Sum.inl (Fin.ext values)
    · have h : i.val = K + (r f).val := congrArg Fin.val eq
      omega
    · have h : K + (r e).val = j.val := congrArg Fin.val eq
      omega
    · have h : K + (r e).val = K + (r f).val := congrArg Fin.val eq
      exact congrArg Sum.inr (r.injective (Fin.ext (Nat.add_left_cancel h)))
  · intro i
    by_cases h : i.val < K
    · exact ⟨.inl ⟨i.val,h⟩,Fin.ext rfl⟩
    · have bound : i.val < K + m := lt_of_lt_of_eq i.isLt (F.cutoff_data r p T)
      obtain ⟨e,he⟩ := r.surjective ⟨i.val-K,by omega⟩
      refine ⟨.inr e,Fin.ext ?_⟩
      change K + (r e).val = i.val
      rw [he]
      exact Nat.add_sub_of_le (Nat.le_of_not_lt h)

noncomputable def key := Equiv.ofBijective _ (F.index_bijective r p T)

variable [Fintype E]

noncomputable def children : Fin K ⊕ E → ℕ
  | .inl i => (F.pad p T i.val).toNat
  | .inr e => F.d e - 1

abbrev Label := (Fin K ⊕ E) ⊕ (Σ a, Fin (F.children p T a))

theorem fiber_size (a : Fin K ⊕ E) :
    Fintype.card (Fiber (F.data r p T).2.2 (F.key r p T a).val) = F.children p T a := by
  rw [fiber_card]
  cases a with
  | inl i =>
    exact (dummy_count (F.request r p T) i).trans (F.padding_at r p T i)
  | inr e =>
    have h : K + (r e).val < cutoff (expand (F.request r p T)) := (F.index r p T (.inr e)).isLt
    change (((expand (F.request r p T)).2.2).filter
      fun v => decide (v = K + (r e).val)).length = F.d e - 1
    rw [owner_frequency,ite_eq_left h,amount,show (F.request r p T).1 = K from rfl,
      decide_eq_false (show ¬ K + (r e).val < K by omega),Bool.cond_false,
      Nat.add_sub_cancel_left]
    exact congrArg (fun t : Item => t.2.2 - 1) (F.row_at r p T e)

noncomputable def slots (a : Fin K ⊕ E) :
    Fin (F.children p T a) ≃ Fiber (F.data r p T).2.2 (F.key r p T a).val :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (F.fiber_size r p T a).symm)

noncomputable def labels : F.Label p T ≃ Fin (size (F.data r p T)) :=
  Equiv.ofBijective _ (address_bijective (F.key r p T) (F.slots r p T)
    (owner_valid (F.request r p T)))

theorem label_card : Fintype.card (F.Label p T) = size (F.data r p T) :=
  (Fintype.card_congr (F.labels r p T)).trans (Fintype.card_fin _)

end HasseJump.AnchorOrder.Family
