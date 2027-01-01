import MathProofs.DyadicRank.MomentTraceCuts
import MathProofs.DyadicRank.MomentTraceCap

/-! The image defining slates forgets all inactive coordinates.
Count the remaining coordinates, even when the active set is much
smaller than the original pattern. -/
noncomputable section
namespace DyadicRank.MomentTrace
open Finset MomentShore
variable {V I : Type} [DecidableEq V] [DecidableEq I] [Fintype I]
variable {N : V → List V} {s t : Finset V} {q a : ℕ}

theorem active_bound (N : V → List V) (s t : Finset V) (B C : Finset I) :
    (slates N s t B C).card ≤ (colors N s t B C).card ^ (B ∪ C).card := by
  let f (u : I → Finset V) (i : ↥(B ∪ C)) := u i.val
  let D := colors N s t B C
  let X := univ.image fun u : ↥(B ∪ C) → ↥D => fun i => (u i).val
  calc
    _ ≤ X.card := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro u hu
        obtain ⟨g,_,rfl⟩ := mem_image.mp hu
        refine mem_image.mpr ⟨fun i => g i.val,mem_univ _,?_⟩
        funext i
        simp only [f,ite_eq_left i.property]
      · intro u hu w hw he
        funext i
        by_cases hi : i ∈ B ∪ C
        · exact congrFun he ⟨i,hi⟩
        · exact (inactive hu hi).trans (inactive hw hi).symm
    _ ≤ Fintype.card (↥(B ∪ C) → ↥D) := card_image_le.trans_eq (card_univ)
    _ = _ := by rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]

theorem active_fan (h : (rows N s t).card ≤ q) (g : (rows N t s).card ≤ q)
    (B C : Finset I) (ha : (B ∪ C).card = a+1) (hp : 0 < a) :
    (slates N s t B C).card ≤ factor q a := by
  refine (active_bound _ _ _ _ _).trans ?_
  rw [ha,factor,extra,ite_eq_right (Nat.ne_of_gt hp)]
  refine Nat.pow_le_pow_left ?_ _
  unfold colors
  split
  · rw [card_singleton]
    omega
  · exact (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_union_le _ _).trans (Nat.add_le_add h g)))

end DyadicRank.MomentTrace
