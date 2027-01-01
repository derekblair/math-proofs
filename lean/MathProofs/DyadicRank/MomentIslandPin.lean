import MathProofs.DyadicRank.MomentIsland
import MathProofs.DyadicRank.PinnedRoles

/-! A single middle connects the endpoint roles. Every other
middle has the same colour as the first endpoint. Restricting
to the colour of a pin thus preserves each summand at that pin. -/
noncomputable section
namespace DyadicRank.MomentIsland
open Finset
open Route (Input)
open Sieve.Pinned
variable {n p : ℕ} {N : Input n} {f : Fin n → Bool}

theorem colour (hc : Closed N f) (hp : 0 < p) (x y : Fin n) (g : Fin p → Fin n)
    (h : ∀ j, g j ∈ N x ∧ y ∈ N (g j)) (i : Role p) :
    f x = f (imageOf x y g i) := by
  cases i with
  | inl b =>
    cases b
    · rfl
    · obtain ⟨hl,hr⟩ := h ⟨0,hp⟩
      exact (hc _ _ hl).trans (hc _ _ hr)
  | inr j => exact hc _ _ (h j).1

theorem summand_eq (hc : Closed N f) (hp : 0 < p) (w : Rows n p) (i : Role p)
    (x y : Fin n) (g : Fin p → Fin n) :
    summand (part N f (f (imageOf x y g i))) w x y g = summand N w x y g := by
  let B := part N f (f (imageOf x y g i))
  have hm (u v : Fin n) : v ∈ B u ↔ v ∈ N u ∧ f u = f (imageOf x y g i) :=
    mem_part N f (f (imageOf x y g i)) u v
  have he : (∀ j, g j ≠ x ∧ g j ≠ y ∧ g j ∈ B x ∧ y ∈ B (g j)) ↔
      (∀ j, g j ≠ x ∧ g j ≠ y ∧ g j ∈ N x ∧ y ∈ N (g j)) := by
    constructor
    · intro h j
      obtain ⟨hx,hy,hl,hr⟩ := h j
      exact ⟨hx,hy,((hm x (g j)).mp hl).1,((hm (g j) y).mp hr).1⟩
    · intro h j
      have ht := colour hc hp x y g (fun k => (h k).2.2) i
      obtain ⟨hx,hy,hl,hr⟩ := h j
      exact ⟨hx,hy,(hm x (g j)).mpr ⟨hl,ht⟩,
        (hm (g j) y).mpr ⟨hr,(hc _ _ hl).symm.trans ht⟩⟩
  change summand B w x y g = summand N w x y g
  simp only [summand,he]

theorem entry_eq (hc : Closed N f) (hp : 0 < p) (w : Rows n p) (i : Role p) (a : Fin n) :
    entry (part N f (f a)) w i a = entry N w i a := by
  unfold entry
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun g _ => ?_
  by_cases h : imageOf x y g i = a
  · rw [ite_eq_left h,ite_eq_left h,← h]
    exact summand_eq hc hp w i x y g
  · rw [ite_eq_right h,ite_eq_right h]

end DyadicRank.MomentIsland
