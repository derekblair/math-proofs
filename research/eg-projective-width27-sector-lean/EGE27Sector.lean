import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

namespace EGE27Sector

/-- A projection of one vertex to the linear segment. The depth is the
length of its available path to the indicated seat. -/
structure Foot (n : ℕ) where
  seat : Fin n
  depth : ℕ
  depth_le : depth ≤ 2

namespace Foot

def deck {n : ℕ} (x y : Foot n) : ℕ :=
  x.depth + Nat.dist x.seat.val y.seat.val + y.depth

/-- Saturation at 27 forces all three contributions to their maxima. -/
theorem saturates {n : ℕ} (hn : n ≤ 24) (x y : Foot n) (h : 27 ≤ x.deck y) :
    n = 24 ∧ x.depth = 2 ∧ y.depth = 2 ∧
      ((x.seat.val = 0 ∧ y.seat.val = 23) ∨
       (x.seat.val = 23 ∧ y.seat.val = 0)) := by
  have hx := x.seat.isLt
  have hy := y.seat.isLt
  have hdx := x.depth_le
  have hdy := y.depth_le
  unfold deck at h
  by_cases hxy : x.seat.val ≤ y.seat.val
  · rw [Nat.dist_eq_sub_of_le hxy] at h
    omega
  · have hyx : y.seat.val ≤ x.seat.val := by omega
    rw [Nat.dist_eq_sub_of_le_right hyx] at h
    omega

theorem exact_deck {n : ℕ} (hn : n ≤ 24) (x y : Foot n) (h : 27 ≤ x.deck y) :
    x.deck y = 27 ∧ Nat.dist x.seat.val y.seat.val = 23 := by
  obtain ⟨_,hx,hy,hxy | hxy⟩ := saturates hn x y h <;>
    simp [deck, hx, hy, hxy.1, hxy.2] <;> decide

/-- With nonempty sets of available feet, every permitted cross-pair
must pass the same deck test. All projections of a given endpoint then
use a single extreme seat, and the two endpoints use opposite seats. -/
theorem all_feet_opposite {n : ℕ} {α β : Type*} [Nonempty α] [Nonempty β]
    (hn : n ≤ 24) (f : α → Foot n) (g : β → Foot n)
    (h : ∀ i j, 27 ≤ (f i).deck (g j)) :
    n = 24 ∧
      (((∀ i, (f i).seat.val = 0 ∧ (f i).depth = 2) ∧
        (∀ j, (g j).seat.val = 23 ∧ (g j).depth = 2)) ∨
       ((∀ i, (f i).seat.val = 23 ∧ (f i).depth = 2) ∧
        (∀ j, (g j).seat.val = 0 ∧ (g j).depth = 2))) := by
  obtain ⟨i₀⟩ := ‹Nonempty α›
  obtain ⟨j₀⟩ := ‹Nonempty β›
  obtain ⟨he,_,_,h₀ | h₀⟩ := saturates hn (f i₀) (g j₀) (h i₀ j₀)
  · refine ⟨he, Or.inl ⟨?_,?_⟩⟩
    · intro i
      obtain ⟨_, hd, _, hh | hh⟩ := saturates hn (f i) (g j₀) (h i j₀) <;> omega
    · intro j
      obtain ⟨_, _, hd, hh | hh⟩ := saturates hn (f i₀) (g j) (h i₀ j) <;> omega
  · refine ⟨he, Or.inr ⟨?_,?_⟩⟩
    · intro i
      obtain ⟨_, hd, _, hh | hh⟩ := saturates hn (f i) (g j₀) (h i j₀) <;> omega
    · intro j
      obtain ⟨_, _, hd, hh | hh⟩ := saturates hn (f i₀) (g j) (h i₀ j) <;> omega

/-- If the left foot-to-seat projection is injective, deck constraints
for all choices leave at most one available left foot. -/
theorem left_choice_subsingleton {n : ℕ} {α β : Type*} [Nonempty α] [Nonempty β]
    (hn : n ≤ 24) (f : α → Foot n) (g : β → Foot n)
    (hf : Function.Injective (fun i => (f i).seat))
    (h : ∀ i j, 27 ≤ (f i).deck (g j)) : Subsingleton α := by
  constructor
  intro i j
  apply hf
  apply Fin.ext
  obtain ⟨_,hf0 | hf0⟩ := all_feet_opposite hn f g h <;>
    exact ((hf0.1 i).1).trans ((hf0.1 j).1).symm

/-- The feet of the two ends of one off-rim edge are consecutive along
the segment. If each of those ends is matched to an end of the opposing
edge, two lower bounds of 27 cannot both hold. -/
theorem hexagon_obstruction {n : ℕ} (hn : n ≤ 24)
    (x₁ x₂ y₁ y₂ : Foot n) (hcon : Nat.dist x₁.seat.val x₂.seat.val = 1)
    (h₁ : 27 ≤ x₁.deck y₁) (h₂ : 27 ≤ x₂.deck y₂) : False := by
  obtain ⟨_,_,_,ha | ha⟩ := saturates hn x₁ y₁ h₁ <;>
    obtain ⟨_,_,_,hb | hb⟩ := saturates hn x₂ y₂ h₂ <;>
    norm_num [Nat.dist, ha.1, hb.1] at hcon

end Foot
end EGE27Sector
