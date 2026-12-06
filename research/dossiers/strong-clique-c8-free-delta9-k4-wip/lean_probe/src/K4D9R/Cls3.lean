module

public import K4D9R.Job
public import K4D9Q.Sound

/-!
K4D9R.Cls3 — every symmetric irreflexive graph on 3 labels is a relabelling of one of `L3all` (native, Neon review
pending).
-/

@[expose] public section
namespace K4D9R
open K4D9Q

def H3 (b0 b1 b2 : Bool) : Nat → Nat → Bool
  | 0, 1 => b0 | 1, 0 => b0 | 0, 2 => b1 | 2, 0 => b1 | 1, 2 => b2 | 2, 1 => b2 | _, _ => false

theorem cls3_bool : ∀ b0 b1 b2 : Bool, ∃ j < 4, ∃ s ∈ S3, ∀ a < 3, ∀ b < 3,
    adjR (L3all.getD j []) a b = H3 b0 b1 b2 (s.getD a 0) (s.getD b 0) := by decide +kernel

theorem cls3 (h : Nat → Nat → Bool) (hs : Sym h 3) (hi : Irr h 3) :
    ∃ j < 4, ∃ σ : Nat → Nat, Bij σ 3 ∧ ∀ a < 3, ∀ b < 3, adjR (L3all.getD j []) a b = h (σ a) (σ b) := by
  obtain ⟨j, hj, s, hs3, hiso⟩ := cls3_bool (h 0 1) (h 0 2) (h 1 2)
  obtain ⟨hlt, hinj⟩ := S3_ok s hs3
  have hH : ∀ x < 3, ∀ y < 3, H3 (h 0 1) (h 0 2) (h 1 2) x y = h x y := by
    intro x hx y hy
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;>
      simp only [H3] <;>
      first
        | rfl
        | exact (hi _ (by omega)).symm
        | exact hs _ (by omega) _ (by omega)
  refine ⟨j, hj, fun a => s.getD a 0, ⟨hlt, hinj⟩, fun a ha b hb => ?_⟩
  rw [hiso a ha b hb, hH _ (hlt a ha) _ (hlt b hb)]

end K4D9R
end
