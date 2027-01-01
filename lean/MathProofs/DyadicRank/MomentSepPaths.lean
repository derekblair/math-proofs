import MathProofs.DyadicRank.MomentSep

/-! Only length-two paths between the selected endpoints matter.
This handles even a separator containing every middle vertex. -/
namespace DyadicRank.MomentSep
open Route (Input)
variable {n : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Fin n → Bool} {b : Bool}

abbrev Flag (n : ℕ) := Fin n → Bool

def allV : Flag n := fun _ => true
def hub (S : Finset (Fin n)) : Flag n := fun x => decide (x ∈ S)
def away (S : Finset (Fin n)) : Flag n := fun x => decide (x ∉ S)
def outer (S : Finset (Fin n)) (f : Flag n) (b : Bool) : Flag n :=
  fun x => decide (x ∉ S ∧ f x = b)
def inner (S : Finset (Fin n)) (f : Flag n) (b : Bool) : Flag n :=
  fun x => decide (x ∈ S ∨ f x = b)

def Paths (N G : Input n) (a c : Flag n) :=
  ∀ x y, a x = true → c y = true → ∀ z, (z ∈ G x ∧ y ∈ G z) ↔ (z ∈ N x ∧ y ∈ N z)

theorem between_hubs (N : Input n) (S : Finset (Fin n)) :
    Paths N (star N S) (hub S) (hub S) := by
  intro x y hx hy z
  simp only [hub,decide_eq_true_eq] at hx hy
  simp [mem_star,hx,hy]

theorem across (hc : Closed N S f) (b : Bool) :
    Paths N (star N S) (outer S f b) (outer S f (!b)) := by
  intro x y hx hy z
  simp only [outer,decide_eq_true_eq] at hx hy
  rw [mem_star,mem_star]
  refine ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h => ?_⟩
  have hz : z ∈ S := by
    by_contra he
    have ht := (hc x z h.1 hx.1 he).trans (hc z y h.2 he hy.1)
    rw [hx.2,hy.2] at ht
    cases b <;> simp at ht
  exact ⟨⟨h.1,Or.inr hz⟩,h.2,Or.inl hz⟩

theorem from_hub (hc : Closed N S f) (b : Bool) :
    Paths N (side N S f b) (hub S) (outer S f b) := by
  intro x y hx hy z
  simp only [hub,outer,decide_eq_true_eq] at hx hy
  rw [mem_side,mem_side]
  refine ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h => ?_⟩
  have hz : z ∈ S ∨ f z = b := by
    by_cases he : z ∈ S
    · exact Or.inl he
    · exact Or.inr <| (hc z y h.2 he hy.1).trans hy.2
  exact ⟨⟨h.1,Or.inl hx,hz⟩,h.2,hz,Or.inr hy.2⟩

theorem from_outer (hc : Closed N S f) (b : Bool) :
    Paths N (side N S f b) (outer S f b) (inner S f b) := by
  intro x y hx hy z
  simp only [outer,inner,decide_eq_true_eq] at hx hy
  rw [mem_side,mem_side]
  refine ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h => ?_⟩
  have hz : z ∈ S ∨ f z = b := by
    by_cases he : z ∈ S
    · exact Or.inl he
    · exact Or.inr <| (hc x z h.1 hx.1 he).symm.trans hx.2
  exact ⟨⟨h.1,Or.inr hx.2,hz⟩,h.2,hz,hy⟩

end DyadicRank.MomentSep
