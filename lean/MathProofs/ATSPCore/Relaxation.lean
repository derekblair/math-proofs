import MathProofs.ATSPCore.Splice
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! The minimum over connected assignments is the tour optimum.
Forbidden endpoints may be specified independently for each port.
Direct arcs can include outside arcs and exceptional core prices. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type}

structure Network (V I : Type) where
  direct : V → V → Prop
  price : V → V → ℤ
  emit : V → I → Prop
  accept : I → V → Prop
  F : V → I → ℤ
  K : I → V → ℤ

variable (N : Network V I)

def Network.allowed (x y : V) : Option I → Prop
  | none => N.direct x y
  | some i => N.emit x i ∧ N.accept i y

def Network.charge (x y : V) : Option I → ℤ
  | none => N.price x y
  | some i => N.F x i + N.K i y

/-- Exactly the pointwise minimum condition on physical off-diagonal arcs. -/
def Network.represents (w : V → V → ℤ) :=
  ∀ u v, u ≠ v →
    (∃ j, N.allowed u v j ∧ N.charge u v j = w u v) ∧
    ∀ j, N.allowed u v j → w u v ≤ N.charge u v j

def Network.valid (mark : V → Option I) (σ : Perm V) :=
  ∀ x, N.allowed x (σ x) (mark x)

variable [Fintype V]
def Network.total (mark : V → Option I) (σ : Perm V) :=
  ∑ x, N.charge x (σ x) (mark x)

def tourCost (w : V → V → ℤ) (σ : Perm V) := ∑ x, w x (σ x)

lemma shifts (w : V → V → ℤ) (f g : V → ℤ) (σ : Perm V) :
    tourCost (fun x y => w x y + f x + g y) σ =
      tourCost w σ + ∑ x, f x + ∑ y, g y := by
  simp only [tourCost,sum_add_distrib,Equiv.sum_comp σ g]

variable {N} {mark : V → Option I} {σ : Perm V} {x y : V}

omit [Fintype V] in
lemma Network.valid_swap (h : N.valid mark σ) (hs : Shared mark x y) :
    N.valid mark (σ * swap x y) := by
  obtain ⟨i,hx,hy⟩ := hs
  have a := h x
  have b := h y
  rw [hx,allowed] at a
  rw [hy,allowed] at b
  intro v
  rw [Perm.mul_apply]
  by_cases he : v = x
  · subst v
    rw [swap_apply_left,hx,allowed]
    exact ⟨a.1,b.2⟩
  by_cases hf : v = y
  · subst v
    rw [swap_apply_right,hy,allowed]
    exact ⟨b.1,a.2⟩
  rw [swap_apply_of_ne_of_ne he hf]
  exact h v

lemma Network.total_swap (N : Network V I) (σ : Perm V) (hs : Shared mark x y) :
    N.total mark (σ * swap x y) = N.total mark σ := by
  obtain ⟨i,hx,hy⟩ := hs
  let f := fun u => N.K i (σ u)
  suffices hh : N.total mark (σ * swap x y) + ∑ u, f u =
      N.total mark σ + ∑ u, f (swap x y u) by
    rw [Equiv.sum_comp (swap x y) f] at hh
    exact add_right_cancel hh
  unfold total
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [Perm.mul_apply]
  by_cases he : v = x
  · subst v
    rw [hx,charge,charge]
    unfold f
    ring
  by_cases hf : v = y
  · subst v
    rw [hy,charge,charge]
    unfold f
    ring
  rw [swap_apply_of_ne_of_ne he hf]

variable {w : V → V → ℤ} [Nontrivial V]

theorem lift_tour (hw : N.represents w) (ht : Tour σ) :
    ∃ mark, N.valid mark σ ∧ Connected mark σ ∧ N.total mark σ = tourCost w σ := by
  choose m hm he using fun x => (hw x (σ x) (ht.no_loop x).symm).1
  exact ⟨m,hm,fun S h _ => ht S h,sum_congr rfl (fun x _ => he x)⟩

theorem realize (hw : N.represents w) (hv : N.valid mark σ) (hc : Connected mark σ) :
    ∃ τ : Perm V, Tour τ ∧ tourCost w τ ≤ N.total mark σ := by
  let P := fun π => N.valid mark π ∧ N.total mark π = N.total mark σ
  have step : ∀ π, P π → ∀ x y, Shared mark x y → P (π * swap x y) := by
    intro π hp x y hs
    exact ⟨Network.valid_swap hp.1 hs,(N.total_swap π hs).trans hp.2⟩
  obtain ⟨τ,ht,ha,he⟩ := splice step σ ⟨hv,rfl⟩ hc
  refine ⟨τ,ht,?_⟩
  rw [← he]
  exact sum_le_sum fun u _ => (hw u (τ u) (ht.no_loop u).symm).2 (mark u) (ha u)

/-- Equality of the lower level sets gives exact optimization for all
integer thresholds, without requiring the cheapest assignment to use
a minimizing port on each arc. -/
theorem exact_relaxation (hw : N.represents w) (z : ℤ) :
    (∃ τ : Perm V, Tour τ ∧ tourCost w τ ≤ z) ↔
    ∃ (mark : V → Option I) (σ : Perm V),
      N.valid mark σ ∧ Connected mark σ ∧ N.total mark σ ≤ z := by
  constructor
  · rintro ⟨τ,ht,hl⟩
    obtain ⟨m,hv,hc,he⟩ := lift_tour hw ht
    exact ⟨m,τ,hv,hc,he.trans_le hl⟩
  · rintro ⟨m,σ,hv,hc,hl⟩
    obtain ⟨τ,ht,he⟩ := realize hw hv hc
    exact ⟨τ,ht,he.trans hl⟩

end ATSPCore
