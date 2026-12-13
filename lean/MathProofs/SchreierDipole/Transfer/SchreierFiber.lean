import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-! Right-coset charts, and transport across an arbitrary labelled edge.
The stabilizer need not be normal. -/

/- Adapted from the PR 155 checkpoint SchreierFiber.lean. -/
namespace SchreierDipole.Transfer
namespace MetabelianSchreier

variable {G : Type*} [Group G]

def RC (H : Subgroup G) := Quotient (QuotientGroup.rightRel H)

def mk (H : Subgroup G) (g : G) : RC H :=
  Quotient.mk (QuotientGroup.rightRel H) g

theorem mk_eq (H : Subgroup G) (a b : G) :
    mk H a = mk H b ↔ b * a⁻¹ ∈ H := by
  exact Quotient.eq.trans QuotientGroup.rightRel_apply

def proj (H B : Subgroup G) (hHB : H ≤ B) : RC H → RC B :=
  Quotient.map id (fun _ _ h =>
    (QuotientGroup.rightRel_apply).mpr (hHB ((QuotientGroup.rightRel_apply).mp h)))

@[simp] theorem proj_mk (H B : Subgroup G) (hHB : H ≤ B) (x : G) :
    proj H B hHB (mk H x) = mk B x := rfl

def right (H : Subgroup G) (g : G) : RC H → RC H :=
  Quotient.map (fun x => x * g) (fun x y h => by
    apply (QuotientGroup.rightRel_apply).mpr
    have he : (y*g) * (x*g)⁻¹ = y*x⁻¹ := by group
    rw [he]
    exact (QuotientGroup.rightRel_apply).mp h)

@[simp] theorem right_mk (H : Subgroup G) (g x : G) :
    right H g (mk H x) = mk H (x*g) := rfl

def cap (H A : Subgroup G) : Subgroup A := H.comap A.subtype

def chart (H A : Subgroup G) (r : G) : RC (cap H A) → RC H :=
  Quotient.map (fun a : A => (a : G)*r) (fun x y h => by
    apply (QuotientGroup.rightRel_apply).mpr
    have he : ((y:G)*r) * ((x:G)*r)⁻¹ = (y:G)*(x:G)⁻¹ := by group
    rw [he]
    have hh : y*x⁻¹ ∈ cap H A := (QuotientGroup.rightRel_apply).mp h
    exact hh)

@[simp] theorem chart_mk (H A : Subgroup G) (r : G) (a : A) :
    chart H A r (mk (cap H A) a) = mk H ((a:G)*r) := rfl

theorem chart_injective (H A : Subgroup G) (r : G) : Function.Injective (chart H A r) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  have hh : ((y:G)*r) * ((x:G)*r)⁻¹ ∈ H := (mk_eq H _ _).mp h
  have he : ((y:G)*r) * ((x:G)*r)⁻¹ = (y:G)*(x:G)⁻¹ := by group
  apply (mk_eq (cap H A) x y).mpr
  rw [he] at hh
  exact hh

/-- A right-coset chart parametrizes exactly one fiber over B, provided
    every element of B is a product from H and A. -/
theorem chart_range_iff (H A B : Subgroup G) (hHB : H ≤ B) (hAB : A ≤ B)
    (decomp : ∀ b ∈ B, ∃ h ∈ H, ∃ c : A, b = h*(c:G))
    (r : G) (z : RC H) :
    proj H B hHB z = mk B r ↔ ∃ a, chart H A r a = z := by
  refine Quotient.inductionOn z ?_
  intro x
  change mk B x = mk B r ↔ ∃ a, chart H A r a = mk H x
  constructor
  · intro eq
    have h0 := B.inv_mem ((mk_eq B x r).mp eq)
    have he : (r*x⁻¹)⁻¹ = x*r⁻¹ := by group
    rw [he] at h0
    rcases decomp _ h0 with ⟨h, hh, a, ha⟩
    refine ⟨mk (cap H A) a, ?_⟩
    apply (mk_eq H _ _).mpr
    have he' : x * ((a:G)*r)⁻¹ = (x*r⁻¹)*(a:G)⁻¹ := by group
    rw [he', ha, mul_inv_cancel_right]
    exact hh
  · rintro ⟨a, ha⟩
    revert ha
    refine Quotient.inductionOn a ?_
    intro a ha
    change mk H ((a:G)*r) = mk H x at ha
    have hb : mk B ((a:G)*r) = mk B x := congrArg (proj H B hHB) ha
    rw [← hb]
    apply (mk_eq B _ _).mpr
    have he : r * ((a:G)*r)⁻¹ = (a:G)⁻¹ := by group
    rw [he]
    exact B.inv_mem (hAB a.property)


theorem chart_at_sup (H A : Subgroup G) [A.Normal] (r : G) (z : RC H) :
    proj H (H ⊔ A) le_sup_left z = mk (H ⊔ A) r ↔ ∃ a, chart H A r a = z :=
  chart_range_iff H A (H ⊔ A) le_sup_left le_sup_right
    (fun b hb => by
      rcases Subgroup.mem_sup_of_normal_right.mp hb with ⟨h, hh, a, ha, e⟩
      exact ⟨h, hh, ⟨a,ha⟩, e.symm⟩) r z


/-- The normal subgroup A acts transitively on each actual H∨A fiber. -/
theorem normal_chart_transitive (H A : Subgroup G) [A.Normal] (r : G)
    (u v : RC (cap H A)) :
    ∃ g : A, right H g (chart H A r u) = chart H A r v := by
  refine Quotient.inductionOn₂ u v ?_
  intro x y
  let g : G := r⁻¹*((x:G)⁻¹*(y:G))*r
  have hg : g ∈ A := (inferInstance : A.Normal).conj_mem' _ (A.mul_mem (A.inv_mem x.property) y.property) r
  refine ⟨⟨g,hg⟩,?_⟩
  change mk H (((x:G)*r)*g) = mk H ((y:G)*r)
  congr 1
  dsimp [g]
  group

theorem normal_fiber_transitive (H A : Subgroup G) [A.Normal] (r : G)
    (a b : RC H)
    (ha : proj H (H ⊔ A) le_sup_left a = mk (H ⊔ A) r)
    (hb : proj H (H ⊔ A) le_sup_left b = mk (H ⊔ A) r) :
    ∃ g : A, right H g a = b := by
  rcases (chart_at_sup H A r a).mp ha with ⟨u, hu⟩
  rcases (chart_at_sup H A r b).mp hb with ⟨v, hv⟩
  rw [← hu, ← hv]
  exact normal_chart_transitive H A r u v

end MetabelianSchreier
end SchreierDipole.Transfer
