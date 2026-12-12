import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-! Right-coset charts, and transport across an arbitrary labelled edge.
The stabilizer need not be normal. -/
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

/-- The direction of the linear factor is forced by the use of right cosets. -/
theorem transport_rep (H : Subgroup G) (a r e h c t : G)
    (hh : h ∈ H) (he : r*e = h*c*t) :
    right H e (mk H (a*r)) = mk H ((h⁻¹*a*h)*c*t) := by
  rw [right_mk]
  apply (mk_eq H _ _).mpr
  have he' : (a*r)*e = h * ((h⁻¹*a*h)*c*t) := by
    calc
      (a*r)*e = a*(r*e) := mul_assoc _ _ _
      _ = a*(h*c*t) := congrArg (a*·) he
      _ = h * ((h⁻¹*a*h)*c*t) := by group
  rw [he']
  have hcancel : ((h⁻¹*a*h)*c*t) * (h*((h⁻¹*a*h)*c*t))⁻¹ = h⁻¹ := by group
  rw [hcancel]
  exact H.inv_mem hh

/-- Conjugation acts on A and, for a stabilizer element, on A/(H∩A). -/
def twist (A : Subgroup G) [A.Normal] (h : G) (a : A) : A :=
  ⟨h⁻¹*(a:G)*h, (inferInstance : A.Normal).conj_mem' _ a.property h⟩

def linearChart (H A : Subgroup G) [A.Normal] (h : G) (hh : h ∈ H) :
    RC (cap H A) → RC (cap H A) :=
  Quotient.map (twist A h) (fun x y hxy => by
    apply QuotientGroup.rightRel_apply.mpr
    have hxy' : y*x⁻¹ ∈ cap H A := QuotientGroup.rightRel_apply.mp hxy
    have hm : (y:G)*(x:G)⁻¹ ∈ H := hxy'
    change (h⁻¹*(y:G)*h) * (h⁻¹*(x:G)*h)⁻¹ ∈ H
    have e : (h⁻¹*(y:G)*h) * (h⁻¹*(x:G)*h)⁻¹ =
        h⁻¹*((y:G)*(x:G)⁻¹)*h := by group
    rw [e]
    exact H.mul_mem (H.mul_mem (H.inv_mem hh) hm) hh)

theorem chart_transport (H A : Subgroup G) [A.Normal] (r e h t : G) (c : A)
    (hh : h ∈ H) (he : r*e = h*(c:G)*t) (z : RC (cap H A)) :
    right H e (chart H A r z) =
      chart H A t (right (cap H A) c (linearChart H A h hh z)) := by
  refine Quotient.inductionOn z ?_
  intro a
  exact transport_rep H a r e h c t hh he

/-- If A is abelian, two conjugators that differ by a right factor in A
    have the same linear action. This requires no normality of H in G. -/
theorem twist_right_factor (A : Subgroup G) [A.Normal]
    (ab : ∀ a b : A, (a:G)*(b:G) = (b:G)*(a:G))
    (h : G) (c a : A) : twist A (h*(c:G)) a = twist A h a := by
  apply Subtype.ext
  change (h*(c:G))⁻¹*(a:G)*(h*(c:G)) = h⁻¹*(a:G)*h
  calc
    (h*(c:G))⁻¹*(a:G)*(h*(c:G)) = (c:G)⁻¹ * ((twist A h a:G)*(c:G)) := by
      change (h*(c:G))⁻¹*(a:G)*(h*(c:G)) = (c:G)⁻¹ * ((h⁻¹*(a:G)*h)*(c:G))
      group
    _ = (c:G)⁻¹ * ((c:G)*(twist A h a:G)) := by rw [ab (twist A h a) c]
    _ = h⁻¹*(a:G)*h := inv_mul_cancel_left _ _

theorem twist_mul (A : Subgroup G) [A.Normal] (h u : G) (a : A) :
    twist A (h*u) a = twist A u (twist A h a) := by
  apply Subtype.ext
  change (h*u)⁻¹*(a:G)*(h*u) = u⁻¹*(h⁻¹*(a:G)*h)*u
  group

theorem twists_commute (A : Subgroup G) [A.Normal]
    (ab : ∀ a b : A, (a:G)*(b:G) = (b:G)*(a:G))
    (h u : G) (c : A) (hc : h*u = (u*h)*(c:G)) (a : A) :
    twist A u (twist A h a) = twist A h (twist A u a) := by
  rw [← twist_mul, ← twist_mul, hc, twist_right_factor A ab]

theorem chart_at_sup (H A : Subgroup G) [A.Normal] (r : G) (z : RC H) :
    proj H (H ⊔ A) le_sup_left z = mk (H ⊔ A) r ↔ ∃ a, chart H A r a = z :=
  chart_range_iff H A (H ⊔ A) le_sup_left le_sup_right
    (fun b hb => by
      rcases Subgroup.mem_sup_of_normal_right.mp hb with ⟨h, hh, a, ha, e⟩
      exact ⟨h, hh, ⟨a,ha⟩, e.symm⟩) r z

noncomputable def actualFiberEquiv (H A : Subgroup G) [A.Normal] (r : G) :
    RC (cap H A) ≃ {z : RC H // proj H (H ⊔ A) le_sup_left z = mk (H ⊔ A) r} :=
  Equiv.ofBijective
    (fun a => ⟨chart H A r a, (chart_at_sup H A r _).mpr ⟨a,rfl⟩⟩)
    ⟨fun _ _ h => chart_injective H A r (congrArg Subtype.val h),
     fun z => by
       rcases (chart_at_sup H A r z.val).mp z.property with ⟨a,e⟩
       exact ⟨a, Subtype.ext e⟩⟩

theorem linearCharts_commute (H A : Subgroup G) [A.Normal]
    (ab : ∀ a b : A, (a:G)*(b:G) = (b:G)*(a:G))
    (h u : G) (hh : h ∈ H) (hu : u ∈ H)
    (c : A) (hc : h*u = (u*h)*(c:G)) (z : RC (cap H A)) :
    linearChart H A u hu (linearChart H A h hh z) =
      linearChart H A h hh (linearChart H A u hu z) := by
  refine Quotient.inductionOn z ?_
  intro a
  exact congrArg (mk (cap H A)) (twists_commute A ab h u c hc a)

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

noncomputable def allCoordinates (H A : Subgroup G) [A.Normal] :
    RC H ≃ RC (H ⊔ A) × RC (cap H A) := by
  classical
  have rep : ∀ z : RC (H ⊔ A), ∃ r : G, mk (H ⊔ A) r = z := by
    intro z
    exact Quotient.inductionOn z (fun r => ⟨r,rfl⟩)
  let f := proj H (H ⊔ A) le_sup_left
  have each : ∀ z : RC (H ⊔ A), {x : RC H // f x = z} ≃ RC (cap H A) := by
    intro z
    rw [← Classical.choose_spec (rep z)]
    exact (actualFiberEquiv H A (Classical.choose (rep z))).symm
  exact (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight each).trans (Equiv.sigmaEquivProd _ _))

theorem card_shore_product (H A : Subgroup G) [A.Normal] :
    Nat.card (RC H) = Nat.card (RC (H ⊔ A)) * Nat.card (RC (cap H A)) :=
  (Nat.card_congr (allCoordinates H A)).trans (Nat.card_prod _ _)

theorem relative_commutator_mem (A : Subgroup G) (comm : _root_.commutator G ≤ A) (x y : G) :
    x*y = y*x*((y*x)⁻¹*(x*y)) ∧ (y*x)⁻¹*(x*y) ∈ A := by
  constructor
  · group
  · apply comm
    rw [commutator_eq_closure]
    apply Subgroup.subset_closure
    refine ⟨x⁻¹,y⁻¹,?_⟩
    rw [commutatorElement_def]
    group

theorem transport_same_linear (H A : Subgroup G) [A.Normal]
    (comm : _root_.commutator G ≤ A)
    (x h r : G) (c : A) (hh : h ∈ H) (hx : x = h*(c:G)) :
    ∃ c' : A, ∀ z : RC (cap H A),
      right H x (chart H A r z) =
        chart H A r (right (cap H A) c' (linearChart H A h hh z)) := by
  let d : G := x⁻¹*r*x*r⁻¹
  have dh : d ∈ A := by
    apply comm
    rw [commutator_eq_closure]
    apply Subgroup.subset_closure
    exact ⟨x⁻¹,r,by simp [commutatorElement_def, d]⟩
  let c' : A := c * ⟨d,dh⟩
  refine ⟨c',fun z => chart_transport H A r x h r c' hh ?_ z⟩
  change r*x = h*((c:G)*d)*r
  rw [← mul_assoc h, ← hx]
  dsimp [d]
  group

theorem actual_metabelian_linear_commute (H : Subgroup G)
    (ab : ∀ a b : _root_.commutator G, (a:G)*(b:G) = (b:G)*(a:G))
    (h u : G) (hh : h ∈ H) (hu : u ∈ H) (z : RC (cap H (_root_.commutator G))) :
    linearChart H (_root_.commutator G) u hu (linearChart H (_root_.commutator G) h hh z) =
      linearChart H (_root_.commutator G) h hh (linearChart H (_root_.commutator G) u hu z) := by
  have hc := relative_commutator_mem (_root_.commutator G) le_rfl h u
  exact linearCharts_commute H (_root_.commutator G) ab h u hh hu ⟨_,hc.2⟩ hc.1 z

theorem chart_identity_bridge (H A : Subgroup G) (y : G)
    (z : RC (cap H A)) :
    right H y (chart H A 1 z) = chart H A y z := by
  refine Quotient.inductionOn z ?_
  intro a
  change mk H (((a:G)*1)*y) = mk H ((a:G)*y)
  rw [mul_one]

/-- Construct the actual two-row gauge from right-coset multiplication.
The preserved mark has one shared linear part; the first crossing is
the identity in fiber coordinates and the return crossing is affine. -/
theorem actual_two_row_gauge (H A : Subgroup G) [A.Normal]
    (comm : _root_.commutator G ≤ A) (x y : G)
    (hx : x ∈ H ⊔ A) (hyy : y*y ∈ H ⊔ A) :
    ∃ (h u : G) (hh : h ∈ H) (hu : u ∈ H) (c₀ c₁ c₂ : A),
      (∀ z, right H x (chart H A 1 z) =
        chart H A 1 (right (cap H A) c₀ (linearChart H A h hh z))) ∧
      (∀ z, right H x (chart H A y z) =
        chart H A y (right (cap H A) c₁ (linearChart H A h hh z))) ∧
      (∀ z, right H y (chart H A 1 z) = chart H A y z) ∧
      (∀ z, right H y (chart H A y z) =
        chart H A 1 (right (cap H A) c₂ (linearChart H A u hu z))) := by
  rcases Subgroup.mem_sup_of_normal_right.mp hx with ⟨h,hh,c,hc,e⟩
  rcases Subgroup.mem_sup_of_normal_right.mp hyy with ⟨u,hu,v,hv,e'⟩
  let c₀ : A := ⟨c,hc⟩
  let c₂ : A := ⟨v,hv⟩
  rcases transport_same_linear H A comm x h y c₀ hh e.symm with ⟨c₁,h₁⟩
  refine ⟨h,u,hh,hu,c₀,c₁,c₂,?_ ,h₁,chart_identity_bridge H A y,?_⟩
  · intro z
    apply chart_transport H A 1 x h 1 c₀ hh
    simpa [c₀] using e.symm
  · intro z
    apply chart_transport H A y y u 1 c₂ hu
    simpa [c₂] using e'.symm

#print axioms actual_two_row_gauge

#print axioms card_shore_product
#print axioms normal_fiber_transitive
#print axioms transport_same_linear
#print axioms actual_metabelian_linear_commute

#print axioms actualFiberEquiv
#print axioms linearCharts_commute

#print axioms chart_transport
#print axioms twists_commute

#print axioms chart_injective
#print axioms chart_range_iff
#print axioms transport_rep

end MetabelianSchreier
