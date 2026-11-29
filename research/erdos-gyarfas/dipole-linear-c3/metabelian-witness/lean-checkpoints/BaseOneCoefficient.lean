import BaseOneDerivedAction
import BaseOneResidue
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Ring.Subring.Basic

namespace BaseOneCoefficient

open OrderTwoRecover
universe u
variable (F : Type u) [AddCommGroup F]

/-- The exact additive-group operations used by the checked affine-word interface. -/
def fiberLaw : BaseOneAffine.FiberLaw F :=
  ⟨⟨0,(·+·),zero_add,add_assoc,add_comm,fun h => add_right_cancel h⟩,Neg.neg,add_neg_cancel⟩

variable {F}

def linearRev (T : AddAut F) : Rev F :=
  ⟨T,T.symm,T.symm_apply_apply,T.apply_symm_apply⟩

def toEnd : AddAut F →* AddMonoid.End F where
  toFun := AddEquiv.toAddMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl

def autGenerators (T S : AddAut F) : Set (AddAut F) := {T,T⁻¹,S,S⁻¹}

def endGenerators (T S : AddAut F) : Set (AddMonoid.End F) :=
  toEnd '' autGenerators T S

private theorem aut_generators_commute (T S : AddAut F) (h : Commute T S)
    (X Y : AddAut F) (hX : X ∈ autGenerators T S) (hY : Y ∈ autGenerators T S) :
    Commute X Y := by
  have hTT : Commute T T⁻¹ := Commute.inv_right (Commute.refl T)
  have hSS : Commute S S⁻¹ := Commute.inv_right (Commute.refl S)
  simp only [autGenerators,Set.mem_insert_iff,Set.mem_singleton_iff] at hX hY
  rcases hX with rfl|rfl|rfl|rfl <;> rcases hY with rfl|rfl|rfl|rfl <;>
    first | exact Commute.refl _
          | exact h | exact h.symm | exact h.inv_left | exact h.inv_right
          | exact h.inv_inv | exact h.symm.inv_left | exact h.symm.inv_right
          | exact h.symm.inv_inv
          | exact hTT | exact hTT.symm | exact hSS | exact hSS.symm

theorem end_generators_commute (T S : AddAut F) (h : Commute T S) :
    ∀ X ∈ endGenerators T S, ∀ Y ∈ endGenerators T S, X*Y=Y*X := by
  rintro X ⟨U,hU,rfl⟩ Y ⟨V,hV,rfl⟩
  exact ((aut_generators_commute T S h U V hU hV).map (toEnd (F := F))).eq

def coefficientSubring (T S : AddAut F) : Subring (AddMonoid.End F) :=
  Subring.closure (endGenerators T S)

abbrev Coeff (T S : AddAut F) := ↥(coefficientSubring T S)

instance coefficientCommRing (T S : AddAut F) [h : Fact (Commute T S)] :
    CommRing (Coeff T S) :=
  Subring.closureCommRingOfComm (end_generators_commute T S h.out)

private def named (T S : AddAut F) (P : AddAut F) (hP : P ∈ autGenerators T S) : Coeff T S :=
  ⟨toEnd P,Subring.subset_closure (Set.mem_image_of_mem toEnd hP)⟩

def t (T S : AddAut F) : Coeff T S := named T S T (by simp [autGenerators])
def ti (T S : AddAut F) : Coeff T S := named T S T⁻¹ (by simp [autGenerators])
def s (T S : AddAut F) : Coeff T S := named T S S (by simp [autGenerators])
def si (T S : AddAut F) : Coeff T S := named T S S⁻¹ (by simp [autGenerators])

def action (T S : AddAut F) [Fact (Commute T S)] :
    BaseOneAffine.CoefficientAction (fiberLaw F) (Coeff T S) where
  zero := 0
  one := 1
  add := (·+·)
  neg := Neg.neg
  mul := (·*·)
  act := fun r x => r.val x
  zero_act := fun _ => rfl
  one_act := fun _ => rfl
  add_act := fun _ _ _ => rfl
  neg_act := fun _ _ => rfl
  mul_act := fun _ _ _ => rfl
  mul_comm := mul_comm
  faithful := fun _ _ e => Subtype.ext (AddMonoidHom.ext e)

theorem t_unit (T S : AddAut F) [Fact (Commute T S)] : IsUnit (t T S) :=
  ⟨⟨t T S,ti T S,
    Subtype.ext (AddMonoidHom.ext fun x => T.apply_symm_apply x),
    Subtype.ext (AddMonoidHom.ext fun x => T.symm_apply_apply x)⟩,rfl⟩

theorem s_unit (T S : AddAut F) [Fact (Commute T S)] : IsUnit (s T S) :=
  ⟨⟨s T S,si T S,
    Subtype.ext (AddMonoidHom.ext fun x => S.apply_symm_apply x),
    Subtype.ext (AddMonoidHom.ext fun x => S.symm_apply_apply x)⟩,rfl⟩

def evaluate (T S : AddAut F) (c : F) [Fact (Commute T S)] : Coeff T S →+ F where
  toFun r := (action T S).act r c
  map_zero' := rfl
  map_add' _ _ := rfl

def displacement (T S : AddAut F) (a b : F) : F :=
  BaseOneAffine.displacement (fiberLaw F) (linearRev T) (linearRev S) a b

private theorem pointwise_commute (T S : AddAut F) [h : Fact (Commute T S)] :
    ∀ x, T (S x)=S (T x) :=
  fun x => congrArg (fun P : AddAut F => P x) h.out.eq

private theorem linear_add_map (T : AddAut F) : AddMap (fiberLaw F).base (linearRev T).run :=
  ⟨T.map_zero,T.map_add⟩

theorem derived_evaluation_bijective (T S : AddAut F) [Fact (Commute T S)]
    (A B : Rev F) (a b : F)
    (hA : ∀ x, A.run x=T x+a) (hB : ∀ x, B.run x=S x+b)
    (htrans : ∀ x, Transports A B (0 : F) x) :
    Function.Bijective (evaluate T S (displacement T S a b)) := by
  have hspan := BaseOneAffine.displacement_span_of_derived_transitive (fiberLaw F)
    A B (linearRev T) (linearRev S) a b (linear_add_map T) (linear_add_map S)
      (pointwise_commute T S) hA hB htrans
  obtain ⟨hs,hi⟩ := BaseOneAffine.ring_eval_bijective (action T S) (linearRev T) (linearRev S)
    (displacement T S a b) (t T S) (ti T S) (s T S) (si T S)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hspan
  exact ⟨fun _ _ e => hi e,hs⟩

#print axioms end_generators_commute
#print axioms coefficientCommRing
#print axioms action
#print axioms derived_evaluation_bijective

end BaseOneCoefficient

namespace BaseOneCoefficient

open OrderTwoRecover
universe u
variable {F : Type u} [AddCommGroup F]

/-- Actual additive identification by evaluating at the displacement,
with the two affine maps transported to coefficient-ring multiplication. -/
structure AffineCoordinates (T S : AddAut F) [Fact (Commute T S)]
    (A B : Rev F) (a b : F) where
  e : Coeff T S ≃+ F
  e_eval : ∀ r, e r=evaluate T S (displacement T S a b) r
  ra : Coeff T S
  rb : Coeff T S
  a_value : e ra=a
  b_value : e rb=b
  left : ∀ r, e (t T S*r+ra)=A.run (e r)
  right : ∀ r, e (s T S*r+rb)=B.run (e r)
  relation : (1-s T S)*ra + (t T S-1)*rb=1
  first_nonunit : ∀ q, (t T S-1)*q ≠ 1
  second_nonunit : ∀ q, (s T S-1)*q ≠ 1
  diagonal_nonunit : ∀ q, (t T S-s T S)*q ≠ 1

theorem affine_coordinates_exist (T S : AddAut F) [Fact (Commute T S)]
    (A B : Rev F) (a b : F)
    (hA : ∀ x, A.run x=T x+a) (hB : ∀ x, B.run x=S x+b)
    (ha : ∀ x, A.run x ≠ x) (hb : ∀ x, B.run x ≠ x) (hab : ∀ x, A.run x ≠ B.run x)
    (htrans : ∀ x, Transports A B (0 : F) x) :
    Nonempty (AffineCoordinates T S A B a b) := by
  let c := displacement T S a b
  let e₀ := evaluate T S c
  have eB := derived_evaluation_bijective T S A B a b hA hB htrans
  let e := AddEquiv.ofBijective e₀ eB
  let ra := e.symm a
  let rb := e.symm b
  have ha₀ : e₀ ra=a := e.apply_symm_apply a
  have hb₀ : e₀ rb=b := e.apply_symm_apply b
  have hbez := BaseOneAffine.unit_relation (action T S) (linearRev T) (linearRev S)
    a b (t T S) (s T S) ra rb (fun _ => rfl) (fun _ => rfl) eB.surjective ha₀ hb₀
  have hunit : (1-s T S)*ra+(t T S-1)*rb=1 := by
    change (1 + -(s T S))*ra+(t T S + -(1 : Coeff T S))*rb=1 at hbez
    simpa only [← sub_eq_add_neg] using hbez
  have hseparate := BaseOneAffine.three_distinct_marks_nonunits (action T S) A.run B.run
    (t T S) (s T S) a b hA hB ha hb hab
  have hnon :
      (∀ q, (t T S-1)*q ≠ 1) ∧ (∀ q, (s T S-1)*q ≠ 1) ∧
      (∀ q, (t T S-s T S)*q ≠ 1) := by
    change (∀ q, (t T S + -(1 : Coeff T S))*q ≠ 1) ∧
      (∀ q, (s T S + -(1 : Coeff T S))*q ≠ 1) ∧
      (∀ q, (t T S + -(s T S))*q ≠ 1) at hseparate
    simpa only [← sub_eq_add_neg] using hseparate
  have hl : ∀ r, e (t T S*r+ra)=A.run (e r) := by
    intro r
    change T (e₀ r) + e₀ ra = A.run (e₀ r)
    rw [ha₀,hA]
  have hr : ∀ r, e (s T S*r+rb)=B.run (e r) := by
    intro r
    change S (e₀ r) + e₀ rb = B.run (e₀ r)
    rw [hb₀,hB]
  exact ⟨⟨e,fun _ => rfl,ra,rb,ha₀,hb₀,hl,hr,hunit,hnon.1,hnon.2.1,hnon.2.2⟩⟩

#print axioms affine_coordinates_exist

end BaseOneCoefficient

namespace BaseOneCoefficient

open OrderTwoRecover BaseOneResidue
universe u
variable {F : Type u} [AddCommGroup F]

/-- The actual projection of the original fiber after evaluation
identification and the three normalized residue coordinates. -/
structure FiberProductCore (T S : AddAut F) [Fact (Commute T S)]
    (A B : Rev F) (D : ThreeResidues (t T S) (s T S)) where
  project : F → D.Product
  surjective : Function.Surjective project
  left : ∀ x, project (A.run x) =
    ((project x).1+1, D.reduce 1 (t T S)*(project x).2.1,
      D.reduce 2 (t T S)*(project x).2.2+1)
  right : ∀ x, project (B.run x) =
    (D.reduce 0 (s T S)*(project x).1, (project x).2.1+1,
      D.reduce 2 (t T S)*(project x).2.2)

theorem product_to_original (T S : AddAut F) [Fact (Commute T S)]
    (A B : Rev F) (a b : F) (C : AffineCoordinates T S A B a b)
    (D : ThreeResidues (t T S) (s T S)) (D' : D.ProductCore C.ra C.rb) :
    Nonempty (FiberProductCore T S A B D) := by
  let p : F → D.Product := fun x => D'.project (C.e.symm x)
  refine ⟨⟨p, ?_, ?_, ?_⟩⟩
  · intro y
    obtain ⟨r,hr⟩ := D'.surjective y
    refine ⟨C.e r, ?_⟩
    exact (congrArg D'.project (C.e.symm_apply_apply r)).trans hr
  · intro x
    have hx : C.e.symm (A.run x)=t T S*C.e.symm x+C.ra := by
      apply C.e.injective
      exact (C.e.apply_symm_apply _).trans
        (((C.left (C.e.symm x)).trans (congrArg A.run (C.e.apply_symm_apply x))).symm)
    exact (congrArg D'.project hx).trans (D'.left (C.e.symm x))
  · intro x
    have hx : C.e.symm (B.run x)=s T S*C.e.symm x+C.rb := by
      apply C.e.injective
      exact (C.e.apply_symm_apply _).trans
        (((C.right (C.e.symm x)).trans (congrArg B.run (C.e.apply_symm_apply x))).symm)
    exact (congrArg D'.project hx).trans (D'.right (C.e.symm x))

/-- The complete algebraic reduction of the odd base-one affine fiber
to a normalized product of three genuine odd residue fields.
The literal cycle words and their catalogue are not asserted here. -/
theorem odd_affine_fiber_core [Finite F] (T S : AddAut F) [Fact (Commute T S)]
    (A B : Rev F) (a b : F) (hodd : Odd (Nat.card F))
    (hA : ∀ x, A.run x=T x+a) (hB : ∀ x, B.run x=S x+b)
    (ha : ∀ x, A.run x ≠ x) (hb : ∀ x, B.run x ≠ x) (hab : ∀ x, A.run x ≠ B.run x)
    (htrans : ∀ x, Transports A B (0 : F) x) :
    ∃ D : ThreeResidues (t T S) (s T S),
      (∀ i, Finite ((Coeff T S) ⧸ D.ideal i)) ∧
      (∀ i, Odd (Nat.card ((Coeff T S) ⧸ D.ideal i))) ∧
      (D.reduce 0 (s T S) ≠ 0 ∧ D.reduce 0 (s T S) ≠ 1) ∧
      (D.reduce 1 (t T S) ≠ 0 ∧ D.reduce 1 (t T S) ≠ 1) ∧
      (D.reduce 2 (t T S) ≠ 0 ∧ D.reduce 2 (t T S) ≠ 1) ∧
      Nonempty (FiberProductCore T S A B D) := by
  obtain ⟨C⟩ := affine_coordinates_exist T S A B a b hA hB ha hb hab htrans
  haveI : Finite (Coeff T S) := Finite.of_injective C.e C.e.injective
  have hR : Odd (Nat.card (Coeff T S)) := by
    rw [Nat.card_congr C.e.toEquiv]
    exact hodd
  obtain ⟨D⟩ := three_residues_exist (t T S) (s T S) C.ra C.rb
    C.first_nonunit C.second_nonunit C.diagonal_nonunit C.relation
  obtain ⟨D'⟩ := D.normalized_product_core C.relation
  have hgood := D.scalar_table C.relation (t_unit T S) (s_unit T S)
  exact ⟨D, D.residue_finite, D.residue_odd hR,
    hgood.1.2, hgood.2.1.2, hgood.2.2.2, product_to_original T S A B a b C D D'⟩

#print axioms product_to_original
#print axioms odd_affine_fiber_core

end BaseOneCoefficient
