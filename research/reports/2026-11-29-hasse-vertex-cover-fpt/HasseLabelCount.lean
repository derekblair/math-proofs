import HassePositions

/-! Forget the labels but retain every occurrence. On a prescribed
tuple of words the number of lifts is the product of factorials. -/
namespace HasseCounting
open TypeWordLabeling GapTupleCoefficients

variable {K V T : Type}

def Board (accept : K → V → Prop) :=
  {f : K → List V // Function.Bijective (letter f) ∧ ∀ i, ∀ x ∈ f i, accept i x}

variable [Fintype V] [DecidableEq T] [Fintype T]

noncomputable def census (kind : V → T) : Pop T :=
  Finsupp.equivFunOnFinite.symm fun t => Fintype.card (Fiber kind t)

theorem census_apply (kind : V → T) (t : T) :
    census kind t = Fintype.card (Fiber kind t) := by simp [census]

variable [Fintype K]

theorem tally (kind : V → T) (f : K → List V) (h : Function.Bijective (letter f)) (t : T) :
    Fintype.card (Fiber (letter (typedBy kind f)) t) = census kind t := by
  let e := (shift (typed_length kind f)).trans (Equiv.ofBijective _ h)
  rw [census_apply]
  apply Fintype.card_congr
  exact e.subtypeEquiv (by intro p; rw [typed_letter]; rfl)

variable (kind : V → T) (a : K → T → Bool)

def forgetLabels (b : Board (fun i x => a i (kind x) = true)) :
    Typed a (census kind) := by
  refine ⟨typedBy kind b.val,?_,tally kind _ b.property.1⟩
  intro i t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact b.property.2 i x hx

def fillRows (p : Σ w : Typed a (census kind), Labeled kind w.val) :
    Board (fun i x => a i (kind x) = true) := by
  refine ⟨p.2.val,p.2.property.1,?_⟩
  intro i x hx
  apply p.1.property.1
  rw [← p.2.property.2]
  exact List.mem_map_of_mem hx

def splitRows :
    Board (fun i x => a i (kind x) = true) ≃
      (Σ w : Typed a (census kind), Labeled kind w.val) where
  toFun b := ⟨forgetLabels kind a b,b.val,b.property.1,rfl⟩
  invFun := fillRows kind a
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨w,_⟩,⟨f,h,e⟩⟩
    change typedBy kind f = w at e
    subst w
    rfl

theorem board_count [DecidableEq K] [DecidableEq V] (l : List K)
    (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    Nat.card (Board (fun i x => a i (kind x) = true)) =
      tupleCount a l (census kind) * ∏ t, (census kind t).factorial := by
  let _ := finiteTuples a l (census kind)
  let e := rowsEquiv a (census kind) l nd all
  let _ := Fintype.ofEquiv _ e.symm
  let _ (w : Typed a (census kind)) : Fintype (Labeled kind w.val) :=
    Fintype.ofEquiv _ (labelsEquiv kind w.val)
  rw [Nat.card_congr (splitRows kind a),Nat.card_sigma]
  have h (w : Typed a (census kind)) :
      Nat.card (Labeled kind w.val) = ∏ t, (census kind t).factorial := by
    rw [Nat.card_congr (labelsEquiv kind w.val).symm,Nat.card_eq_fintype_card]
    simp only [census_apply]
    exact card_labelings _ _ (fun t => (w.property.2 t).trans (census_apply kind t))
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_congr e]
  rfl

end HasseCounting
