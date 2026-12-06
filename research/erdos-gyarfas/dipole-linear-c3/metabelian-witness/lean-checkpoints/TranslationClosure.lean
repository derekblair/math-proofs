prelude
import FullSlits
import Init.Tactics

set_option linter.unusedSimpArgs false

namespace OrderTwoTranslation

open OrderTwoRecover OrderTwoSlit OrderTwoFullSlits OrderTwoReachableSquare
universe u

theorem cross_fixed_c4 {F : Type u} (A B V : Rev F) (x : F)
    (h : V.run x=x) : FullCycle A B V 4 := by
  have e : EdgeFull A B V (L true x) (R false x) :=
    cast (congrArg (fun y => EdgeFull A B V (L true x) (R false y)) h) (.crossV x)
  refine ⟨L false x,[R true x,L true x,R false x],rfl,?_,?_⟩
  case refine_1 => simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq]
  case refine_2 => exact .step (.cross0 x) (.step (.inv (.idEdge true x))
    (.step e (.edge (.inv (.idEdge false x)))))

theorem cross_positive_c4 {F : Type u} (A B V : Rev F) (x : F)
    (h : V.run x=A.run x) : FullCycle A B V 4 := by
  have e : EdgeFull A B V (L true x) (R false (A.run x)) :=
    cast (congrArg (fun y => EdgeFull A B V (L true x) (R false y)) h) (.crossV x)
  refine ⟨L false x,[R true x,L true x,R false (A.run x)],rfl,?_,?_⟩
  case refine_1 => simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq]
  case refine_2 => exact .step (.cross0 x) (.step (.inv (.idEdge true x))
    (.step e (.edge (.inv (.marked0 x)))))

theorem cross_negative_c4 {F : Type u} (A V : Rev F) (x : F)
    (hc : ∀ y, V.run (A.run y)=A.run (V.run y))
    (h : V.run x=A.rev x) : FullCycle A A.inv V 4 := by
  have e : EdgeFull A A.inv V (R true x) (L true (A.run x)) :=
    cast (congrArg (fun y => EdgeFull A A.inv V (R true y) (L true (A.run x))) (A.left x))
      (.inv (.marked1 (A.run x)))
  have hv : V.run (A.run x)=x := (hc x).trans ((congrArg A.run h).trans (A.right x))
  have e' : EdgeFull A A.inv V (L true (A.run x)) (R false x) :=
    cast (congrArg (fun y => EdgeFull A A.inv V (L true (A.run x)) (R false y)) hv)
      (.crossV (A.run x))
  refine ⟨L false x,[R true x,L true (A.run x),R false x],rfl,?_,?_⟩
  case refine_1 => simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq]
  case refine_2 => exact .step (.cross0 x) (.step e (.step e' (.edge (.inv (.idEdge false x)))))

private theorem negStep0 {F : Type u} (A V : Rev F) (x : F) :
    EdgeFull A A.inv V (R false x) (L false (A.rev x)) :=
  cast (congrArg (fun y => EdgeFull A A.inv V (R false y) (L false (A.rev x))) (A.right x))
    (.inv (.marked0 (A.rev x)))

private theorem vStep0 {F : Type u} (A V : Rev F)
    (hc : ∀ y, V.run (A.run y)=A.run (V.run y)) (x : F) :
    EdgeFull A A.inv V (L false (V.run (A.rev x))) (R false (V.run x)) :=
  cast (congrArg (fun y => EdgeFull A A.inv V (L false (V.run (A.rev x))) (R false y))
    ((hc (A.rev x)).symm.trans (congrArg V.run (A.right x))))
    (.marked0 (V.run (A.rev x)))

/-- The first literal sixteen-cycle, 0101012101201202. -/
theorem left_tape {F : Type u} (A V : Rev F) (x : F)
    (hc : ∀ y, V.run (A.run y)=A.run (V.run y))
    (h1 : A.rev x ≠ x) (h2 : A.rev (A.rev x) ≠ x)
    (h3 : A.rev (A.rev (A.rev x)) ≠ x)
    (e0 : V.run x ≠ x) (ep : V.run x ≠ A.run x)
    (em : V.run x ≠ A.rev x) (emm : V.run x ≠ A.rev (A.rev x)) :
    FullCycle A A.inv V 16 := by
  let x0 := x
  let x1 := A.rev x0
  let x2 := A.rev x1
  let x3 := A.rev x2
  let p0 := V.run x0
  let p1 := V.run x1
  have r0 : A.run p1=p0 := (hc x1).symm.trans (congrArg V.run (A.right x0))
  have d01 : x0 ≠ x1 := Ne.symm h1
  have d02 : x0 ≠ x2 := Ne.symm h2
  have d03 : x0 ≠ x3 := Ne.symm h3
  have d12 : x1 ≠ x2 := fun e => d01 (A.inv.inj e)
  have d13 : x1 ≠ x3 := fun e => d02 (A.inv.inj e)
  have d23 : x2 ≠ x3 := fun e => d12 (A.inv.inj e)
  have up : p1 ≠ p0 := fun e => h1 (V.inj e)
  have c00 : p0 ≠ x0 := e0
  have c01 : p0 ≠ x1 := em
  have c02 : p0 ≠ x2 := emm
  have c10 : p1 ≠ x0 := fun e => ep (r0.symm.trans (congrArg A.run e))
  have c11 : p1 ≠ x1 := fun e => e0 (r0.symm.trans ((congrArg A.run e).trans (A.right x0)))
  have c12 : p1 ≠ x2 := fun e => em (r0.symm.trans ((congrArg A.run e).trans (A.right x1)))
  have c13 : p1 ≠ x3 := fun e => emm (r0.symm.trans ((congrArg A.run e).trans (A.right x2)))
  refine ⟨L false x0,
    [R false x0,L false x1,R false x1,L false x2,R false x2,L false x3,R true x3,
      L true x2,R true x2,L true x1,R false p1,L false p1,R false p0,L true x0,R true x0],
    rfl,?_,?_⟩
  case refine_1 => simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,
    d01,d02,d03,d12,d13,d23,Ne.symm d01,Ne.symm d02,Ne.symm d03,
    Ne.symm d12,Ne.symm d13,Ne.symm d23,
    c00,c01,c02,Ne.symm c00,Ne.symm c01,Ne.symm c02,
    up,Ne.symm up,c10,c11,c12,c13,Ne.symm c10,Ne.symm c11,Ne.symm c12,Ne.symm c13]
  case refine_2 =>
    exact .step (.idEdge false x0) (.step (negStep0 A V x0)
      (.step (.idEdge false x1) (.step (negStep0 A V x1)
      (.step (.idEdge false x2) (.step (negStep0 A V x2) (.step (.cross0 x3)
      (.step (.inv (.marked1 x2)) (.step (.idEdge true x2) (.step (.inv (.marked1 x1))
      (.step (.crossV x1) (.step (.inv (.idEdge false p1)) (.step (vStep0 A V hc x0)
      (.step (.inv (.crossV x0)) (.step (.idEdge true x0) (.edge (.inv (.cross0 x0)))))))))))))))))

/-- The second literal sixteen-cycle, 0101012120120102. -/
theorem right_tape {F : Type u} (A V : Rev F) (x : F)
    (hc : ∀ y, V.run (A.run y)=A.run (V.run y))
    (h1 : A.rev x ≠ x) (h2 : A.rev (A.rev x) ≠ x)
    (h3 : A.rev (A.rev (A.rev x)) ≠ x)
    (e0 : V.run x ≠ x) (ep : V.run x ≠ A.run x)
    (em : V.run x ≠ A.rev x) (epp : V.run x ≠ A.run (A.run x)) :
    FullCycle A A.inv V 16 := by
  let x0 := x
  let x1 := A.rev x0
  let x2 := A.rev x1
  let x3 := A.rev x2
  let p0 := V.run x0
  let p1 := V.run x1
  let p2 := V.run x2
  have r0 : A.run p1=p0 := (hc x1).symm.trans (congrArg V.run (A.right x0))
  have r1 : A.run p2=p1 := (hc x2).symm.trans (congrArg V.run (A.right x1))
  have d01 : x0 ≠ x1 := Ne.symm h1
  have d02 : x0 ≠ x2 := Ne.symm h2
  have d03 : x0 ≠ x3 := Ne.symm h3
  have d12 : x1 ≠ x2 := fun e => d01 (A.inv.inj e)
  have d13 : x1 ≠ x3 := fun e => d02 (A.inv.inj e)
  have d23 : x2 ≠ x3 := fun e => d12 (A.inv.inj e)
  have up : p2 ≠ p1 := fun e => d12 ((V.inj e).symm)
  have c10 : p1 ≠ x0 := fun e => ep (r0.symm.trans (congrArg A.run e))
  have c11 : p1 ≠ x1 := fun e => e0 (r0.symm.trans ((congrArg A.run e).trans (A.right x0)))
  have c12 : p1 ≠ x2 := fun e => em (r0.symm.trans ((congrArg A.run e).trans (A.right x1)))
  have c20 : p2 ≠ x0 := fun e => epp (r0.symm.trans
    (congrArg A.run (r1.symm.trans (congrArg A.run e))))
  have c21 : p2 ≠ x1 := fun e => c10 (r1.symm.trans ((congrArg A.run e).trans (A.right x0)))
  have c22 : p2 ≠ x2 := fun e => c11 (r1.symm.trans ((congrArg A.run e).trans (A.right x1)))
  have c23 : p2 ≠ x3 := fun e => c12 (r1.symm.trans ((congrArg A.run e).trans (A.right x2)))
  refine ⟨L false x0,
    [R false x0,L false x1,R false x1,L false x2,R false x2,L false x3,R true x3,
      L true x2,R false p2,L false p2,R false p1,L true x1,R true x1,L true x0,R true x0],
    rfl,?_,?_⟩
  case refine_1 => simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,
    d01,d02,d03,d12,d13,d23,Ne.symm d01,Ne.symm d02,Ne.symm d03,
    Ne.symm d12,Ne.symm d13,Ne.symm d23,
    up,Ne.symm up,c10,c11,c12,c20,c21,c22,c23,
    Ne.symm c10,Ne.symm c11,Ne.symm c12,Ne.symm c20,Ne.symm c21,Ne.symm c22,Ne.symm c23]
  case refine_2 =>
    exact .step (.idEdge false x0) (.step (negStep0 A V x0)
      (.step (.idEdge false x1) (.step (negStep0 A V x1)
      (.step (.idEdge false x2) (.step (negStep0 A V x2) (.step (.cross0 x3)
      (.step (.inv (.marked1 x2)) (.step (.crossV x2) (.step (.inv (.idEdge false p2))
      (.step (vStep0 A V hc x1) (.step (.inv (.crossV x1)) (.step (.idEdge true x1)
      (.step (.inv (.marked1 x0)) (.step (.idEdge true x0) (.edge (.inv (.cross0 x0)))))))))))))))))

#print axioms cross_fixed_c4
#print axioms cross_positive_c4
#print axioms cross_negative_c4
#print axioms left_tape
#print axioms right_tape

end OrderTwoTranslation

namespace OrderTwoTranslation

open OrderTwoRecover OrderTwoSlit OrderTwoFullSlits OrderTwoReachableSquare
universe u

private theorem orbit_keep {F : Type u} {A : Rev F} {x z : F} {P : F → Prop}
    (p0 : P x) (pf : ∀ y, P y → P (square A y))
    (pb : ∀ y, P y → P (square A.inv y))
    (h : Orbit (square A) x z) : P z := by
  induction h with
  | base => exact p0
  | forward y _ ih => exact pf y ih
  | backward y _ ih =>
    exact cast (congrArg P ((congrArg A.rev (A.left (A.run y))).trans (A.left y))) (pb _ ih)

/-- A base point of period dividing three has at most these three
positions in its square orbit. -/
theorem small_three_orbit {F : Type u} (A : Rev F) (x z : F)
    (he : A.rev (A.rev (A.rev x)) = x)
    (h : Orbit (square A) x z) :
    z=x ∨ z=A.rev x ∨ z=A.rev (A.rev x) := by
  let y := A.rev x
  let w := A.rev y
  let P := fun t => t=x ∨ t=y ∨ t=w
  have e0 : A.run x=w := (congrArg A.run he.symm).trans (A.right w)
  have ef : ∀ t, P t → P (A.run t) := by
    intro t ht
    cases ht with
    | inl hx => exact Or.inr (Or.inr ((congrArg A.run hx).trans e0))
    | inr hh =>
      cases hh with
      | inl hy => exact Or.inl ((congrArg A.run hy).trans (A.right x))
      | inr hw => exact Or.inr (Or.inl ((congrArg A.run hw).trans (A.right y)))
  have eb : ∀ t, P t → P (A.rev t) := by
    intro t ht
    cases ht with
    | inl hx => exact Or.inr (Or.inl (congrArg A.rev hx))
    | inr hh =>
      cases hh with
      | inl hy => exact Or.inr (Or.inr (congrArg A.rev hy))
      | inr hw => exact Or.inl ((congrArg A.rev hw).trans he)
  exact orbit_keep (P := P) (Or.inl rfl) (fun t ht => ef _ (ef t ht))
    (fun t ht => eb _ (eb t ht)) h

/-- A period-four base point has only two positions in its square orbit. -/
theorem small_four_orbit {F : Type u} (A : Rev F) (x z : F)
    (he : A.rev (A.rev (A.rev (A.rev x))) = x)
    (h : Orbit (square A) x z) :
    z=x ∨ z=A.rev (A.rev x) := by
  let y := A.rev x
  let w := A.rev y
  let v := A.rev w
  let P := fun t => t=x ∨ t=w
  have e0 : A.run x=v := (congrArg A.run he.symm).trans (A.right v)
  have ef0 : square A x=w := (congrArg A.run e0).trans (A.right w)
  have ef1 : square A w=x := (congrArg A.run (A.right y)).trans (A.right x)
  have ef : ∀ t, P t → P (square A t) := fun _ ht =>
    Or.elim ht (fun q => Or.inr ((congrArg (square A) q).trans ef0))
      (fun q => Or.inl ((congrArg (square A) q).trans ef1))
  have eb : ∀ t, P t → P (square A.inv t) := fun _ ht =>
    Or.elim ht (fun q => Or.inr (congrArg (square A.inv) q))
      (fun q => Or.inl ((congrArg (square A.inv) q).trans he))
  exact orbit_keep (P := P) (Or.inl rfl) ef eb h

/-- Translation-only geometry in a more general form: no field or
cardinality data, only the square orbit of the local permutation. -/
theorem inverse_commuting_has_short {F : Type u} (A V : Rev F) (x : F)
    (dec : ∀ a b : F, Decidable (a=b))
    (ha : ∀ y, A.run y ≠ y)
    (hc : ∀ y, V.run (A.run y)=A.run (V.run y))
    (ht : ∀ y, Orbit (square A) x y) :
    FullCycle A A.inv V 4 ∨ FullCycle A A.inv V 16 := by
  have h1 : A.rev x ≠ x := inverse_fixed_free ha x
  cases dec (A.rev (A.rev x)) x with
  | isTrue h2 =>
    have e : A.run (A.run x)=x := (congrArg (square A) h2.symm).trans
      ((congrArg A.run (A.right (A.rev x))).trans (A.right x))
    exact Or.inl (first_inclusion (period_two_c4 A A.inv x (ha x) e))
  | isFalse h2 =>
    cases dec (V.run x) x with
    | isTrue e0 => exact Or.inl (cross_fixed_c4 A A.inv V x e0)
    | isFalse e0 =>
      cases dec (V.run x) (A.run x) with
      | isTrue ep => exact Or.inl (cross_positive_c4 A A.inv V x ep)
      | isFalse ep =>
        cases dec (V.run x) (A.rev x) with
        | isTrue em => exact Or.inl (cross_negative_c4 A V x hc em)
        | isFalse em =>
          have h3 : A.rev (A.rev (A.rev x)) ≠ x := by
            intro h
            have ex : A.run x=A.rev (A.rev x) :=
              (congrArg A.run h.symm).trans (A.right (A.rev (A.rev x)))
            exact Or.elim (small_three_orbit A x (V.run x) h (ht _)) e0
              (fun hh => Or.elim hh em (fun e => ep (e.trans ex.symm)))
          have h4 : A.rev (A.rev (A.rev (A.rev x))) ≠ x := by
            intro h
            exact Or.elim (small_four_orbit A x (A.rev x) h (ht _)) h1
              (fun h => h1 ((A.inv.inj h).symm))
          cases dec (V.run x) (A.rev (A.rev x)) with
          | isFalse emm => exact Or.inr (left_tape A V x hc h1 h2 h3 e0 ep em emm)
          | isTrue emm =>
            have epp : V.run x ≠ A.run (A.run x) := by
              intro e
              apply h4
              exact (congrArg (square A.inv) (emm.symm.trans e)).trans
                ((congrArg A.rev (A.left (A.run x))).trans (A.left x))
            exact Or.inr (right_tape A V x hc h1 h2 h3 e0 ep em epp)

#print axioms inverse_commuting_has_short

end OrderTwoTranslation

namespace OrderTwoTranslation

open OrderTwoRecover OrderTwoSlit OrderTwoFullSlits OrderTwoReachableSquare OrderTwoPointwise
universe u

def Reverses {F : Type u} (A V : Rev F) : Prop :=
  ∀ y, V.run (A.run y) = A.rev (V.run y)

theorem reverses_inverse {F : Type u} {A V : Rev F} (h : Reverses A V) (x : F) :
    V.run (A.rev x) = A.run (V.run x) :=
  (A.right (V.run (A.rev x))).symm.trans
    ((congrArg A.run (h (A.rev x))).symm.trans
      (congrArg (fun z => A.run (V.run z)) (A.right x)))

/-- A reversing permutation has a fixed point if its image of x
lies in the two-sided square orbit of x. This is the graph-level
reflection argument without integer powers or division by 2. -/
theorem orbit_reflection_fixed {F : Type u} (A : Rev F) {x y : F}
    (h : Orbit (square A) x y) (V : Rev F) (hv : Reverses A V) (hy : V.run x=y) :
    Exists (fun z => V.run z=z) := by
  revert V
  induction h with
  | base => exact fun _ _ he => ⟨x,he⟩
  | forward y _ ih =>
    intro W hW he
    let W' := (A.inv.mul W).mul A
    have hW' : Reverses A W' := fun z => congrArg A.rev (hW (A.run z))
    have he' : W'.run x=y := by
      change A.rev (W.run (A.run x))=y
      exact (congrArg A.rev (hW x)).trans
        ((congrArg (square A.inv) he).trans
          ((congrArg A.rev (A.left (A.run y))).trans (A.left y)))
    exact Exists.elim (ih W' hW' he') (fun z hz =>
      ⟨A.run z,(A.right (W.run (A.run z))).symm.trans (congrArg A.run hz)⟩)
  | backward y _ ih =>
    intro W hW he
    let W' := (A.mul W).mul A.inv
    have hW' : Reverses A W' := by
      intro z
      change A.run (W.run (A.rev (A.run z)))=A.rev (A.run (W.run (A.rev z)))
      exact ((congrArg (fun t => A.run (W.run t)) (A.left z)).trans
        (reverses_inverse hW z).symm).trans (A.left (W.run (A.rev z))).symm
    have he' : W'.run x=square A y := by
      change A.run (W.run (A.rev x))=A.run (A.run y)
      exact (congrArg A.run (reverses_inverse hW x)).trans (congrArg (square A) he)
    exact Exists.elim (ih W' hW' he') (fun z hz =>
      ⟨A.rev z,(A.left (W.run (A.rev z))).symm.trans (congrArg A.rev hz)⟩)

/-- Once the comparison signs and derived transitivity are known,
the graph itself has a short dyadic cycle. No affine or finite
structure is required at this stage. -/
theorem short_of_signed_transitivity {F : Type u} (A B V : Rev F) (x : F)
    (dec : ∀ a b : F, Decidable (a=b)) (ha : ∀ y, A.run y ≠ y)
    (hB : B=A ∨ B=A.inv)
    (hVB : (∀ y, V.run (B.run y)=A.run (V.run y)) ∨ (∀ y, V.run (B.run y)=A.rev (V.run y)))
    (ht : ∀ a b, Transports (rowMark A B) (switchMark V) (false,a) (false,b)) :
    FullCycle A B V 4 ∨ FullCycle A B V 16 := by
  have orbit := square_orbits_transitive A B V hB hVB ht
  cases switch_signs hB hVB with
  | inr anti =>
    exact Exists.elim (orbit_reflection_fixed A (orbit x (V.run x)) V anti rfl)
      (fun z hz => Or.inl (cross_fixed_c4 A B V z hz))
  | inl same =>
    cases hB with
    | inl hh =>
      cases hh
      exact False.elim (Transports.rec (motive := fun _ => False)
        (fun _ hp e => ha x (congrArg Prod.snd ((both_equal_trivial A V same hp (false,A.run x)).symm.trans e)))
        (ht (A.run x) x))
    | inr hh =>
      cases hh
      exact inverse_commuting_has_short A V x dec ha same (orbit x)

/-- End-to-end commuting-comparisons branch of the two-row affine
model. This proves an actual C4, C8 or C16. The full metabelian
theorem still needs the other comparison and quotient cases. -/
theorem commuting_slits_has_short {F : Type u} (Law : AffineLaw F)
    (dec : ∀ a b : F, Decidable (a=b))
    (A B V : Rev F) (T U : F → F) (a b v : F)
    (hT : AddMap Law T) (hU : AddMap Law U)
    (hTU : ∀ x, T (U x)=U (T x))
    (hA : AffineForm Law A.run T a) (hB : AffineForm Law B.run T b)
    (hV : AffineForm Law V.run U v)
    (ha : ∀ x, A.run x ≠ x) (hb : ∀ x, B.run x ≠ x)
    (hc₀ : ∀ x, B.run (A.run x)=A.run (B.run x))
    (hc₁ : ∀ x, (conj B V).run (A.run x)=A.run ((conj B V).run x))
    (dec4 : Decidable (FullCycle A B V 4))
    (dec8 : Decidable (FullCycle A B V 8))
    (dec16 : Decidable (FullCycle A B V 16))
    (ht : ∀ x y, Transports (rowMark A B) (switchMark V) (false,x) (false,y)) :
    FullCycle A B V 4 ∨ FullCycle A B V 8 ∨ FullCycle A B V 16 := by
  cases dec4 with
  | isTrue h4 => exact Or.inl h4
  | isFalse h4 =>
    cases dec8 with
    | isTrue h8 => exact Or.inr (Or.inl h8)
    | isFalse h8 =>
      cases dec16 with
      | isTrue h16 => exact Or.inr (Or.inr h16)
      | isFalse h16 =>
        let C := conj B V
        have p0 := pointwise_of_no_short_dyadic A B dec ha hb hc₀
          (fun h => h4 (first_inclusion h)) (fun h => h8 (first_inclusion h))
          (fun h => h16 (first_inclusion h))
        have p1i := pointwise_of_no_short_dyadic A.inv C.inv dec (inverse_fixed_free ha)
          (inverse_fixed_free (conj_fixed_free (V := V) hb)) (invert_commute hc₁)
          (fun h => h4 (second_inclusion h)) (fun h => h8 (second_inclusion h))
          (fun h => h16 (second_inclusion h))
        have p1 := unflip_pointwise A C p1i
        have w : ∀ x, (C.run (V.run x)) = V.run (B.run x) :=
          fun x => congrArg (fun z => V.run (B.run z)) (V.left x)
        have pp : ∀ x, V.run (B.run x)=A.run (V.run x) ∨ V.run (B.run x)=A.rev (V.run x) :=
          fun x => Or.elim (p1 (V.run x))
            (fun h => Or.inl ((w x).symm.trans h))
            (fun h => Or.inr ((w x).symm.trans h))
        exact Or.elim (short_of_signed_transitivity A B V Law.zero dec ha
          (local_signed (dec _ _) hA hB p0) (switch_signed (dec _ _) hT hU hTU hA hB hV pp) ht)
          (fun h => Or.inl h) (fun h => Or.inr (Or.inr h))

#print axioms orbit_reflection_fixed
#print axioms short_of_signed_transitivity
#print axioms commuting_slits_has_short
end OrderTwoTranslation
