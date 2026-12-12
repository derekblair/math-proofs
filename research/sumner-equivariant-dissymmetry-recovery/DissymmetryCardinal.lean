import DissymmetryQuotient

namespace SumnerSignedRoster
open SumnerUnrooted SimpleGraph
variable {V : Type*}

private def SumRel {A B : Type*} (r : A → A → Prop) (s : B → B → Prop) :
    A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl b => r a b
  | .inr a, .inr b => s a b
  | _, _ => False

private def quotEquiv {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (e : A ≃ B) (h : ∀ a b, r a b ↔ s (e a) (e b)) : Quot r ≃ Quot s where
  toFun := Quot.lift (fun a => Quot.mk _ (e a)) (fun a b hab => Quot.sound ((h a b).mp hab))
  invFun := Quot.lift (fun b => Quot.mk _ (e.symm b)) (fun a b hab =>
    Quot.sound ((h (e.symm a) (e.symm b)).mpr (by simpa using hab)))
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ a => exact congrArg (Quot.mk _) (e.symm_apply_apply a)
  right_inv := by
    intro q
    induction q using Quot.ind with
    | _ a => exact congrArg (Quot.mk _) (e.apply_symm_apply a)

private def quotSum {A B : Type*} (r : A → A → Prop) (s : B → B → Prop) :
    Quot (SumRel r s) ≃ Quot r ⊕ Quot s where
  toFun := Quot.lift (fun
    | .inl a => .inl (Quot.mk _ a)
    | .inr a => .inr (Quot.mk _ a)) (by
      rintro (a|a) (b|b) h
      · exact congrArg Sum.inl (Quot.sound h)
      · exact False.elim h
      · exact False.elim h
      · exact congrArg Sum.inr (Quot.sound h))
  invFun := fun
    | .inl a => Quot.lift (fun a => Quot.mk _ (.inl a)) (fun _ _ h => Quot.sound h) a
    | .inr a => Quot.lift (fun a => Quot.mk _ (.inr a)) (fun _ _ h => Quot.sound h) a
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ a => cases a <;> rfl
  right_inv := by
    rintro (a|a) <;> induction a using Quot.ind <;> rfl

abbrev VertexObjects (V : Type*) := Σ _T : OrientedTree V, V
abbrev EdgeObjects (V : Type*) := Σ T : OrientedTree V, ↑T.graph.edgeSet
abbrev ExternalObjects (V : Type*) := Σ T : OrientedTree V, T.graph.Dart

def PlainRel (T U : OrientedTree V) : Prop := Nonempty (DirIso T.arcs U.arcs)
def VertexRel (a b : VertexObjects V) : Prop :=
  ∃ f : DirIso a.1.arcs b.1.arcs, f.e a.2 = b.2
def EdgeRel (a b : EdgeObjects V) : Prop :=
  ∃ f : DirIso a.1.arcs b.1.arcs, mapEdge (f.graphIso (T := a.1) (U := b.1)) a.2 = b.2
def ExternalRel (a b : ExternalObjects V) : Prop :=
  ∃ f : DirIso a.1.arcs b.1.arcs, mapDart (f.graphIso (T := a.1) (U := b.1)) a.2 = b.2

abbrev PlainClasses (V : Type*) := Quot (@PlainRel V)
abbrev VertexClasses (V : Type*) := Quot (@VertexRel V)
abbrev EdgeClasses (V : Type*) := Quot (@EdgeRel V)
abbrev ExternalClasses (V : Type*) := Quot (@ExternalRel V)

private def splitMarked : MarkedObjects V ≃ VertexObjects V ⊕ EdgeObjects V where
  toFun
    | ⟨T,.inl v⟩ => .inl ⟨T,v⟩
    | ⟨T,.inr e⟩ => .inr ⟨T,e⟩
  invFun
    | .inl ⟨T,v⟩ => ⟨T,.inl v⟩
    | .inr ⟨T,e⟩ => ⟨T,.inr e⟩
  left_inv := by rintro ⟨T,v|e⟩ <;> rfl
  right_inv := by rintro (⟨T,v⟩|⟨T,e⟩) <;> rfl

private def splitDarted : DartedObjects V ≃ OrientedTree V ⊕ ExternalObjects V where
  toFun
    | ⟨T,none⟩ => .inl T
    | ⟨T,some d⟩ => .inr ⟨T,d⟩
  invFun
    | .inl T => ⟨T,none⟩
    | .inr ⟨T,d⟩ => ⟨T,some d⟩
  left_inv := by rintro ⟨T,_|d⟩ <;> rfl
  right_inv := by rintro (T|⟨T,d⟩) <;> rfl

def splitMarkedClasses : MarkedClasses V ≃ VertexClasses V ⊕ EdgeClasses V :=
  (quotEquiv splitMarked (s := SumRel VertexRel EdgeRel) (by
    rintro ⟨T,v|e⟩ ⟨U,w|h⟩ <;>
      simp [MarkedRel,splitMarked,SumRel,VertexRel,EdgeRel,mapMark]
    rfl)).trans (quotSum _ _)

def splitDartedClasses : DartedClasses V ≃ PlainClasses V ⊕ ExternalClasses V :=
  (quotEquiv splitDarted (s := SumRel PlainRel ExternalRel) (by
    rintro ⟨T,_|d⟩ ⟨U,_|e⟩ <;>
      simp [DartedRel,splitDarted,SumRel,PlainRel,ExternalRel])).trans (quotSum _ _)

noncomputable def orientedDissymmetry [Fintype V] :
    PlainClasses V ⊕ ExternalClasses V ≃ VertexClasses V ⊕ EdgeClasses V :=
  splitDartedClasses.symm.trans (classDissymmetry.trans splitMarkedClasses)

private theorem finite_orientedTree [Finite V] : Finite (OrientedTree V) := by
  classical
  let f (T : OrientedTree V) : V → V → Bool := fun x y => decide (T.arcs x y)
  apply Finite.of_injective f
  intro T U h
  have a : T.arcs = U.arcs := by
    funext x y
    exact propext (by simpa [f] using congrFun (congrFun h x) y)
  have g : T.graph = U.graph := by
    ext x y
    constructor <;> intro had
    · rcases T.cover had with ht|ht
      · exact U.sound (a ▸ ht)
      · exact (U.sound (a ▸ ht)).symm
    · rcases U.cover had with ht|ht
      · exact T.sound (a.symm ▸ ht)
      · exact (T.sound (a.symm ▸ ht)).symm
  cases T
  cases U
  cases a
  cases g
  rfl

private theorem quotMkSurjective {A : Type*} (r : A → A → Prop) : Function.Surjective (Quot.mk r) := by
  intro q
  induction q using Quot.ind with
  | _ a => exact ⟨a,rfl⟩

private theorem finite_externalClasses [Finite V] : Finite (ExternalClasses V) := by
  letI := finite_orientedTree (V := V)
  letI (T : OrientedTree V) : Finite T.graph.Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  exact Finite.of_surjective (Quot.mk _) (quotMkSurjective _)

theorem orientedDissymmetry_card [Fintype V] :
    Nat.card (PlainClasses V) + Nat.card (ExternalClasses V) =
    Nat.card (VertexClasses V) + Nat.card (EdgeClasses V) := by
  letI := finite_orientedTree (V := V)
  letI := finite_externalClasses (V := V)
  letI : Finite (PlainClasses V) := Finite.of_surjective (Quot.mk _) (quotMkSurjective _)
  letI : Finite (VertexClasses V) := Finite.of_surjective (Quot.mk _) (quotMkSurjective _)
  letI : Finite (EdgeClasses V) := Finite.of_surjective (Quot.mk _) (quotMkSurjective _)
  simpa only [Nat.card_sum] using Nat.card_congr (orientedDissymmetry (V := V))

def reversePlain : PlainClasses V → PlainClasses V :=
  Quot.lift (fun t => Quot.mk _ t.reverse) (by
    rintro a b ⟨e⟩
    exact Quot.sound ⟨e.reverse⟩)

def reverseVertex : VertexClasses V → VertexClasses V :=
  Quot.lift (fun a => Quot.mk _ (⟨a.1.reverse,a.2⟩ : VertexObjects V)) (by
    rintro a b ⟨e,he⟩
    exact Quot.sound ⟨e.reverse,he⟩)

def reverseEdge : EdgeClasses V → EdgeClasses V :=
  Quot.lift (fun a => Quot.mk _ (⟨a.1.reverse,a.2⟩ : EdgeObjects V)) (by
    rintro a b ⟨e,he⟩
    exact Quot.sound ⟨e.reverse,he⟩)

def reverseExternal : ExternalClasses V → ExternalClasses V :=
  Quot.lift (fun a => Quot.mk _ (⟨a.1.reverse,a.2⟩ : ExternalObjects V)) (by
    rintro a b ⟨e,he⟩
    exact Quot.sound ⟨e.reverse,he⟩)

private theorem splitMarked_reverse (q : MarkedClasses V) :
    splitMarkedClasses (reverseMarked q) = Sum.map reverseVertex reverseEdge (splitMarkedClasses q) := by
  induction q using Quot.ind with
  | _ a =>
    rcases a with ⟨T,v|e⟩ <;> rfl

private theorem splitDarted_reverse (q : DartedClasses V) :
    splitDartedClasses (reverseDarted q) = Sum.map reversePlain reverseExternal (splitDartedClasses q) := by
  induction q using Quot.ind with
  | _ a =>
    rcases a with ⟨T,_|d⟩ <;> rfl

theorem orientedDissymmetry_reversal [Fintype V] (q : PlainClasses V ⊕ ExternalClasses V) :
    orientedDissymmetry (Sum.map reversePlain reverseExternal q) =
      Sum.map reverseVertex reverseEdge (orientedDissymmetry q) := by
  have h := splitDarted_reverse (splitDartedClasses.symm q)
  rw [Equiv.apply_symm_apply] at h
  have eq : splitDartedClasses.symm (Sum.map reversePlain reverseExternal q) =
      reverseDarted (splitDartedClasses.symm q) := splitDartedClasses.injective (by
        rw [Equiv.apply_symm_apply, h])
  change splitMarkedClasses (classDissymmetry (splitDartedClasses.symm
        (Sum.map reversePlain reverseExternal q))) =
      Sum.map reverseVertex reverseEdge
        (splitMarkedClasses (classDissymmetry (splitDartedClasses.symm q)))
  rw [eq, classDissymmetry_reversal, splitMarked_reverse]

abbrev FixedPoints {A : Type*} (f : A → A) := {a // f a = a}

private def fixedSum {A B : Type*} (f : A → A) (g : B → B) :
    FixedPoints (Sum.map f g) ≃ FixedPoints f ⊕ FixedPoints g where
  toFun
    | ⟨.inl a,h⟩ => .inl ⟨a,Sum.inl.inj h⟩
    | ⟨.inr b,h⟩ => .inr ⟨b,Sum.inr.inj h⟩
  invFun
    | .inl ⟨a,h⟩ => ⟨.inl a,congrArg Sum.inl h⟩
    | .inr ⟨b,h⟩ => ⟨.inr b,congrArg Sum.inr h⟩
  left_inv := by rintro ⟨a|b,h⟩ <;> rfl
  right_inv := by rintro (⟨a,ha⟩|⟨b,hb⟩) <;> rfl

noncomputable def orientedFixedDissymmetry [Fintype V] :
    FixedPoints (@reversePlain V) ⊕ FixedPoints (@reverseExternal V) ≃
      FixedPoints (@reverseVertex V) ⊕ FixedPoints (@reverseEdge V) := by
  have mid : FixedPoints (Sum.map (@reversePlain V) (@reverseExternal V)) ≃
      FixedPoints (Sum.map (@reverseVertex V) (@reverseEdge V)) := by
    apply (orientedDissymmetry (V := V)).subtypeEquiv
    intro q
    change Sum.map reversePlain reverseExternal q = q ↔
      Sum.map reverseVertex reverseEdge (orientedDissymmetry q) = orientedDissymmetry q
    rw [← orientedDissymmetry_reversal]
    exact orientedDissymmetry.injective.eq_iff.symm
  exact (fixedSum _ _).symm.trans (mid.trans (fixedSum _ _))

theorem orientedFixedDissymmetry_card [Fintype V] :
    Nat.card (FixedPoints (@reversePlain V)) + Nat.card (FixedPoints (@reverseExternal V)) =
      Nat.card (FixedPoints (@reverseVertex V)) + Nat.card (FixedPoints (@reverseEdge V)) := by
  letI := finite_orientedTree (V := V)
  letI := finite_externalClasses (V := V)
  letI : Finite (PlainClasses V) := Finite.of_surjective (Quot.mk _) (quotMkSurjective _)
  letI : Finite (VertexClasses V) := Finite.of_surjective (Quot.mk _) (quotMkSurjective _)
  letI : Finite (EdgeClasses V) := Finite.of_surjective (Quot.mk _) (quotMkSurjective _)
  simpa only [Nat.card_sum] using Nat.card_congr (orientedFixedDissymmetry (V := V))

#print axioms orientedDissymmetry_reversal
#print axioms orientedFixedDissymmetry_card
#print axioms orientedDissymmetry
#print axioms orientedDissymmetry_card
end SumnerSignedRoster
