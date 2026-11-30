import DissymmetryMarks

namespace SumnerSignedRoster
open SumnerUnrooted SimpleGraph
variable {V : Type*}

abbrev MarkedObjects (V : Type*) := Σ T : OrientedTree V, Mark T.graph
abbrev DartedObjects (V : Type*) := Σ T : OrientedTree V, Option T.graph.Dart

def MarkedRel (a b : MarkedObjects V) : Prop :=
  ∃ f : DirIso a.1.arcs b.1.arcs, mapMark (f.graphIso (T := a.1) (U := b.1)) a.2 = b.2

def DartedRel (a b : DartedObjects V) : Prop :=
  ∃ f : DirIso a.1.arcs b.1.arcs, a.2.map (mapDart (f.graphIso (T := a.1) (U := b.1))) = b.2

abbrev MarkedClasses (V : Type*) := Quot (@MarkedRel V)
abbrev DartedClasses (V : Type*) := Quot (@DartedRel V)

noncomputable def classExpand [Fintype V] : DartedClasses V → MarkedClasses V :=
  Quot.lift (fun a => Quot.mk _ (⟨a.1,(dissymmetryMarks a.1.tree) a.2⟩ : MarkedObjects V)) (by
    rintro a b ⟨e,he⟩
    apply Quot.sound
    refine ⟨e,?_⟩
    change mapMark (e.graphIso (T := a.1) (U := b.1)) (expandMark a.1.tree a.2) =
       expandMark b.1.tree b.2
    rw [← expandMark_natural, he])

noncomputable def classCompress [Fintype V] : MarkedClasses V → DartedClasses V :=
  Quot.lift (fun a => Quot.mk _ (⟨a.1,(dissymmetryMarks a.1.tree).symm a.2⟩ : DartedObjects V)) (by
    rintro a b ⟨e,he⟩
    apply Quot.sound
    refine ⟨e,?_⟩
    change ((dissymmetryMarks a.1.tree).symm a.2).map (mapDart (e.graphIso (T := a.1) (U := b.1))) =
      (dissymmetryMarks b.1.tree).symm b.2
    rw [← dissymmetryMarks_inverse_natural,he])

/-- Actual oriented tree isomorphism classes, not a cardinal equality on
raw labeled trees. The external dart and the underlying graph marks
are part of the equivalence relations. -/
noncomputable def classDissymmetry [Fintype V] : DartedClasses V ≃ MarkedClasses V where
  toFun := classExpand
  invFun := classCompress
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ a =>
      change Quot.mk _ (⟨a.1,(dissymmetryMarks a.1.tree).symm
        ((dissymmetryMarks a.1.tree) a.2)⟩ : DartedObjects V) = _
      rw [Equiv.symm_apply_apply]
  right_inv := by
    intro q
    induction q using Quot.ind with
    | _ a =>
      change Quot.mk _ (⟨a.1,(dissymmetryMarks a.1.tree)
        ((dissymmetryMarks a.1.tree).symm a.2)⟩ : MarkedObjects V) = _
      rw [Equiv.apply_symm_apply]

def reverseMarked : MarkedClasses V → MarkedClasses V :=
  Quot.lift (fun a => Quot.mk _ (⟨a.1.reverse,a.2⟩ : MarkedObjects V)) (by
    rintro a b ⟨e,he⟩
    exact Quot.sound ⟨e.reverse,he⟩)

def reverseDarted : DartedClasses V → DartedClasses V :=
  Quot.lift (fun a => Quot.mk _ (⟨a.1.reverse,a.2⟩ : DartedObjects V)) (by
    rintro a b ⟨e,he⟩
    exact Quot.sound ⟨e.reverse,he⟩)

/-- Reversal leaves the external arrow fixed and only reverses the actual
arc relation. The quotient bijection commutes with this involution. -/
theorem classDissymmetry_reversal [Fintype V] (q : DartedClasses V) :
    classDissymmetry (reverseDarted q) = reverseMarked (classDissymmetry q) := by
  induction q using Quot.ind
  rfl

theorem classDissymmetry_card [Fintype V] :
    Nat.card (DartedClasses V) = Nat.card (MarkedClasses V) :=
  Nat.card_congr classDissymmetry

noncomputable def fixedClassDissymmetry [Fintype V] :
    {q : DartedClasses V // reverseDarted q = q} ≃
    {q : MarkedClasses V // reverseMarked q = q} :=
  classDissymmetry.subtypeEquiv (fun q => by
    rw [← classDissymmetry_reversal]
    exact classDissymmetry.injective.eq_iff.symm)

theorem fixedClassDissymmetry_card [Fintype V] :
    Nat.card {q : DartedClasses V // reverseDarted q = q} =
    Nat.card {q : MarkedClasses V // reverseMarked q = q} :=
  Nat.card_congr fixedClassDissymmetry

#print axioms classDissymmetry
#print axioms classDissymmetry_reversal
#print axioms classDissymmetry_card
#print axioms fixedClassDissymmetry_card
end SumnerSignedRoster
