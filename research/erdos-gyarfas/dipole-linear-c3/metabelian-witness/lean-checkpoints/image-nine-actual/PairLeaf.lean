import AmbientLeaf
import SlitCodeCoordinates
import Mathlib.Tactic.Ring

namespace NineAdapter
open NineDag IntegerWitnessChecker AtlasImageChecker
abbrev Grid3 := ZMod 3 × ZMod 3

structure PairParams where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
  i0 : Int
  i1 : Int
  j0 : Int
  j1 : Int

abbrev PairParams.spec (p : PairParams) : ImageSpec :=
  ⟨3,[[p.m00,p.m01],[p.m10,p.m11]],[p.i0,p.i1],[p.j0,p.j1]⟩

def PairParams.action (p : PairParams) (v : Grid3) : Grid3 :=
  ((p.m00 : ZMod 3)*v.1+(p.m01 : ZMod 3)*v.2,
   (p.m10 : ZMod 3)*v.1+(p.m11 : ZMod 3)*v.2)

abbrev PairParams.left (p : PairParams) : Grid3 := (p.i0,p.i1)
abbrev PairParams.right (p : PairParams) : Grid3 := (p.j0,p.j1)

variable {G : Type} [AddCommGroup G]

abbrev pairEval (p : PairParams) (a b : G) (inc : Grid3 →+ G) : Eval p.spec.dim G :=
  SlitCodeCoordinates.linear4 a b (inc (1,0)) (inc (0,1))

def pairCarry (r : Row) : Grid3 := ((r.getD 2 0 : ZMod 3),(r.getD 3 0 : ZMod 3))

theorem pairEval_def (p : PairParams) (a b : G) (inc : Grid3 →+ G) (r : Row) :
    pairEval p a b inc (vec p.spec.dim r) =
      r.getD 0 0 • a + r.getD 1 0 • b + inc (pairCarry r) := by
  let u := r.getD 2 0
  let v := r.getD 3 0
  change r.getD 0 0 • a + r.getD 1 0 • b + u • inc (1,0) + v • inc (0,1) =
    r.getD 0 0 • a + r.getD 1 0 • b + inc ((u : ZMod 3),(v : ZMod 3))
  rw [← map_zsmul, ← map_zsmul]
  have hc : u • ((1,0) : Grid3) + v • ((0,1) : Grid3) = ((u : ZMod 3),(v : ZMod 3)) := by
    apply Prod.ext <;> simp
  rw [← hc,map_add]
  abel

def PairParams.imageCoord (p : PairParams) (r : Row) : Int × Int :=
  (p.m00*r.getD 2 0+p.m01*r.getD 3 0-r.getD 2 0+r.getD 0 0*p.i0+r.getD 1 0*p.j0,
   p.m10*r.getD 2 0+p.m11*r.getD 3 0-r.getD 3 0+r.getD 0 0*p.i1+r.getD 1 0*p.j1)

private theorem dot2 (a b : Int) (r : Row) :
    dot [a,b] (r.drop 2) = a*r.getD 2 0+b*r.getD 3 0 := by
  rcases r with _|⟨u,_|⟨v,_|⟨x,_|⟨y,rs⟩⟩⟩⟩ <;> simp [dot,List.getD]

private theorem reportFirst (p : PairParams) (r ans : Row) :
    atCoordinate (p.spec.report r ans) 0 = (p.imageCoord r).1 % 3 := by
  change (dot [p.m00,p.m01] (r.drop 2)-r.getD 2 0+r.getD 0 0*p.i0+r.getD 1 0*p.j0)%3 = _
  rw [dot2]
  rfl

private theorem reportSecond (p : PairParams) (r ans : Row) :
    atCoordinate (p.spec.report r ans) 1 = (p.imageCoord r).2 % 3 := by
  change (dot [p.m10,p.m11] (r.drop 2)-r.getD 3 0+r.getD 0 0*p.i1+r.getD 1 0*p.j1)%3 = _
  rw [dot2]
  rfl

structure PairAmbient (p : PairParams) (T : G ≃+ G) (a b : G) (inc : Grid3 →+ G) : Prop where
  inj : Function.Injective inc
  intertwines : ∀ c : Grid3, T (inc c) = inc (p.action c)
  first : SignedSlitRows.displacement T a = inc p.left
  second : SignedSlitRows.displacement T b = inc p.right
  properA : ∀ c : Grid3, a ≠ inc c
  properB : ∀ c : Grid3, b ≠ inc c

theorem pairDisplacement (p : PairParams) (T : G ≃+ G) (a b : G) (inc : Grid3 →+ G)
    (H : PairAmbient p T a b inc) (r : Row) :
    SignedSlitRows.displacement T (pairEval p a b inc (vec p.spec.dim r)) =
      inc ((p.imageCoord r).1,(p.imageCoord r).2) := by
  rw [pairEval_def]
  change SignedSlitRows.displacementHom T (_ + _ + _) = _
  rw [map_add,map_add,map_zsmul,map_zsmul]
  have hA : SignedSlitRows.displacementHom T a = inc p.left := H.first
  have hB : SignedSlitRows.displacementHom T b = inc p.right := H.second
  rw [hA,hB]
  have hC : SignedSlitRows.displacementHom T (inc (pairCarry r)) =
      inc (p.action (pairCarry r)-pairCarry r) := by
    change T (inc (pairCarry r)) - inc (pairCarry r) = _
    rw [H.intertwines, map_sub]
  rw [hC,← map_zsmul,← map_zsmul,← map_add,← map_add]
  apply congrArg inc
  apply Prod.ext <;>
    simp [PairParams.action,PairParams.imageCoord,pairCarry,Int.cast_add,Int.cast_sub,Int.cast_mul,
      zsmul_eq_mul] <;> ring

private theorem cast_zero_mod (x : Int) (h : (x : ZMod 3) = 0) : x % 3 = 0 :=
  Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h)

private theorem pairResidue (p : PairParams) (r : Row) (h : residueRow p.spec r = true)
    (hc : pairCarry r = 0) : ∀ x ∈ r.drop 2, x = 0 := by
  simp only [residueRow,Bool.and_eq_true,beq_iff_eq] at h
  have hl := h.1
  change r.length = 4 at hl
  rcases r with _|⟨u,_|⟨v,_|⟨x,_|⟨y,rs⟩⟩⟩⟩
  all_goals try simp at hl
  subst rs
  have hx : 0 ≤ x ∧ x < 3 := of_decide_eq_true (List.all_eq_true.mp h.2 x (by simp))
  have hy : 0 ≤ y ∧ y < 3 := of_decide_eq_true (List.all_eq_true.mp h.2 y (by simp))
  have tx := cast_zero_mod x (congrArg Prod.fst hc)
  have ty := cast_zero_mod y (congrArg Prod.snd hc)
  have ex : x = 0 := by omega
  have ey : y = 0 := by omega
  simp [ex,ey]

theorem pairAmbientReadout (p : PairParams) (T : G ≃+ G) (a b : G)
    (inc : Grid3 →+ G) (H : PairAmbient p T a b inc) :
    AmbientReadout p.spec T a b inc (pairEval p a b inc) pairCarry := by
  refine ⟨pairEval_def p a b inc,H.inj,H.properA,H.properB,pairResidue p,?_⟩
  intro r ans i hi hz
  rw [pairDisplacement p T a b inc H r] at hz
  have hv : (((p.imageCoord r).1 : ZMod 3),((p.imageCoord r).2 : ZMod 3)) = (0:Grid3) :=
    H.inj (hz.trans inc.map_zero.symm)
  change i < 2 at hi
  have is : i = 0 ∨ i = 1 := by omega
  rcases is with h|h
  · rw [h,reportFirst]
    exact cast_zero_mod _ (congrArg Prod.fst hv)
  · rw [h,reportSecond]
    exact cast_zero_mod _ (congrArg Prod.snd hv)

theorem pairLeafModel (p : PairParams) (T : G ≃+ G) (a b : G)
    (inc : Grid3 →+ G) (H : PairAmbient p T a b inc) :
    LeafSoundness p.spec (pairEval p a b inc) :=
  ambientLeafModel (pairAmbientReadout p T a b inc H)

theorem pairInitial (p : PairParams) (a b : G) (inc : Grid3 →+ G) :
    Hold (pairEval p a b inc) [[0,0,3,0],[0,0,0,3]] := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with hr|hr <;>
    subst r <;> unfold Ann <;> rw [pairEval_def] <;>
    have h : (3 : ZMod 3) = 0 := by decide
  · change (0:Int) • a + (0:Int) • b + inc (3,0) = 0
    rw [h]
    simp
    exact inc.map_zero
  · change (0:Int) • a + (0:Int) • b + inc (0,3) = 0
    rw [h]
    simp
    exact inc.map_zero

#print axioms pairLeafModel
#print axioms pairInitial
end NineAdapter
