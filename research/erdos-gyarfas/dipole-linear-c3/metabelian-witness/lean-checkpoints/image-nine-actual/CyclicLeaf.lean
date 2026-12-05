import AmbientLeaf
import SlitCodeCoordinates
import Mathlib.Tactic.Ring

namespace NineAdapter
open NineDag IntegerWitnessChecker AtlasImageChecker

structure CyclicParams where
  m0 : Int
  i0 : Int
  j0 : Int

abbrev CyclicParams.spec (p : CyclicParams) : ImageSpec := ⟨9,[[p.m0]],[p.i0],[p.j0]⟩

def CyclicParams.action (p : CyclicParams) (v : ZMod 9) : ZMod 9 := (p.m0 : ZMod 9)*v

abbrev CyclicParams.left (p : CyclicParams) : ZMod 9 := p.i0
abbrev CyclicParams.right (p : CyclicParams) : ZMod 9 := p.j0

variable {G : Type} [AddCommGroup G]

abbrev cyclicEval (p : CyclicParams) (a b : G) (inc : ZMod 9 →+ G) : Eval p.spec.dim G :=
  SlitCodeCoordinates.linear3 a b (inc 1)

def cyclicCarry (r : Row) : ZMod 9 := r.getD 2 0

theorem cyclicEval_def (p : CyclicParams) (a b : G) (inc : ZMod 9 →+ G) (r : Row) :
    cyclicEval p a b inc (vec p.spec.dim r) =
      r.getD 0 0 • a + r.getD 1 0 • b + inc (cyclicCarry r) := by
  change r.getD 0 0 • a + r.getD 1 0 • b + r.getD 2 0 • inc 1 =
    r.getD 0 0 • a + r.getD 1 0 • b + inc (cyclicCarry r)
  rw [← map_zsmul]
  simp [cyclicCarry]

def CyclicParams.imageCoord (p : CyclicParams) (r : Row) : Int :=
  p.m0*r.getD 2 0-r.getD 2 0+r.getD 0 0*p.i0+r.getD 1 0*p.j0

private theorem dot1 (a : Int) (r : Row) :
    dot [a] (r.drop 2) = a*r.getD 2 0 := by
  rcases r with _|⟨u,_|⟨v,_|⟨x,rs⟩⟩⟩ <;> simp [dot,List.getD]

private theorem report0 (p : CyclicParams) (r ans : Row) :
    atCoordinate (p.spec.report r ans) 0 = p.imageCoord r % 9 := by
  change (dot [p.m0] (r.drop 2)-r.getD 2 0+r.getD 0 0*p.i0+r.getD 1 0*p.j0)%9 = _
  rw [dot1]
  rfl

structure CyclicAmbient (p : CyclicParams) (T : G ≃+ G) (a b : G)
    (inc : ZMod 9 →+ G) : Prop where
  inj : Function.Injective inc
  intertwines : ∀ c : ZMod 9, T (inc c) = inc (p.action c)
  first : SignedSlitRows.displacement T a = inc p.left
  second : SignedSlitRows.displacement T b = inc p.right
  properA : ∀ c, a ≠ inc c
  properB : ∀ c, b ≠ inc c

theorem cyclicDisplacement (p : CyclicParams) (T : G ≃+ G) (a b : G) (inc : ZMod 9 →+ G)
    (H : CyclicAmbient p T a b inc) (r : Row) :
    SignedSlitRows.displacement T (cyclicEval p a b inc (vec p.spec.dim r)) =
      inc (p.imageCoord r) := by
  rw [cyclicEval_def]
  change SignedSlitRows.displacementHom T (_ + _ + _) = _
  rw [map_add,map_add,map_zsmul,map_zsmul]
  have hA : SignedSlitRows.displacementHom T a = inc p.left := H.first
  have hB : SignedSlitRows.displacementHom T b = inc p.right := H.second
  rw [hA,hB]
  have hC : SignedSlitRows.displacementHom T (inc (cyclicCarry r)) =
      inc (p.action (cyclicCarry r)-cyclicCarry r) := by
    change T (inc (cyclicCarry r)) - inc (cyclicCarry r) = _
    rw [H.intertwines, map_sub]
  rw [hC,← map_zsmul,← map_zsmul,← map_add,← map_add]
  apply congrArg inc
  simp [CyclicParams.action,CyclicParams.imageCoord,cyclicCarry,Int.cast_add,Int.cast_sub,Int.cast_mul,
      zsmul_eq_mul] <;> ring

private theorem cast_zero_mod (x : Int) (h : (x : ZMod 9) = 0) : x % 9 = 0 :=
  Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd x 9).mp h)

private theorem cyclicResidue (p : CyclicParams) (r : Row) (h : residueRow p.spec r = true)
    (hc : cyclicCarry r = 0) : ∀ x ∈ r.drop 2, x = 0 := by
  simp only [residueRow,Bool.and_eq_true,beq_iff_eq] at h
  have hl := h.1
  change r.length = 3 at hl
  rcases r with _|⟨u,_|⟨v,_|⟨x,rs⟩⟩⟩
  all_goals try simp at hl
  subst rs
  have hx : 0 ≤ x ∧ x < 9 := of_decide_eq_true (List.all_eq_true.mp h.2 x (by simp))
  have tx := cast_zero_mod x hc
  have ex : x = 0 := by omega
  simp [ex]

theorem cyclicAmbientReadout (p : CyclicParams) (T : G ≃+ G) (a b : G)
    (inc : ZMod 9 →+ G) (H : CyclicAmbient p T a b inc) :
    AmbientReadout p.spec T a b inc (cyclicEval p a b inc) cyclicCarry := by
  refine ⟨cyclicEval_def p a b inc,H.inj,H.properA,H.properB,cyclicResidue p,?_⟩
  intro r ans i hi hz
  rw [cyclicDisplacement p T a b inc H r] at hz
  have hv : (p.imageCoord r : ZMod 9) = 0 := H.inj (hz.trans inc.map_zero.symm)
  change i < 1 at hi
  have is : i = 0 := by omega
  rw [is,report0]
  exact cast_zero_mod _ hv

theorem cyclicLeafModel (p : CyclicParams) (T : G ≃+ G) (a b : G)
    (inc : ZMod 9 →+ G) (H : CyclicAmbient p T a b inc) :
    LeafSoundness p.spec (cyclicEval p a b inc) :=
  ambientLeafModel (cyclicAmbientReadout p T a b inc H)

theorem cyclicInitial (p : CyclicParams) (a b : G) (inc : ZMod 9 →+ G) :
    Hold (cyclicEval p a b inc) [[0,0,9]] := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  unfold Ann
  rw [cyclicEval_def]
  have h : (9 : ZMod 9) = 0 := by decide
  change (0:Int) • a + (0:Int) • b + inc 9 = 0
  rw [h]
  simp

#print axioms cyclicLeafModel
#print axioms cyclicInitial
end NineAdapter
