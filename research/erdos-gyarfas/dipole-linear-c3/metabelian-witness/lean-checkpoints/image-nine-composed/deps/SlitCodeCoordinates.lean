import SlitDagReadout
import Mathlib.Data.ZMod.Basic

namespace SlitCodeCoordinates
open SignedSlitRows IntegerWitnessChecker

variable {M : Type} [AddCommGroup M]

def linear4 (a b u v : M) : (Fin 4 → Int) →+ M where
  toFun r := r 0 • a + r 1 • b + r 2 • u + r 3 • v
  map_zero' := by simp
  map_add' r s := by simp only [Pi.add_apply,add_zsmul] <;> abel

def linear3 (a b u : M) : (Fin 3 → Int) →+ M where
  toFun r := r 0 • a + r 1 • b + r 2 • u
  map_zero' := by simp
  map_add' r s := by simp only [Pi.add_apply,add_zsmul] <;> abel

theorem linear3_readout (a b : M) (inc : ZMod 9 →+ M)
    (p q r : Int) (z : Row (ZMod 9))
    (hp : p = z.first) (hq : q = z.second) (hr : (r : ZMod 9) = z.carry) :
    linear3 a b (inc 1) (vec 3 [p,q,r]) = relationEval a b (embedRow inc z) := by
  simp only [linear3, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    relationEval, embedRow]
  change p • a + q • b + r • inc 1 = z.first • a + z.second • b + inc z.carry
  rw [hp,hq,← map_zsmul]
  rw [zsmul_one,hr]

theorem linear4_readout (a b : M) (inc : (ZMod 3 × ZMod 3) →+ M)
    (p q r s : Int) (z : Row (ZMod 3 × ZMod 3))
    (hp : p = z.first) (hq : q = z.second)
    (hr : (r : ZMod 3) = z.carry.1) (hs : (s : ZMod 3) = z.carry.2) :
    linear4 a b (inc (1,0)) (inc (0,1)) (vec 4 [p,q,r,s]) =
      relationEval a b (embedRow inc z) := by
  simp only [linear4, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    relationEval, embedRow]
  change p • a + q • b + r • inc (1,0) + s • inc (0,1) =
    z.first • a + z.second • b + inc z.carry
  rw [hp,hq,← map_zsmul,← map_zsmul]
  have he : r • ((1,0) : ZMod 3 × ZMod 3) +
      s • ((0,1) : ZMod 3 × ZMod 3) = z.carry := by
    apply Prod.ext
    · simpa using hr
    · simpa using hs
  rw [← he, map_add]
  abel

#print axioms linear3_readout
#print axioms linear4_readout
end SlitCodeCoordinates
