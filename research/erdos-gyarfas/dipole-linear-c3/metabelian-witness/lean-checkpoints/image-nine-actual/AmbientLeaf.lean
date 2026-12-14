import Payload
import SignedSlitRows

namespace NineAdapter
open NineDag IntegerWitnessChecker AtlasImageChecker

/-- Ambient meaning of the numeric terminal carrier and displacement.
Only coordinates modulo the atlas modulus ever reach these interfaces. -/
structure AmbientReadout {M J : Type} [AddCommGroup M] [AddCommGroup J]
    (s : ImageSpec) (T : M ≃+ M) (a b : M) (inc : J →+ M)
    (ev : Eval s.dim M) (toCarry : Row → J) : Prop where
  lin : ∀ r : Row, ev (vec s.dim r) =
    r.getD 0 0 • a + r.getD 1 0 • b + inc (toCarry r)
  inj : Function.Injective inc
  properA : ∀ c, a ≠ inc c
  properB : ∀ c, b ≠ inc c
  residueZero : ∀ r, residueRow s r = true → toCarry r = 0 → ∀ x ∈ r.drop 2, x = 0
  imageZero : ∀ (r ans : Row) (k : Nat), k < s.first.length →
    SignedSlitRows.displacement T (ev (vec s.dim r)) = 0 →
    atCoordinate (s.report r ans) k = 0

theorem ambientLeafModel {M J : Type} [AddCommGroup M] [AddCommGroup J]
    {s : ImageSpec} {T : M ≃+ M} {a b : M} {inc : J →+ M}
    {ev : Eval s.dim M} {toCarry : Row → J}
    (R : AmbientReadout s T a b inc ev toCarry) : LeafSoundness s ev := by
  constructor
  · intro r ans dim h hr
    obtain ⟨j,hj⟩ := h
    have jj : j.val < s.first.length := dim ▸ j.isLt
    have hz : SignedSlitRows.displacement T (ev (vec s.dim r)) = 0 := by
      change ev (vec s.dim r) = 0 at hr
      rw [hr]
      simp [SignedSlitRows.displacement]
    exact hj (R.imageZero r ans j.val jj hz)
  · intro r h hn
    simp only [pureObstruction,Bool.and_eq_true,beq_iff_eq] at h
    have V : ev (vec s.dim r) = 0 := hn
    rw [R.lin r,h.1.1.2,h.1.2,zero_zsmul,zero_zsmul,zero_add,zero_add] at V
    have c0 : toCarry r = 0 := R.inj (V.trans inc.map_zero.symm)
    obtain ⟨x,hx,hx0⟩ := List.any_eq_true.mp h.2
    have hzero := R.residueZero r h.1.1.1 c0 x hx
    simp [hzero] at hx0
  · intro r h hn
    simp only [properObstruction,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    have V : ev (vec s.dim r) = 0 := hn
    rw [R.lin r] at V
    rcases h.2 with ha|hb
    · rw [ha.1,ha.2,one_zsmul,zero_zsmul,add_zero] at V
      exact R.properA (-toCarry r) (by rw [map_neg]; exact eq_neg_iff_add_eq_zero.mpr V)
    · rw [hb.1,hb.2,zero_zsmul,one_zsmul,zero_add] at V
      exact R.properB (-toCarry r) (by rw [map_neg]; exact eq_neg_iff_add_eq_zero.mpr V)

#print axioms ambientLeafModel
end NineAdapter
