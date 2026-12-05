import Init.Omega

namespace AllThreeSupportCore

/-- A disjoint tuple cannot contain two shortcuts (pair gates), and a
single shortcut forces a second (the shortcut's foreign anchor). -/
theorem only_baselines (x y z : Bool)
    (hx : x = true → (y = true ∨ z = true))
    (hy : y = true → (x = true ∨ z = true))
    (hz : z = true → (x = true ∨ y = true))
    (gxy : ¬ (x = true ∧ y = true))
    (gxz : ¬ (x = true ∧ z = true))
    (gyz : ¬ (y = true ∧ z = true)) :
    x = false ∧ y = false ∧ z = false := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem gate_chain (U : Int) (p : 0 < U) :
    0 < 200*U ∧ 100*U < 200*U ∧ -400*U < 200*U ∧
    0 < 300*U ∧ -300*U < 300*U ∧ 100*U < 300*U := by omega

/-- Into a gate, favored old coordinate and competitor lie within one U
of each other; its own gate offset is 100U and the rest at most zero. -/
theorem into_gate (U r ah bh b : Int)
    (p : 0 < U) (rq : r ≤ U) (aq : ah ≤ U) (bn : 0 ≤ bh)
    (bg : b ≤ 0) :
    0 < 100*U-r-ah ∧ b-r-bh < 100*U-r-ah := by omega

/-- From a gate into its next anchor, own gate offset is -100U, all
others nonnegative, anchor offsets in [-8U,0]. -/
theorem out_gate (U t ah bh b : Int)
    (p : 0 < U) (t0 : 0 ≤ t) (aq : -8*U ≤ ah) (bq : bh ≤ 0)
    (bg : 0 ≤ b) :
    0 < 100*U+t+ah ∧ t+bh-b < 100*U+t+ah := by omega

/-- Arbitrary old competitors have at most U difference, whereas the
assigned label at either anchor is lower by at least 3U. -/
theorem spoke (U r t ah bh zo yo : Int)
    (p : 0 < U) (tr : t-r ≤ U)
    (za : -ah ≥ 4*U) (bc : bh-ah ≥ 3*U)
    (po : 0 ≤ zo) (qb : yo ≤ U) :
    0 < r+zo-t-ah ∧ r+yo-t-bh < r+zo-t-ah := by omega

#print axioms only_baselines
#print axioms gate_chain
#print axioms into_gate
#print axioms out_gate
#print axioms spoke
end AllThreeSupportCore
