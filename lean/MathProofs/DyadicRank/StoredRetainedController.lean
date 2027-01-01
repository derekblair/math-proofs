import MathProofs.DyadicRank.StoredRetainedSize

/-! Use the compiled program on every partition. The proof of the
controller contract is independent of all word and bank limits. -/
noncomputable section
namespace DyadicRank.StoredRetained
open StoredBit StoredBody StoredLift
open StoredPad (hostList order)
variable {n p q b r : ℕ} [Fact q.Prime]
  {N : Pattern.Host n} {o : Order (Fin (n+n))} {a : Fin n}
  {A : Hier.Store (Fin (n+n)) (ZMod q) (depth o)}

theorem lowered (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : Hier.Holds (Sparse.edge (ZMod q) (hostList N a)) (depth o) o.vertices A)
    (hf : Hier.Fits r (depth o) A) (z : Pattern.Weight p n) :
    let P := emit p b o (hostList N a) A
    StoredLift.grouped (Lower.plan q a P) N z := by
  let P := emit p b o (hostList N a) A
  let c := Lower.plan q a P
  change StoredLift.grouped c N z
  intro j u hu
  have h (i : Pattern.Role p × Fin n) :
      let v := weights q z
      primal c v u = ((Raw.mass (Pattern.grouped (Pattern.loose p N) u) z : ℤ) : ZMod q) ∧
      deriv c v (direction v i) u =
        ((Raw.mass (Pattern.grouped (Pattern.atSite N i) u) z : ℤ) : ZMod q) := by
    have he := Lower.plan_value a P (weights q z) (direction (weights q z) i) u
    have hh := emit_grouped hq ho hr hp ha hf hu z i
    have he' := he.symm
    change StoredSynth.result P (sites p n (markedLoad q z i a u)) =
      dual (primal c (weights q z) u,deriv c (weights q z) (direction (weights q z) i) u) at he'
      -- The same dual comparison supplies the scalar at any mark.
    dsimp only at hh
    rw [he'] at hh
    exact hh
  cases j with
  | none => exact (h (none,a)).1
  | some i => exact (h i).2

end DyadicRank.StoredRetained
