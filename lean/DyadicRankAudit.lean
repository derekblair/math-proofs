import Lean.Util.CollectAxioms
import MathProofs.DyadicRank

/-! Statement checks on neighbor-set inputs and an exhaustive declaration audit. -/
open DyadicRank
open scoped Classical

section
variable {V : Type} [Fintype V] [DecidableEq V]

example (o : Order V) (N : V → Finset V) (u v : V → ℚ) (ws : Fin 3 → List (V → ℚ)) :
    parallel o (adj N) u v ws =
      ∑ x, ∑ y, u x * v y *
        ∑ f : (i : Fin 3) → Fin (ws i).length → V, ∏ i, walk (adj N) (ws i) x y (f i) :=
  parallel_literal o _ _ _ _

example (o : Order V) (N : V → Finset V) (h : ∀ x, x ∉ N x) (p : ℕ) :
    biclique o N (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1) =
      ∑ x, ∑ y, if x ≠ y then
        ∑ f : Fin p → V, if Function.Injective f ∧
          ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i)
          then (1 : ℚ) else 0 else 0 := by
  rw [biclique_literal o N h]
  simp
end

#check DyadicRank.path_width
#check DyadicRank.cycles_literal
#check DyadicRank.biclique_literal
#check DyadicRank.parallel_literal
#check DyadicRank.treeCharge_le
#print axioms DyadicCycleCount.oneTaggedBlock
#print axioms DyadicCycleCount.groupMixedTerm
#print axioms DyadicCycleCount.occupiedMixedTrace
#print axioms DyadicCycleCount.fourth_trace
#print axioms DyadicRank.factor_exists
#print axioms DyadicRank.coord_bound
#print axioms DyadicRank.balanced_eq
#print axioms DyadicRank.path_width
#print axioms DyadicRank.dyadic_eq
#print axioms DyadicRank.parallel_literal
#print axioms DyadicRank.biclique_literal
#print axioms DyadicRank.biclique_copies
#print axioms DyadicRank.cycles_literal
#print axioms DyadicRank.theta_exponent
#print axioms DyadicRank.treeCharge_le

open Lean

#eval show CoreM Unit from do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.DyadicRank).isPrefixOf m then
      modules := modules + 1
      for n in data.constNames do
        let some info := env.find? n | throwError "Missing declaration {n} in {m}"
        if info.isTheorem then theorems := theorems + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do
            throwError "{n} in {m} relies on {ax}"
          used := used.insert ax
        checked := checked + 1
      IO.println s!"{m} {data.constNames.size}"
  unless modules == 11 && checked > 0 do
    throwError "Unexpected scope: {modules} modules with {checked} declarations"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} THEOREMS={theorems}"
  IO.println s!"AXIOMS={used.size} NONSTANDARD=0"
