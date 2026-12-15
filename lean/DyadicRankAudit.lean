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

example : (discover [false, true] [false, true]
    (Matrix.of fun i j => if i = j then 1 else 0)).length = 2 := by
  simp [discover, DyadicRank.residual]

example : Bits.plus 4 11 9 8 = (6, 10) := by decide
example : Bits.times 4 11 9 4 8 = (6, 80) := by decide

example : signedCRT [3,5] (by decide) 7 (fun p => ((-7 : ℤ) : ZMod p)) = -7 := by
  apply signedCRT_exact _ _ _ _ _ _ _ _ (fun _ _ => rfl)
  · simp
  · decide
  · decide

#check DyadicRank.Net.scalar_eq
#check DyadicRank.Net.requests_width
#check DyadicRank.Binary.eval_hist
#check DyadicRank.Necklace.count_eq
#check DyadicRank.raw_rank
#check DyadicRank.Patch.apply_bound
#check DyadicRank.Raw.output_exact
#check DyadicRank.Raw.residue_count
#check DyadicRank.Tape.conditioned
#check DyadicRank.treeTiles_le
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

#print axioms DyadicRank.residual_rank_lt
#print axioms DyadicRank.recover_spec
#print axioms DyadicRank.raw_rank
#print axioms DyadicRank.Patch.apply_bound
#print axioms DyadicRank.Patch.path_apply
#print axioms DyadicRank.Raw.mem_maps
#print axioms DyadicRank.treeTiles_le
#print axioms DyadicRank.enough_primes
#print axioms DyadicRank.primes_spec
#print axioms DyadicRank.prime_bound
#print axioms DyadicRank.signedCRT_exact
#print axioms DyadicRank.reconstruct_exact
#print axioms DyadicRank.Tape.sweep_correct
#print axioms DyadicRank.Tape.sweep_cost
#print axioms DyadicRank.Tape.compile_correct
#print axioms DyadicRank.Tape.conditioned
#print axioms DyadicRank.Tape.profiles_eq
#print axioms DyadicRank.Raw.mass_bound
#print axioms DyadicRank.Raw.reverse_cost
#print axioms DyadicRank.Raw.output_exact
#print axioms DyadicRank.Raw.residue_count
#print axioms DyadicRank.Bits.plus_spec
#print axioms DyadicRank.Bits.times_spec
#print axioms DyadicRank.Gram.cap_bits
#print axioms DyadicRank.Gram.gram_rank
#print axioms DyadicRank.Gram.scaled
#print axioms DyadicRank.Gram.good_det
#print axioms DyadicRank.Gram.crt_exact

#print axioms DyadicRank.bicliqueCount_eq
#print axioms DyadicRank.Necklace.orbit_size
#print axioms DyadicRank.Necklace.normalization
#print axioms DyadicRank.Necklace.count_eq
#print axioms DyadicRank.lift_width
#print axioms DyadicRank.Net.point_rank
#print axioms DyadicRank.Net.kernel_eq
#print axioms DyadicRank.Net.kernel_width
#print axioms DyadicRank.Net.requests_width
#print axioms DyadicRank.Net.scalar_eq
#print axioms DyadicRank.Binary.tags
#print axioms DyadicRank.Binary.occupied
#print axioms DyadicRank.Binary.walsh_eq
#print axioms DyadicRank.Binary.work_eq
#print axioms DyadicRank.Binary.eval_hist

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
  unless modules == 24 && checked > 0 do
    throwError "Unexpected scope: {modules} modules with {checked} declarations"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} THEOREMS={theorems}"
  IO.println s!"AXIOMS={used.size} NONSTANDARD=0"
