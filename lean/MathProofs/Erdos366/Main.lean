import MathProofs.Erdos366.Directional
import MathProofs.Erdos366.Closed
import MathProofs.Erdos366.Cubes
import MathProofs.Erdos366.Squares
import MathProofs.Erdos366.Extended
import MathProofs.Erdos366.LocalRows
import MathProofs.Erdos366.PellCount
import MathProofs.Erdos366.Residues
import MathProofs.Erdos366.Powers

/-!
# Erdős 366

* `sweep27_iff` is the exact reduction to the large Boolean computation.
  Its evaluation is an open proof obligation. `directional_of_sweep`
  states the target with that hypothesis explicit.
* `exclusion23` includes its endpoint. `sweep27_iff_remaining` isolates the gap.
* `exclusion15` verifies the entire smaller computation in the kernel.
* `cubes27` proves the full pure-cube slice through the target height.
* `squares27` covers the 3-full squares, including all fourth powers.
* `perfectPowers27` adds all higher exponents using `highPowers27`.
* `local_iff_everywhere` and `Census.local_census` give the all-moduli
  characterization and the fixed-coefficient census.
* `full_cube_iff` and `full_fourth_iff` justify the power-slice tests.
* `PellCheck.no_pell_solution` states the two classical inputs explicitly.
  The counts `PellCheck.relevant_count` and `PellCheck.warmed_count` are unconditional.
* `ramified_cube_neighbors` gives the residue exclusions for coprime exponents.
-/

namespace Erdos366

/-- The inclusive directional bound verified by the closed computation. -/
theorem exclusion15 : Exclusion (10 ^ 15) :=
  (clear_with_endpoint (limit := 100001) (by decide) (by decide) endpoint15).mp clear15

end Erdos366
