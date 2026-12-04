# Erdős #902: Paley-deletion repair radius

**[COMPUTED]** The [preprint and exact replay](../../preprints/erdos-902-paley67-repair/) exclude every set of at most 20 arc reversals near the vertex-deletion seed. The local Lean 4.34.1 file [CoverBudget.lean](../MathProofs/Erdos902/CoverBudget.lean) verifies the two numerical coverage tables against a common envelope, and proves that the envelope at total budget 20 cannot cover 330 obligations.

The extraction of those tables from the tournament, the symmetry reduction, and the residual searches are independently replayable external computations, not established by Lean. This does not determine the unrestricted order-66 existence question.
