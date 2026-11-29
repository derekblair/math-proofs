# Exact group and affine Lean checkpoints

With pinned Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900 and Lean
4.27.0 on PATH, run `sh replay-mathlib.sh /path/to/mathlib4`. The command
builds fresh intermediates. Init-only experiments keep their separate
`replay.sh`. The extension adds the following kernel-checked statements.

- `NormalTwoDescent.lean` descends actual finite labelled right-coset
  graphs through normal 2-subgroups and proves a smallest faithful
  counterexample to the marked-graph statement has no nontrivial normal
  2-subgroup. `TapeOfMarkedCycle.lean` reads actual labelled simple
  cycles as proper tapes, including rotating the start to the left shore.
- `WideAbelianLift.lean` proves the L/4L/8L two-cycle-and-connector
  construction in a genuine graph under explicit route and bounded
  injective chart premises. It does not yet build those charts from an
  arbitrary solvable group.
- `SlitRealizedProfile.lean` turns a literal legal signed tape into an
  actual graph profile with exact endpoint/collision readouts. It does
  not alone establish the raw atlas trace identities for all tapes.
- `BaseOneUniversalTapes.lean` proves the two literal 32-step words
  close for arbitrary commuting additive affine marks. A collision-free
  trace for either on the normalized residue product yields an actual
  labelled simple 32-cycle on the original fiber; no section of the
  product map is used. This module does not certify that a suitable
  root exists for every normalized residue product.

The pinned replay audits the listed theorems and uses only the standard
Lean axioms (or fewer). These are not a proof of the unrestricted
Erdős–Gyárfás conjecture.
