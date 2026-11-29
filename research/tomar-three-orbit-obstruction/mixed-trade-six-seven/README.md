# Mixed-terminal exact Tomar residual solver

This directory keeps the six-line solver's published dependencies intact and supplies a new driver for exactly six or seven missing lines. Given original Kirkman triples and a degree-valid residual, it enumerates all orthogonal resolutions consistent with that residual. It does not find or assert existence of an assigned-six or assigned-seven core. The proof and ceilings are in THEORY.md.

Run `python3 -B mixed.py input.json`. Keys: `triples` (117 arrays, fixed nine-block groups per color), `missing` (six or seven distinct line IDs), and `edges` (undirected block-index pairs). The residual and actual triple disjointness are validated. `--mode direct` is a slower independent traversal of the whole target without early matching stops, retaining the same shorter solver as continuation. The Python API's `abstract_control=True` is for explicit synthetic tests; its synthetic results do not validate the structural cap or supply a Kirkman core.

At each terminal the driver checks the planned residual degree bound q+h≤7 (or q≤3) and, only for validated triple data, checks the resulting per-row cardinality before invoking the binary-cover factorization. Both direct and matching modes verify that successful output exhausts exactly the original residual edge set. The planner allows only matching degrees one to three. A six-line target passes to the unchanged five-line solver. A seven-line target passes to the mixed six-line solver.

Portable replay from this directory:
- `node geometry_control.js` independently enumerates all 5,616 projective motions and gives every six/seven orbit's schedule.
- `python3 -B row_controls.py` exercises 1,600 exact triple-backed row-choice tests and two cases with exactly two completions, including a live q+h=7 slice. These come from genuine Kirkman triples in an assigned-three fixture but are not assigned-six or assigned-seven instances.
- `python3 -B mixed_controls.py` differentially checks the entire driver against the independent bitset clique and exact edge-cover procedures. Triple-backed negatives are degree-valid selected residual subgraphs of a genuine triple system, not necessarily produced by six or seven assigned resolutions. Abstract positives, where found by bounded planting, validate enumeration semantics without using real triple assertions.
- `sha256sum -c SHA256SUMS` checks frozen source and evidence.

Ceilings are counts of full cover combinations. No wall-clock improvement, SAT/UNSAT beyond the listed controls, or general Tomar enumeration claim is made. Python 3.10+ and Node.js suffice for the solver and ordinary replay.

An independent Python all-mask dynamic program, `independent_geometry.py`,
also recovers the six- and seven-line ceiling distributions. The ordinary
Lean `MixedOverlap.lean` verifies the finite change-set argument: conditional
on the Steiner common-replacement implication, the two alternatives must
differ in at most three positions. The Steiner geometric implication, the
matching/SCC wrapper, and the full algorithm are not formalized in Lean.
