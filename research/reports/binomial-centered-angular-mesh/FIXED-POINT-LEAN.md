# Integer-only finite middle replay and Lean table soundness

[FixedPointTablesLean.lean](FixedPointTablesLean.lean) proves
the directed arithmetic bounds used by the new integer-only
[external replay](replay-finite-integer.py). Run the Lean source
with the repository's pinned Mathlib environment. It was checked
with Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
Source SHA256:
`4ea35bd6dbe978b0a8210b09f952d6c389f42041d4d9c90622286f8a6ad791b4`.
The listed theorems use only standard Lean axioms.

- **Log table.** For a positive rational write its argument as
  m·2^e with 1≤m≤2 and put r=(m−1)/(m+1). At scale 2^56,
  bound each of the first twenty odd terms separately by integer
  division rounded down or up. The entire analytic remainder,
  including the factor of two, is at most one scale unit.
  `logFixedMantissa56_sound` proves this. Using the same rule
  at r=1/3 encloses log 2. The signed shift swaps the lower and
  upper log-2 endpoints when e<0. `logFixed40_sound` verifies
  the resulting directed integers at scale 2^40, including
  negative logarithms.
- **Exponential table.** `expNegReduced_sound` proves a general
  rational enclosure via the exponential Taylor bound on a
  reduced interval. `kl_exp_step_sound` proves the particular
  upward step for e^(−1/1024) at scale 2^56. Generate all later
  grid points by multiplying by this single step and rounding
  upward. `klExpCeil40_sound` proves the resulting enclosure
  at scale 2^40, also for any argument above the indexed grid
  point, so saturation at 32 is safe.
- **Self-mode masses.** The external generator sums the directed
  log-factorial intervals and uses the same positive exponential
  lookup on the negative of each upper log-mass bound. It caps
  masses at one by the binomial normalization.

Replay the 210 sample-size blocks using Python integers and the
existing C++ integer census:

    python3 replay-finite-integer.py

The run closed 9,725,504 boxes with certified margin at least
12,873/1,000,000 over the finite middle census.

This rebuilds every log, mass, and exponential bound without Decimal
evaluation or native floating-point arithmetic. The mathematical log
and exponential enclosures are kernel-checked. The Python generator,
the directed self-mode mass assembly, integer execution, and completeness
of the overall census have not yet been verified by Lean.
