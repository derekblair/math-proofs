# Complete matching-four numerical coverage in Lean

The pinned Lean 4.34.1 kernel checked all 2,637 normalized four-pair
support rows in 220 short shards. Each shard verifies three linked facts:
the local numerical row represents the **same entire graph** as the
corresponding atlas entry; its regular-stock arithmetic is sound; and
any nonregular cap is either geometrically infeasible or routed to its
actual graph in the appropriate exceptional scope. The route also
verifies tail coverage by regular stock from cap eight or cap nine.
No hash or normalized index is substituted for graph equality.

The orthogonal coverage certificates for the 15 initial support seeds
and the 33 nonhairy exceptional graph-and-cap cases were checked
separately. The hairy K4 case has its own graph theorem. Numerical and
individual case checks are not the unrestricted upper theorem: the final
transport from the whole atlas and dispatch to the exceptional theorems
must still be replayed in one compiled dependency graph.

## Replay

Under the pinned Mathlib environment, run
`bash matching-support/replay-four-integrated-lean.sh LO HI` for
each half-open range below. Add `--emit` to inspect the exact file;
the SHA-256 column identifies the actual Lean input. The usual
propositional extensionality, choice and quotient axioms are permitted;
there are no custom axioms in the coverage checks.

| LO | HI | Shards | Lean input SHA-256 |
| ---: | ---: | ---: | --- |
| 0 | 288 | 24 | `c78e76a71df5eafc64547bb818598d0020fd0c8f634d029efe238b1d2ac3e6d3` |
| 288 | 576 | 24 | `1822b7b56ffdb204f17366f385f980cabb0288f3ae7d162b3d9f789af45e24ab` |
| 576 | 1008 | 36 | `fc120ebaa0a75e695f30abcb2401634d69567f6b810e63e4f3b5b2c7c5f958a5` |
| 1008 | 1440 | 36 | `810f7f49fd5e9288528588570e873546f4018c3391a4f6fcd7e99de8b8c6156d` |
| 1440 | 1728 | 24 | `52992005073151627e80a8f5e495d68c4d42f275a4fb27608f003245071e30d2` |
| 1728 | 2040 | 26 | `a2b867bc44377770fb9eeb54c62fc69c01da559cb4bc5a891bb2900a80916c7b` |
| 2040 | 2340 | 25 | `02c9b7cff7ea4837cc3986e32273e3f0842a878a8fe7ac2b33f25f949fda2430` |
| 2340 | 2637 | 25 | `ba15f9ccb006b02da86bf81bf97c68a80afd99a8102de9efd03171d668467ff8` |

## Checked assembly components

The generic indexed row lookup, balanced range join, and actual-graph
matching-four assembly checked with the first 24 rows. The hairy K4
and forced row 286 join checked separately. The same replay verifies
the hairy K7 construction for every cap at least seven, including
absence of an ordinary eight-cycle and pairwise strength.

`bash matching-support/replay-four-close-smoke.sh close` checked input
`20be6071d396b275ba8ce07565ae887e0384fbadaf4748ae4ef2e236debd071d`.
`bash matching-support/replay-four-close-smoke.sh fragment` checked input
`ce84fe87f00d089d224787f461a0d7b26ef61fd74b1925dd926203541c3e6d9b`.
These are component checks and witnesses, not an end-to-end upper bound.
