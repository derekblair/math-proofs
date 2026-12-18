# Two-edge B=0: (3,4) one-overlap opposite disjoint (3,3), small middle

In a robust literal six-mark trivalent tree with exactly two
common edges forming a path, suppose one endpoint's proper
exterior arms support three and four marks and share exactly
one label. The other endpoint arms partition the marks into
disjoint triples. The middle twig uses one or two marks. Then the
quotient admits a Klein-four flow. No order or multiplicity
bound is assumed. Other overlap or middle cases are not claimed.

Use the earlier exact ordinary four-mark color/cap catalogue.
Exclude actual pure pair periods by merging the pair in the
full quotient, solving robust-five, and restoring via its
translations. All per-profile cap envelopes bound real paired
cuts from above. A mono twig has its one exact A load and
exact paired cuts (0,1) or (1,0) depending on the mark side.
For a two-mark twig, the lower color profile is the literal
two-leaf cherry (necessarily contained in the true profile).
Its cap envelope is the per-mask Pareto union of the three
nonperiodic physical two-mark possibilities. Finally restore
each of the three exact two-mark possibilities.

Normalize the last common edge to A. Compute its forward load
profile by the first endpoint and middle grafts, considering
the two real child palette orders. At the overlap endpoint
the shared label's contributions add by XOR, not by OR;
all loads in every vector arise from the same pair of child
lifts. The exact opposite endpoint must match this profile.
At both grafts propagate all paired capped cut costs by the
physical min-plus recurrence for original six-mark label
assignments. At the final midpoint true robustness requires
both pin sums >=4 in each of the 31 nontrivial marker cuts.
Lean separately checks the small cap and pin identity.

First use lower color stencils and cut upper bounds. These
only enlarge the no-flow search: disjoint profiles stay
disjoint under color subsets and cuts can only appear stronger.
The six inclusion-minimal support-three and 201 support-four
stencils have per-mask Pareto upper cuts covering every actual
member. At each survivor restore the exact full cohort profile
of each branch, with its own upper cut envelope. At a leaf of
this refinement all colors are exact and the paired cuts can
still only err upward; zero survivors is conclusive.

Fix overlap supports to {0,1,2} and {0,3,4,5}. Independent
occupancy of the two left groups, the unordered right triples,
and the middle support verifies all relative geometries for both sizes.
The 520,992 lower checks give 3,223 survivors, and 199,481
cut-feasible refinements leave no exact profile candidate.
This is exact finite C++ and separate Lean arithmetic, not
an end-to-end Lean theorem.

Replay: LE=/path/to/lean ./replay.sh [four-mark cap table].
With no argument, uses adjacent published four-mark state shards.

The original mono count involves 12 relative role placements.
The support-two count extends to 24 placements, with 1,041,984
coarse queries, 3,228 lower candidates, and 438,937 cut-feasible
refinement nodes. Terminal restoration checks all allowed
literal middle-arm profile choices and all 31 cuts; zero
survivors. Thus both sizes are completely covered.
