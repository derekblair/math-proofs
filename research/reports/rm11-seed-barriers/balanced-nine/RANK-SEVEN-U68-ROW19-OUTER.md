# Row 19: quotient sizes 7, 8, 20 and 21 are excluded

For the default row-19 projection, there are 50 indexed profiles in
these four quotient sizes. The affine-period bound excludes 16; exact
support joins and physical lift exclude the other 34. The two larger
sizes produce 38,492,810 phase trials and 2,184,180 compatible projected
signings. None produces a long support that passes the physical Walsh
cuts. These are signing trials, not counts of distinct physical sets.

To reproduce all 50 profiles and rerun all 34 computational exclusions,
run `bash replay-rank7-row19-outer.sh verify`. This closes neither row
19 nor the open problem, and is not an end-to-end Lean verification.
The added row-24 transcript separately records a successful fresh
replay of the 24 selected hard or nonzero-phase-trial profiles.
