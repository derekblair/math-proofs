# The u74 short orbit at catalogue row 26 is excluded

This concerns the 31-point, minimum-ten, rank-seven branch of the
balanced nine-variable nonlinearity-242 problem, not the original
conjecture as a whole. Zero-based catalogue row 26 has signed short
support `00000000000000810200000100010117` and negative mask
`00000000000000800200000000000000`.

Using the spatial basis (6,66,1,2,8,16,32), the four ternary
spectral-zero targets have sizes (6,16,16,16), with two normalized
target classes and 48 permitted linear actions. They satisfy the
[general signed projection reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
with the phase twist encoded in the attached configuration.

The solver covered all 3,350 cost profiles. Among 309,933 final
phase trials, seven compatible projected phases occurred in three
scopes. Lifting under all compatible linear actions and all
permitted channel placements rejects every one by the exact
unsigned Walsh bound. The 594 expensive profiles were handled
by the memory-bounded late-lift solver, including the lift itself
when its projected phase test found a match.

Run `bash replay-rank7-generic-26.sh verify` to regenerate the
profiles, check coverage, and rerun every late-join scope and
every positive general join. `full` also repeats all other
ordinary profiles. The exact exclusion is not verified end to
end in Lean.

The accompanying [Lean file](RankSevenFibreAggregate.lean)
certifies a local arithmetic reduction shared by these rows:
the quotient size, physical extra size and total omissions
recover three fibre multiplicities from the other two. It also
proves the sum of the four projected weights is divisible by 3
when the long support has size 21. This certifies the algebra of
the aggregate totals, not completeness of the signed search.

The [physical replay certificate](RankSevenRow26PhysicalCuts.lean)
checks every distinct support produced from the seven projected
matches by 48 linear actions and six channel permutations per
action. Among all 2,016 emitted placements, 1,440 had the wrong
physical cardinality (48 distinct supports) and 576 violated an
unsigned Walsh cut (32 distinct support/cut pairs). Lean checks
the exclusions for all 80 explicit entries. Exhaustiveness of
the projection enumeration and the lift generator remains
external to Lean. To reproduce the certificate, run
`bash replay-rank7-row26-cuts.sh` with Lean 4.34.1.
