# Row 9: sizes 15 and 20 ruled out

Exact computation excludes all 1,912 size-15 and all 90 size-20
indexed profiles on row 9. At size 15, 192 nominal phase trials
led to six compatible projected signings and no physical survivor.
At size 20, 1,757 nominal trials led to 134 compatible projected
signings and no physical survivor.

The previous batches plus this one cover 5,384 of the 10,218
profiles on row 9. The outstanding quotient sizes are 16, 17,
18 and 19. Row 11 in the catalogue and the original nine-variable
nonlinearity problem remain open. This is exact external
computation, not an end-to-end Lean proof.

## Forward character-orbit check

The final eight size-20 profiles used an exact phase query
specialized to one spatial support. Fixing signs on an affine
basis gives one representative per character-modulation orbit.
For every representative, enumerate the frequency translations of
its support corresponding to the distinct input sign modulations.
A translation of the forward Walsh support comes from multiplying
the input by the matching character. Reapply that character to
the input signs and normalize the overall sign.

If t is the target frequency weight, w is the transform weight,
and d is the allowed asymmetric defect, the number of missing
target bits is (d+t-w)/3. If this is not an admissible integer,
every translation fails, so the whole orbit can be skipped.
Otherwise all exact intersections are tested. Five hundred
differential checks compared the complete normalized sign sets
with unquotiented enumeration. No new asymptotic-time claim
is made for this search accelerator.

Run `bash replay-rank7-row9-q15-20.sh ledger` to regenerate the
coverage, `verify` for selected cold replays, or `full` for every
profile.
