# Rank-seven count 11: the zero-active slot is excluded

This rules out the normalized slot `(q,p,a,z,h)=(5,0,0,127,1)`
in the 25-point, affine-rank-eight, weight-136, half-distance-158
branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
Five count-11 slots still need their local census. The full conjecture
remains open. This computation is not a Lean certificate.

With the active half empty, write the inactive Walsh coefficient
as `V=-1+4R-8T` pointwise. The scalar menus give the values
`-1,3,-5`; the two Boolean indicators mark the residue-3 menu
and the `-5` choice. Eight positions permit only `3`.
For a given allowed phase, `R` is fixed and `T` is supported
where `-5` is allowed. Parseval gives `|R|+2|T|=80`.
The spatial coefficient at zero is `|R|/8-6`, so integrality
and absolute value at most one leave 2,730 bent phase candidates.
The signed chart stabilizer transports both `R` and the allowed
`T` positions. Its 5,040 actions partition those candidates into
five orbits of sizes 630, 630, 105, 1,260, and 105.

For each representative, inverse Walsh integrality implies
`H(T)(x) ≡ H(R)(x)/2 mod 8`, where `H` is the unnormalized Walsh
transform. Test this at the origin, the six coordinate vectors, and
their 15 pair sums. These are constraints on the subset's size, six
coordinate counts modulo four, and 15 paired counts modulo two.
An exact meet-in-the-middle join matches these counts and one integer
alignment sum, then tests candidate inverse Walsh rows directly.
Three orbits give no matches. The other two give 8,252 matches and
5,716 exact local signed pins each.

The 11,432 pins reduce to 466 full signed-pin representatives.
Both opposite-side checkers reject all 466 calls. An independent
checker recounts every quota and evaluates 256 direct Walsh controls.

Concatenate [part 0](m25-r7-eleven-zero-active-part-00) and
[part 1](m25-r7-eleven-zero-active-part-01), base64-decode, and
run `bash replay.sh` after extraction.
Gzip SHA-256: `24fc6e3c5ac85a7071025340f134f1bf7b20520bdff7903f818bc2da00e61436`.
