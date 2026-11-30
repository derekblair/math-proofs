# Exactly one cross omission: exact exclusion with two V-only arms

This closes the remaining distributed-VV omission topology for a common marked-tree edge with two five-support exterior arms at each end (J/J), no H-type arms, and one V-only rich arm at each end. The two V arms omit different marks x and y. Require exactly one companion to omit the other V arm's omitted mark: the companion on the x-omitting end omits y, while the opposite companion omits z outside {x,y}. This arrangement is without loss of generality by swapping ends when needed. The zero cross omissions case and the two cross omissions case are separate results. In particular this does not close cases with zero or one V-only arm, other support geometries, or the full conjecture.

The five-mark input catalogue and its upper cut envelopes are the same independently established ones used for the reciprocal case. We retain different oriented color profiles paired with distinct full cut envelopes. A normalized parent A load has high vector p even and low vector v odd. Fork orientation L recodes old input (p,v) to (v,p); R recodes to (v,p xor v); the other orientation applies tau, fixing p and sending v to v xor p. Put the rich arm first at each end. Its old full A line becomes a line in output direction B or C, varying in all even high coordinates except the omitted mark for direction B (and in the tau image for C).

## First exact screen: restrict both known V arms to complete lines

If the directions at both ends are B, then the constant low vectors must agree. The fixed high bits are at different omitted marks, so there is always an even high vector extending them. The same test applies to C/C by global tau.

If the direction on the x-omitting side is B and on the y-omitting side C, take the following two scalar tests. Let u be the left V high anchor, v the right V high anchor, A the left companion load, and B the right companion load (the subscript p or v indicates high/low input bits).

    A_p[x] = v[x] xor B_p[x] xor B_v[x]
    u[y]   = B_p[y]

The two bits of the right companion are taken from the same literal load, not independent projections. These equations come from the two excluded degrees of freedom: at x compare the functional high xor low (annihilates C), and at y compare low (annihilates B). The left companion is absent at y. Both tests are sufficient as well: for any chosen matching anchor pair, decompose their difference in the B,C basis; its two coefficient vectors are even since the total difference is zero, and the respective excluded coordinates vanish. Interchanging directions gives the same existence test via global tau. Thus each local color key uses the complete-line low image, the applicable companion scalar option set, and the V anchor scalar option set.

The three cuts {x},{y},{x,y} are then checked conservatively using the corresponding full arm upper envelopes. Cut recurrence adds child sizes, optionally pays for reversal via the stem edge, clips at 4, and removes only dominated possible caps. Ordered projected key pairs number 434,404 × 638,464. Exactly 136,911 failed the strict complete-line test, and the three cut screens retain 69,354 cap pairs in 8,361 color-group pairs.

## Exact lift: retain only one side's known lines

For each remaining cohort, regenerate exact projection signatures of all its orientations and all actual catalogue profile combinations; do not collapse distinct full caps. Each endpoint uses two sets of 64 possible binary codes. The first projects its complete B-direction lines to (five of six low bits, high at its own V-omitted mark). The second projects the full endpoint to (five of six low bits, high at the opposite V-omitted mark), in either orientation. In each projection the sixth low bit is inferred from parity, and both orientation images are direct unions of XOR sums of actual child images. The other endpoint's local convention mirrors the first two mark indices, which is applied explicitly.

Either endpoint's first set intersecting the other's second set suffices for an actual match. The line-side fibre contains every possible high extension with that high bit, so the opposite witness itself lies in the line-side profile. The two code sets preserve their exact correlation with the local color key and upper cut envelopes. The audit represents 749,459 left and 703,386 right tagged signatures across 4,776 and 4,521 end cohorts. There are 1,450,064,511 tested expansions and every one matches. No sharper cut screen or full physical fallback is needed.

The independent direct checker recomputes projections through packed-vector formulas (no palette table or full six-color materialization); the final count omits duplicates arising from discarded full cut envelopes. All 558,495 remaining distinct code-pair tests match. The Python control separately generates 1,000 literal six-mark fixtures with exact complete-line expansions, of which 831 agree positively and 169 agree negatively with the strict two-line test. Another 1,600 tests compare the one-line saturation check directly in both polarities. Ordinary Lean verifies the finite basic palette and high parity identities, plus the extracted saturation theorem. This is not a full Lean verification of the catalogue and search.

## Replay

Run `./replay.sh /path/to/verified/profiles.txt` (GNU C++20, Python 3, Lean 4.27). External catalogue SHA-256 is pinned and must match byte-for-byte.
