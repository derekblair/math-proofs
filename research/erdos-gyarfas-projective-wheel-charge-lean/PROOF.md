# Kernel-checked finite charge bound for 5-, 6-, and 7-wheels

This isolates the finite electrical-price matrix assertion in the cap-14
Erdős–Gyárfás projective-cubic argument. In Lean, let a wheel word be a list
over four labels with lengths 5, 6, 7 and a formal wildcard 31. For any word
of length d = 5, 6, or 7, if every proper cyclic rim interval and every
binary selection of central neighbors avoids lengths 8, 16, and 32, its
specified signed price charge is at most −6. This is universal over
literal words, not an imported table of passing examples.

WheelCore.lean defines the exact matrix rows and cyclic formulas. Rim starts
are 0 through length−1; interval lengths are 1 through length−1. Binary
masks are 0 through 2^length−1 including the empty and full selections.
Each selected adjacent pair, including the pair across the cyclic end,
subtracts two. WheelLength.lean proves that the central formula's natural
subtraction is exact as a signed integer expression; it cannot saturate,
since each selected neighbor contributes at least three and adjacent pairs
count at most the selected neighbors.

Wheel5.lean, Wheel6.lean, and Wheel7.lean assemble sixteen disjoint
ordered two-letter prefix blocks for each center degree (the four Wheel7Block
modules hold the longer blocks). These cover all 1,024, 4,096, and 16,384
literal words, respectively, by the formally proved complete word enumerator.
An untrusted integer code proposes either the direct charge inequality or
one witness of a forbidden interval/subset for each word. WheelCertificate.lean
checks every proposed word/code pair, including exact lengths of both lists
and range checks on witnesses, and proves the checking procedure sound.
Each block is then checked by ordinary Lean kernel reduction (by decide),
without an external Python calculation or trusted solver in the replay.
WheelApplication.lean
lifts the three exhaustive finite checks to one universally quantified
signed charge inequality with explicit numeric length predicates. It also
checks a literal clean word attaining −6 at each of the three degrees.
WheelWildcard.lean checks the elementary arithmetic exclusion for lengths
that use a wildcard, given the count and minimum-weight hypotheses.

Lean does not here establish that geometric wheels in the cubic graph
produce the stated cycles, that replacing an actual high neighbor by the
wildcard preserves the tested non-occurrences, the endpoint-budget
relaxation, or the final topology and cubic graph census. It checks this
finite arithmetic wheel assertion only. No native_decide, admitted lemmas,
or external data are needed.
Verified with Lean 4.27.0, commit db93fe1608548721853390a10cd40580fe7d22ae.
