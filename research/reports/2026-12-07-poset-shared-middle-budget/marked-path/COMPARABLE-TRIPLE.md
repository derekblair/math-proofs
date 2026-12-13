# Sharp three-anchor floor when any two anchors are comparable

In a finite poset of maximum incomparability degree D, let a,b,c be
distinct. If the event a before b before c is feasible and at least one
pair is comparable in the poset, its probability under the uniform
extension is at least 1/binom(2D,D). The bound is sharp for every D>=1.
The three-pairwise-incomparable case remains open here.

If a<b or b<c already holds, a single directional shuffle from
[the established pair bound](https://github.com/derekblair/math-proofs/pull/122)
gives the result; if both hold the event is certain. Otherwise the
only comparable pair is a<c. Write E for the desired set of extensions.

For the early side E ∪ {b before a}, repair the a<b comparison by
stable sorting A=down(a)∩I(b) ahead of B=up(b)∩I(a) in their
original joint slots. I(x) denotes incomparability with x, and
the down and up sets are inclusive. The pair proof guarantees that
this yields an extension and that a fixed output has at most
binom(|A|+|B|,|A|) preimages: the binary word of original A/B slot
memberships and the output reconstruct the input. Elements outside
A∪B keep their slots. If the input already lies in E, the operation
is the identity. Otherwise b preceded a. The first B element is b,
and every A element plus b occupied support slots at or before the
original slot of a. Hence the new slot of b, the (|A|+1)-st support
slot, does not exceed the original slot of a. If c is outside the
support it remains after b, since it originally followed a; if c is
in B it remains after b in B order. It cannot be in A because a<c.
Thus the output lies in E in all cases.

Reverse the poset and the three anchors for E ∪ {c before b}. Its
analogous repair has preimage bound binom(|C|+|F|,|F|), where
C=down(b)∩I(c) and F=up(c)∩I(b). The two treated domains cover all
extensions and overlap exactly on E. With s=|A| and t=|F|, the sets
A,F are disjoint subsets of I(b), so s+t<=D; the opposing sizes
|B|,|C| are each at most D. Dividing by |E| gives the upper bound
binom(D+s,D)+binom(D+t,D)-1 on the ratio of the total to the
desired count. Writing F_D(k)=binom(D+k,D), its differences are
nondecreasing by Pascal's identity, so
F_D(s)+F_D(t)-1 <= F_D(s+t) <= F_D(D). The case D=0 is certain.

Sharpness: take two disjoint D-element chains, mark the top of the
first and the bottom of the second, and append a third marked
element above both chains. Prescribing the first-chain top before
the second-chain bottom allows exactly one of the binom(2D,D)
interleavings. That gives equality for the stated class.

Replay: `python3 comparable_triple.py`; exhausts naturally labelled
posets through six vertices for the only-outer-comparable case,
checks each repair output and each exact fiber, and tests the bound.
For Lean 4.34.1, reuse the pinned Mathlib setup in LINEAR-TRANSFER.md:
`lean --trust=0 -DwarningAsError=true ComparableTriple.lean`.
Only the scalar two-side combination is kernel-checked. The
poset-level stable-repair argument above is written, not kernel-checked.
The comparison is against [Aires–Chan–Pak–Panova v2, §3](https://arxiv.org/html/2609.30888v2#S3)
and the prior directional bound; targeted literature search on
2026-12-07 did not establish priority. No independent or human review
of this new triple proof yet. No conclusion on the full 1/3–2/3 conjecture.
