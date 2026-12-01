# Actual host-55 positive-low deficit-16 certificates

This is an order-29 addendum to the independently checked order-30/stable
low-excess lane. We consider exactly the same five residual families, with
incoming excess e=2 through 6. There are 200,214 cases. The native input and
certificates here use exactly 29 tree vertices and a host on 55 vertices;
nothing is inferred by shrinking a 57- or 59-vertex host or witness.

## Exact residual cohort and strictness at order 29

Normalize the marked vertex p by setting its incoming branch count to
d=29−16=13. Reserve one outgoing leaf. The remaining incoming excess e
and outward spend t satisfy e+t=14. The outward literal selector and
independent rooted signed multiset generator are inherited unchanged from
the pinned positive-low packet (full archive SHA-256:
16d7bd5809a816529dad86b1426938112e1459f5d2be3b43a2baa6424dff22e8).
Their join is:

| e | t | outward words | inward words | joined |
|---:|---:|---:|---:|---:|
| 2 | 12 | 40,415 | 4 | 161,660 |
| 3 | 11 | 1,435 | 10 | 14,350 |
| 4 | 10 | 143 | 81 | 11,583 |
| 5 | 9 | 15 | 402 | 6,030 |
| 6 | 8 | 3 | 2,197 | 6,591 |

The outward selector emits the old literal refined finder residual at
t=8..11 and the literal unrefined finder residual at t=12. As proved
in the pinned packet, the latter agrees as a signed set with the grouped
predecessor residual: the grouped job sizes are branchwise weakly smaller,
hence its failure set is a subset, and the two exact failure counts agree.
The inward words independently exclude every structural branch, namely
the order-two branch and every order-sized universally embeddable oriented
path. Path exceptions at orders 3, 5 and 7 are detected by alternating
signs at the degree-two vertices. The explicit roster cross-check reconstructs
every canonical signed rooted code and verifies its comparison to the
independently inflated actual order-30 roster by deleting exactly one
incoming singleton at p. This is a shape/normalization check only.

For n=29 we cannot simply reuse the strict two-vertex degree-sum argument
available at n=30. Instead, every non-p vertex has degree at most the
order of its attached branch, which is at most t≤12 for outgoing branches
or e+1≤7 for incoming branches. Thus no other vertex can be eligible:
the 13 opposite arcs and its attached leaf would require degree at least
14. The total outgoing branch order at p is t+1≤13. Equality of outgoing
branch count with 13 would require all thirteen outgoing branches to be
singletons. Such an outward roster passes the centered test and is not
in the selected residual. Therefore only the recorded sign at p can
reach 13, it cannot reach 14, and there are no collisions under reversal
or overlap with the already covered higher cutoff. The signed tree
audit checks this uniqueness and the exact 200,214 literal keys on the
actual host55 roster. The e rows are disjoint from the zero-inward and
single-large-inward rows.

## Exact host-55 certification

The adaptive engine uses the same local embedding tests as the pinned
positive-low packet, but receives tree order 29, d=13 and total host width
55, as checked explicitly in the per-row verifier. For each width h, the
median-order models are exhaustively enumerated with independent model
logic. For its chosen split L+h+R=55, every possible median model has a
connected-core injection containing p. The exact local verifier checks all
used arcs, orientations of the off-core components, checked branch
guarantees, and the feedback deadlines. Its search loop is followed by
the independent Python audit, which recomputes the normalized keys and
enumerates the relevant h=3,4,5 median models by actual permutations, then
checks the exact pattern counts and independent splits across all receipts.

The new order-29 lower bound from this cohort alone is
4,888,405,760+200,214=4,888,605,974, from
[the pinned prior calculation](https://github.com/derekblair/math-proofs/blob/c145ec7dbb75762ce21b47c3921efd844714d8ab/research/sumner-deficit16-partial/AUDIT.md).
The 200,214 increment can be combined once with a separately verified
disjoint high-inward increment. It cannot be counted again against a bound
already including these same low-positive-excess words. No order-28,
high-inward, zero-inward or end-to-end Lean claim is made here.
