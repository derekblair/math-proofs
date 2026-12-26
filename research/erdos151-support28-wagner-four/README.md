# Exact visibility reductions for four all-Wagner residual seeds

This checkpoint concerns four signed configurations of the selected-minimal
support-28 (9,9,10,10) profile in Erdős #151. Each case has one signed seed,
on the four exceptional vertices alone. Its signed budget fixes every
edge touching an ordinary vertex to have selected codegree three. Thus
all 24 ordinary vertices have the unique 8-vertex pure Wagner link.

For each ordinary vertex, record the subset of the exceptions it sees.
Exact independent marked-chart projection enumerates the count
distributions on these visibility masks. Any mask containing an
exceptional triangle is forbidden by K4-freeness. Next, the allowed
Wagner-link embeddings give occupancy conditions on the marked
intersection masks of neighbors of each ordinary vertex. Finally,
colored-edge and triangle incidence equalities yield a linear
necessary ledger. Every excluded distribution at that stage has
an explicit rational inequality, checked with exact fractions, against
the bounded nonnegative-variable system. Remaining distributions
are not claimed realizable.

| Signed configuration | Visibility distributions | After occupancy | After rational ledger |
| -- | --: | --: | --: |
| 43:3243 | 205 | 164 | 113 |
| 46:4323 | 123 | 97 | 74 |
| 47:34323 | 30 | 27 | 23 |
| 62:23433 | 12 | 11 | 8 |

The proof uses no enlargement of the link atlas and the verifier needs
neither a floating-point LP optimizer nor a SAT solver. These are
exact structural bounds within the stated four seeds, not a closure
of the four statuses. A separate Boolean replay excludes the last
eight distributions for 62:23433. No Lean claim.
