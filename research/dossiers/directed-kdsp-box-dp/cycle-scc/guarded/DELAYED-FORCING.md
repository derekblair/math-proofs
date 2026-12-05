# Arbitrarily deep forcing arms: a local-test barrier

Extend the [guarded counterexample](FORCED-WITNESS.md) so that
the original four-label core is forced only after considering
arbitrarily many auxiliary demands together. For each of the
eight guard chains, the original inner demand has an equal-length
escape using both vertices x_0,y_0. Replace its single outer
demand by an arm of D>=1 demands. Internal demand j has two
shortest routes through either x_(j-1) or y_(j-1) (length 3),
and an equal-length escape using both fresh sites x_j,y_j.
The final demand has the two single-site routes only.

For each new demand, make its source private with indegree 0,
its target private with outdegree 0. Give the single-site routes
lengths 1+2, and the two-site escape 1+1+1. The initial inner
escape weighs exactly its original guard-chain length as before.
A hybrid using a preceding x-to-y arc on an intended single-site
route adds one to the length; no other routes reach the same
target. New branches do not change core shortest supports.
The exact overlap remains the four-cycle with eight disjoint
attached arms. Each shared site is individually optional.
An escape by one label conflicts with both protected routes of
its successor. Therefore the final label (which cannot escape)
forces protected paths all the way back to the inner guard
chain. All core paths and the bad core SCC remain forced.

For any specified arm, if even one downstream label j is omitted,
take escapes for the preceding labels on this arm, and normal
routes for the labels after the missing one. This is disjoint:
escape pairs are disjoint between stages, and the first normal
route after the gap only uses one port of the absent label.
Keep all other paths unchanged. This is a witness of non-occupancy
for the inner guard sites in the restricted problem, even with
all other arms and core labels present. Restrict it further for
any smaller subset. Thus a test using only disjoint feasibility in
a bounded number of labels cannot certify these guard occupations
when the chosen arm is longer than that bound. Iterative propagation
along the arm still works; this is not a locality, preprocessing,
or runtime lower bound beyond the stated noniterated test.

For exact support/overlap/shortest-word replays, run
`python3 delayed.py /tmp/core.json 16` on an inflated core generated
as in FORCED-WITNESS.md. The checker also validates every one-label
omission witness. Exact cases through 172 demands and a separate
1,000-clone case were run. Independent paper review and replay
passed, not a full Lean formalization.
