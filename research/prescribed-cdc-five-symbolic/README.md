# Thin profiles and rich births in five-mark tree quotients

An internal trivalent tree has leaves in five marked groups. The quotient
identifies all leaves in each group. Its rooted half profile consists of
the possible total XORs at the marks, with one fixed nonzero stem color A.
Write B for another palette color, and C=A+B. Let E be the dimension-four
subspace of even subsets of the five marks, and fix an odd vector t. Write
each flux uniquely as A·(v+t)+B·p with p,v in E. Swapping B and C while
fixing A sends tau(p,v)=(p,v+p), preserving each profile.

At a fork the other two roots have colors B,C. For the first orientation,
the resulting pair from (p,v),(q,w) is

    (v+q+w, p+w).

The second orientation is its tau image. The complete oriented sums are
interchangeable up to this union, because each normalized child is
tau-invariant. All additions are over F2. This follows by taking the
first palette map A→B,B→A and the second A→C,B→B and adding the
fluxes. That produces a sum in which the odd reference t is again
present in the A component and cancels in the B component.

A profile is rich if it contains a vertical fiber (all v for fixed p)
or a horizontal row (all p for fixed v); otherwise it is thin.
A horizontal row also supplies its full tau-diagonal. Joining a
vertical fiber to a single opposite point produces a horizontal row.
Joining a horizontal row to a point produces a vertical fiber, while
its tau-diagonal produces another complete diagonal and hence a full
row, via tau. Thus richness is inherited; an inherited rich state
always has a row. Joining any two rich profiles gives every pair:
for two vertical fibers the independent variables are v,w, for two
rows they are p,q, and for a row first and a fiber second they are p,w.

At a physical split edge, a full profile on one half guarantees a
flow because the other profile is nonempty. Two rich profiles at the
split already intersect if either contains a horizontal row: a row
meets any vertical fiber, and a row meets the tau-diagonal of any
other row. Only two vertical-only rich profiles can still fail.

Consequently, if a quotient has no flow, one can choose a split edge
with both sides either thin or *rich births*, i.e. a rich parent of
two thin children. If all directed halves are thin any split works.
Otherwise descend from a rich half into a rich child until finding a
rich birth. Its stem gives a split, and if the other side is also rich,
both sides must be vertical-only. An inherited rich half contains a
horizontal row, so that other side must also be a birth. This rules
out any need to generate descendants above rich births for the final
existence check.

For distinct marks i,j, let K_ij be the rank-two subgroup obtained by
allowing every palette value on the pair vector e_i+e_j. If a rooted
half is invariant under translations by K_ij, every ancestor is also
invariant: the subgroup survives arbitrary palette relabeling on
each orientation and then its union. For a robust whole five-mark
quotient, merging i and j preserves terminal cut robustness.
The proven four-mark relative theorem supplies a balanced flow after
the merge, even fixing the stem color. If the sum of the two half
translation stabilizers contains K_ij, the two halves can adjust the
merged discrepancies and produce a flow on the unmerged quotient.
In particular a branch with K_ij can be discarded throughout this
case search.

Do not mistake invariance under tau for invariance under all palette
changes. The literal binary rooted tree

    (((2,3),(4,3)),((3,0),(4,0)))

has a 44-point thin profile with translation stabilizer {0,1,8,9}
in packed (p,v) coordinates (p high nibble, v low nibble).
That dimension-two stabilizer has no K_ij. The executable witness.py
recomputes the result by direct palette recursion rather than the
symbolic fork formula. No assertion about impossible full-palette
invariant stabilizers follows from this example.

More generally, let X,Y be the two profiles at the hypothetical
split, and consider their difference sumset D=X+Y in the coordinate
group E×E. Any actual robust quotient must have D+K_ij=E×E for each
pair of marks: the stronger four-mark theorem gives all balanced
demands after that merge with the stem fixed. This is useful necessary
screening, not a sufficient extension theorem. The candidate
checks must also enforce exact, or safely over-approximated, cut bounds.

Symbolic.lean verifies the row, fiber and diagonal one-point transfer
identities by ordinary Lean proofs on Boolean coordinate vectors.
The rooted-tree and re-root arguments above are written mathematics.
Exploratory saturation files are not a solved five-mark case.


## Equal density is not full saturation

In any finite binary additive group G, when |X|+|Y|=|G|,
a point z is missing from X+Y exactly when Y is the complement
of z+X. If a missing point exists, all missing points form a coset
of the translation stabilizer of X, with no forced size such as
half the group. The same observation applies separately to the
two oriented child sums, then the union can still miss an
intersection of the corresponding cosets.

The small independent check polarity.js exhibits two tau-invariant
abstract sets X and Y of sizes 4 and 252 in E×E, whose complete
two-orientation fork has size 252 and stabilizer size four. This is
a counterexample to a generic equal-density pruning identity,
not a claim that those sets are reachable as literal branches.
Strict |X|+|Y|>256 does give a full oriented sum by pigeonhole.

## Replays and limits

    sha256sum -c PUBLIC.sha256
    python3 witness.py | diff -u WITNESS.log -
    node polarity.js | diff -u POLARITY.log -
    lake env lean Symbolic.lean | diff -u SYMBOLIC.log -
    python3 symbolic_check.py | diff -u SYMBOLIC-CONTROLS.log -
    lake env lean StabilizerWitness.lean | diff -u STABILIZER-LEAN.log -

The separate [physical expansion proof](../prescribed-cdc-physical-expansion/EXPANSION.md)
contains its own exact controls. The symbolic arithmetic was inspired
by iterative interactive public mathematical peer analysis and
independently checked. No full five-mark conclusion or historical
priority is claimed here.
