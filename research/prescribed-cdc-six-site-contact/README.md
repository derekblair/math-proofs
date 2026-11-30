# Exact full/full marginals and a smaller six-mark branching kernel

For an actual rooted marked trivalent tree with the stem set to A=(0,1),
write P and V for the exact high and low mark-word marginals of its
Klein-four loads. Thus p is even and v is odd; tau fixes p and sends
v to p+v. The tree has six available marks and a branch may use only
some of them.

**New exact local result.** Every full-support branch has |P| >= 7 and
|V| >= 11. If both children of a fork have full support, its marginals
satisfy |P| >= 28 and |V| >= 30. The latter two lower bounds are sharp:
all distinct-leaf rooted six-mark profiles give physical examples
attaining the respective bounds at a full/full fork.

**Path consequence.** At most five common-core branch vertices can lie
on a path in a no-flow quotient. Combining this with the independently
proved path-or-tripod structure of the branch-vertex skeleton, a
hypothetical robust six-mark no-flow has at most seven branch vertices.
This does not prove that no such path or tripod exists.

## The marginal order is exact enough

For the two child profiles X,Y, the exact recurrence is
P = V_X + V_Y and V = (P_X + V_Y) union (V_X + P_Y), with XOR sumsets.
This is the previously established projection identity, using
independence between the two children and tau on their respective
exact profiles. The support is the union of marks present in the two
marginals. Both output coordinates are monotone under independent
subset inclusion. Therefore an exact lower basis of the pair (P,V)
may use same-support subset dominance before arbitrary further forks,
with no K pruning or ambient robustness needed. This is not a
replacement of the joint (p,v) profile or any marked-cut signature.

From leaves the unrestricted lower-basis generator terminates at
33 orbits: by support size, 1/1/1/2/6/22 orbits and
6/15/60/225/2430/8505 labelled members. No width cap is used. Every
inclusion removal is upward with respect to the monotone product
order. The independently implemented direct-point checker verifies all
238,086 orbit joins against the final exact lower certificate; it
does not depend on dynamic deletion logic. Among these, its 113,130
unordered-orbit-relative full/full probes establish minima 28 and 30.
The producer uses ordered full/full probes, hence its count 187,110.
The minima among individual full supports are 7 and 11.
A literal distinct-leaf separate constructor finds 945 actual labelled
marginals (6 orbits) and independently attains 28 and 30 at a fork.

## Five same-axis factors meet any full opposite branch

On a common edge all six marks occur on either side. At each degree-three
vertex of the common-core subtree I, the third branch off a traversing
path also has all six marks. If a path has at least six such sites, use
the first as seed, joining its two branches away from the chosen
traversal. This is a full/full seed, so its low marginal has at least
30 distinct words.

At the last common edge fix the final palettes. Choose an output axis X
different from the terminal stem A. Work backwards and choose the same
X direction for every selected side arm and also for every unselected
intervening fork (freezing a single available load from each unselected
fork). The standard three-color palette walk says that the currently
forbidden direction f changes to the third color of {X,f}; hence it
remains different from X. This elementary fact and its arbitrary-length
induction are checked in PathFive.lean. In particular the transported
seed's stem axis is not X. In the complementary Y coordinate the
seed's marginal is therefore v or p+v and has size at least 30.

Use five selected full-support off-path branches after the seed.
Their p sets each linearly span the five-dimensional even space
(the exact scalar/nonmono span lemma). Greedily pick five independent
high words. Pick the marked load and its tau mate in each chosen arm
giving that high difference. These five choices vary independently
on the physical disjoint subtrees even when some labels coincide.
For each seed Y word they fill the entire affine X fibre. The resulting
profile has at most two missing Y fibres, up to affine translation.
The opposite full branch has at least seven Y words, whichever of
the three palette marginals is read. At least one is not missing, and
its X coordinate can be matched exactly. The terminal conservation
condition is met on the common edge, so the original quotient flows.
No cardinality or cut condition on the opposite branch is assumed
except full support.

There is a useful conditional five-site variant if a terminal
unselected degree-two vertex allows X=A, the unrecoded opponent's
tau direction, after the first backwards move. Four selected factors
then span a four-space H on X. **If** the opponent has a nonzero p
outside H lying in one of the seed's available Y fibres after the fixed
translations, the opposing tau pair supplies the fifth independent X
direction, and contact follows. Spanning of P alone only gives a p
outside H, and does not imply it avoids the two missing fibres; no
general five-site exclusion is asserted by this argument.

## Smaller conditional whole-tree kernel

Let B be the tree of genuine branching vertices of the suppressed
common core (remove reduced leaf stubs). In a robust no-flow B is
already known to be a path or a subdivided tripod. Any B path has
at most five vertices by the new theorem. If there is a tripod center
with arms a,b,c (counts excluding the center), each pair of arm counts
is at most four, so their sum is at most six and |B| <= 7. A reduced I
tree with seven branches has at most nine leaves, 16 vertices and
15 edges. Using the prior exact 1,190 restored unary bound per corridor
gives at most 17,866 original core vertices. Keeping the proven exact
profile-plus-paired-cuts exterior reduction, the previous kernel's
same counting gives at most
(16+15*1190+2)*21295*26-2 = 9,892,975,558 < 2^34 vertices.
These inequalities are checked in ordinary Lean. This is conditional
on existence of a robust no-flow, not a completed search of the kernel.

## Replay

Run LEAN=/path/to/lean ./replay.sh with C++20, Lean 4.27.0 and GNU tools.
The C++ independently checks the full finite marginal certificate.
Lean checks the elementary persistent palette walk and kernel arithmetic,
not the full projection census.
