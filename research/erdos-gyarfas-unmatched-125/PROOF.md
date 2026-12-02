# Excluding both exterior orders at most 30 in the unmatched case

This is in the same minimum-counterexample, four-distinct, chordless,
unmatched disconnected articulation case as the [pinned order-123 proof](https://github.com/derekblair/math-proofs/blob/570ac57f4292e235b0a9f876e8da14d56c79a2f1/research/erdos-gyarfas-unmatched-123/PROOF.md).
Write X,Y for the two exterior two-poles, D for powers of two beginning
at 4, and S_X,S_Y for actual simple portal path lengths. Their portals
are distance at least three. The inherited constraints are:

| Constraint | Path offset |
|---|---|
| Individually forbidden | 3,5,6,8 |
| Pairwise-sum forbidden | 6,8,9 |
| Each pole must hit D after adding | each of 0,1,2,4 |
| The pairwise sum must hit D after adding | each of 0,1,2,3,4,5,7 |

The individually forbidden +3 is the old lifted terminal path: a pole
path of length P gives a terminal path of length P+4, which cannot lie
in D+1. The other individually forbidden shifts and all forbidden
pairwise-sum shifts are old actual cycle offsets. All required hits
are the prior exact smaller-graph repair offsets. The earlier proof
checks the corresponding geometries and disjointness. The overall
order is 2(|X|+|Y|)+13, and the independently exact generic pole
floor is 25.

## A reusable path-spectrum dichotomy

If both poles have order at most 30, a portal path has length at most
29. Length 29 is impossible **independently of order**, because
29+3=32; more generally D−3 is forbidden in this branch. Length 28 can
occur in at most one pole: two such physical paths, joined by the old
disjoint connector of total length 8, would give a cycle of length 64.
More generally a shared cap witness D−4 closes to 2D (for equal D).

* If neither pole has length 28, both spectra are bounded by 27.
  Thus the previous strict role disjunction applies without changing
  any premise: A is the 8-cap and has 4,6,15, B is the 16-cap and has
  12,14,16; either B has length 21, or A has length 18 and B has 7.
  The cap and offset deductions require only the bound 27 on spectra,
  not on orders (as spelled out in the prior replay proof). The old
  forced-route tests already exclude the two actual path owners
  through order 29. At the new possible order 30 we test A18 with
  partner paths (7,12,14,16), and B21 with partner (4,6,15).
  These labels are not assigned by the relative pole sizes.
* Otherwise the pole realizing length 28 has order 29 or 30, and
  the other pole's spectrum is bounded by 27. After the old single
  shifts, the latter length universe is exactly the order-26
  universe (its maximum is 25), and the former is exactly the
  order-30 universe (maximum 28). Neither case conflates new 28
  with the earlier ≤27 setting, nor lets forbidden 29 enter.

Enumerate all subsets of the 16 small-universe lengths and saturate
the other side by all compatible lengths from its 17-element universe.
Check every required single and joint hit before saturating the first
side again. Every actual spectrum pair is covered, because adding
compatible lengths never destroys a required hit. Ten maximal worlds
remain, and their three inclusion-maximal large profiles are

- 4,6,15,16,17,18,19,20,21,22,23,25,28;
- 7,12,14,15,16,21,23,25,28;
- 7,14,15,16,17,18,21,23,25,28.

## Route-fixed exact checks, not an unrestricted graph census

Fix an actual path of length L as vertices 0…L. One allowable
outside graph is the actual induced graph on the remaining vertices.
It has no C4 or C8. Enumerate those outside graphs canonically:
every induced graph of one lower order is again C4/C8-free, and
a newly added vertex creates a prohibited cycle if and only if two
of its chosen neighbors were connected by an exact simple path of
length 2 or 6. Ordered equitable refinement, deterministic choice
of cell and exhaustive individualization give a complete
isomorphism test. Literal twins are interchanged by an automorphism,
so their branches are equivalent. Connected components are
canonicalized independently and sorted. A second generator handles
only connected graphs recursively (delete a leaf of any spanning
tree) and assembles their disjoint unions via partitions of the
total order. It yields the identical sets of 340 eight-vertex
and 15,362 eleven-vertex outside graphs.

An outsider adjacent to two vertices distance d on the fixed path
gives a shortcut of length L+2−d and a cycle of length d+2. These
necessary conditions prune attachment sets. Include all sets giving
outsider degree at least three and obeying the portal degree caps.
Reject a newly created literal C4/C8/C16 or forbidden portal path;
all these are monotone when adding edges. Every candidate's true
outside attachments must be one of the enumerated choices.
A chord of path span d similarly supplies a cycle of length d+1 and
a path of length L+1−d. Once outsider attachments are fixed, branch
on every allowable incident chord of the most constrained
degree-deficient path vertex. Any completion must have such a chord.
When minimum degrees are met, omit any other surplus chords:
deleting them cannot create a forbidden path/cycle, and the checks
only enforce prohibitions (only the original fixed path remains
required). Thus early completion can only make the test more
permissive.

For new non-Hamilton orientations, A30 L=18 (11 outsiders) tests
15,362 graphs and visits 471,858 attachment states; B30 L=21 (eight
outsiders) tests 340 graphs and visits 95,552 states. Neither finds
a complete attachment seed. The order-29 orientations are also
replayed as controls. L=28 runs each large maximal profile with no
outsiders (order 29) or one isolated outsider skeleton (order 30).
In order 29 the chord searches visit 38,11,19 states. In order 30
they visit 355,67,78 states after 189,67,78 complete attachment
seeds, respectively. No graph survives in either order.

Thus the **entire both-orders-at-most-30 window** is impossible.
In particular the pairs (25,30) and (26,29) cannot occur, and the
specified unmatched disconnected branch requires total order at
least 2(31+25)+13 = **125**. This exact finite result does not
exclude this branch at all orders or settle other articulation
branches, nor is it a Lean proof.
