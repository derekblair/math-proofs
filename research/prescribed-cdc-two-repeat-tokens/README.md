# Four clean singleton clades on each of four anchors force a six-mark flow

Take two distinct original trivalent vertices and their connecting path. Suppose each endpoint has two outward rooted arms, each containing all six marks and at least **four label-closed singleton clades**. Then the marked tree quotient has a nowhere-zero Klein-four flow. Neither arm size nor off-arm size or type along the connecting corridor is restricted. Which labels remain exceptional may differ independently in each of the four arms. This is a partial theorem, not a general six-mark decision.

## Physical supports and cuts

An away-side singleton clade contains only its specified mark and every occurrence of that mark in the whole rooted arm. For four distinct clean marks these subtrees are disjoint. Replace each with the respective literal leaf: its rooted profile is necessarily that leaf's singleton normalised load, and all paired uncapped cuts are the same (0,1) or (1,0). Thus the exact subtree replacement preserves every full colour load and all paired cuts. It leaves each nonexceptional label occurring just once, and can leave arbitrarily many copies of either exceptional label anywhere in the residual tree. Both exceptional labels need not actually repeat.

The four original outward arms are edge-disjoint and each is full-support. Every nontrivial mark cut must therefore cross at least one physical edge within each of the four arms. Robustness of this anchored quotient is automatic, independent of its internal cuts. If any rooted part of an outward arm is replaced by another actual branch of the same support and subset load profile, all four anchor supports remain; all marker cut lower bounds of four therefore still hold. Ancestral reachable sets can only shrink. Such a replacement preserves an assumed noflow in this context, but is not an assertion that arbitrary cuts outside automatic robustness are unchanged.

The previously verified robust-through-five theorem then forbids any pure pair period in any orientation of this actual noflow. Indeed merge that pair of labels, normalize the stem of a merged flow, and restore the leftover two-bit pair defect by a translation period of that branch. This proof uses exact load sets and no pinned-flow assumption. Pure periods may not be dropped from an arbitrary lower envelope outside this anchored setting.

## Exact two-token antichain

Allow repeated labels 0 and 1 after relabeling; every other label occurs at most once. At a fork the requirement is equivalent to both child requirements plus disjoint supports outside labels 0 and 1. Ordinary Lean proves the generic multiplicity equivalence for any predicate of repeatable marks. Every proposed retained load set has a genuine literal witness, independently re-evaluated as a physical tree with this token restriction, and with its actual support. The complete basis tracks support and exact load subsets, up to the permutations S₂×S₄ preserving the two repeatable labels.

At an ostensibly small local full/full fork of width at most 512, each child and descendant also has width at most 512 by monotonicity (each fork contains a translate of each child). Thus larger rows are not needed to prove a contradiction from noflow. Starting with actual leaves, close under the token grammar; each row without a pure period must either have a contained retained row of the same support or be larger than 512. An independently implemented coverage verifier checks all 51,680 valid relative joins: 48,670 have such a contained basis row, none of the remaining rows is large, and 3,010 have a pure pair period. The period cases are excluded by the physical robust-no-flow replacement argument above, not by assuming that larger profiles retain the period. Inductively, in an assumed robust anchored noflow with a small envisaged fork, replacement witnesses always furnish a represented nonperiodic lower row. These replacements retain the token restriction because two children share no unique label.

The exact producer closes with 692 representative states, including 529 full-support rows (18,030 labelled within the fixed exceptional-pair frame). Orbit/labelled counts for supports 1–6 are

    2/6, 3/15, 5/60, 27/591, 126/4614, 529/18030.

For terminal pairing the exceptional sets in the two arms need not be the same. Take all relative S6 permutations and deduplicate to 376 full-support profile orbits. The independently checked 33,155,055 paired forks all have width greater than 512. The verifier stops accumulation as soon as a strict majority is witnessed: the reported least certified *partial* width is 513, not the exact minimum of the complete fork widths. There are zero small forks, including zero periodic small forks.

## From the local width exclusion to flow

Suppose the original quotient has no flow. At each endpoint of the chosen path, if the outward full/full fork has width at most 512, represent each of its outward arms by the physical dominated witnesses, as above. The terminal comparison contradicts that local width, since replacing can only reduce it. Thus both endpoint forks have strict majority widths. Across any edge of the connecting path both exact complementary profiles retain a strict majority under additional forks. They share the normalized frame of size 1,024, hence intersect. Matching that load vector gives actual zero total load and a nowhere-zero flow, contradiction.

Consequently in any robust six-mark noflow and for any such pair of branch sites, at least one of the four outward full-support arms has at most three clean singleton clades. This is a restriction on possible narrow-comb configurations, not an exclusion of all three-or-more-repeat arms.

## Replay

Run ./replay.sh with C++20, Python 3, Bash, and Lean 4.27. Independent source checks all actual witness trees, support and repeat multiplicities, every allowed finite cover transition, and the complete relative terminal count. Lean checks the exact counting grammar and the numeric majority step. No unsupported end-to-end Lean or full six-mark resolution claim is made.
