# A smallest real suffix-basis gap and a new token-grammar flow theorem

This packet concerns marked trivalent trees and nowhere-zero Klein-four flows on their leaf-identified quotients. It neither asserts nor refutes the full six-mark statement.

1. A literal seven-leaf, six-support rooted arm of width 60 defeats the proposed reduction of all narrow combs to the previous one-/two-label suffix family. It is period-free and has actual tracked cut structure. Neither an arbitrary number of suffix steps nor arbitrary rooted two-label off-arms fix that reduction.
2. A stronger, different infinite class is completely verified: if there are two distinct branch sites and each has two outward full-support rooted arms with at least five **label-closed singleton clades**, the tree quotient has a flow, with no restriction on the connecting corridor or arm size. This includes arbitrary repetition location and count of one label in each outward arm, not just basal distinct leaves followed by a restricted suffix. Different arms may repeat different labels. The width proof needs no robustness assumption.

## Exact geometry of the one-repeat stratum

A label-closed singleton clade means an away subtree supported only on one mark which contains all occurrences of that mark. Distinct such labels give disjoint physical subtrees. Contract each of these mono subtrees to a marked leaf. Its exact rooted colour profile is the singleton normalized load A at its label, by conservation and the existence of proper colours on a trivalent rooted tree. All its paired even uncapped cut values are (0,1) or (1,0), just as for an actual leaf. Thus the contraction changes neither any root colour profiles nor any original paired cuts. This is literal equality, not dominance. With six clean singleton clades the reduced arm has exactly six distinct leaves. With five the remaining mark can occur arbitrarily often, leaving the other five each present exactly once.

Equivalently a rooted shape in this class has a designated exceptional marker r which may repeat: every other mark occurs at most once. Its exact recursive grammar permits any leaf, and a fork when both children separately satisfy that grammar and their supports overlap only in r. Lean proves this counting equivalence for arbitrary trees. This class permits repeated label occurrences inside proper branches *before* the first full-support fork.

## Unconditional width certificate within the token grammar

Temporarily label the repeat marker zero. Generate real rooted profiles with bottom-up joins, preserving the single-occurrence condition and quotienting by simultaneous S5 permutations fixing the repeat marker. A possible lower basis replaces a larger load set by a subset of the same support. This use of dominance is only to prove a **lower bound on width**, not to claim preservation of stronger cuts or robustness in other contexts. Because exact fork profiles are monotone under load inclusion, terminal width lower bounds transfer.

The independently checked certificate has 98 actual witness orbits with support sizes 1–6 respectively admitting orbit/labelled counts

    2/6, 2/15, 3/60, 8/345, 23/1530, 60/3585.

The producer has safe exploratory filters (it only proposes K-free load sets up to width 512). These filters play **no role** in the proof here. The independent coverage verifier reconstructs every S5 orbit and every one of the 6,555 permitted relative forks of final basis rows. Every output contains a same-support listed profile; no K/width escape occurs. Thus the finite cover is unconditional: induction on any real token tree shows its profile includes a listed real profile. The second checker parses each witness tree, recomputes its exact normalised profile directly from Klein-group tuples, and checks its actual mark counts and support.

At a terminal full/full fork allow the physical repeat label of each child to differ. We can take the union of S6 orbits of all 60 full-support basis rows, deduplicate to 46 representatives, and evaluate all relative S6 joins. The exact 377,820 comparisons have **minimum width 572**, above half of the 1,024-load ambient space. For two branching sites, choose an edge on their connecting corridor. Each half contains its outward full/full fork, so each complementary half profile has width at least 572 by monotonicity under additional forks. Their profiles must intersect in the same normalized stem frame, giving a true nowhere-zero flow. The connecting corridor may have arbitrary off-arms. No robustness assumption or K cutoff is used for that conclusion.

## The physical earliest gap to the previous suffix family

Take the rooted arm

    (4,((1,(0,(2,3))),(0,5))).

It has seven leaves, all six marks, repeats only 0, has exactly 60 normalized attainable loads, and has no pure pair period. Its laminar clade signature is hexadecimal 8000800100011114. Ordinary Lean verifies the literal profile width, period test, full support, and clade fingerprint. Its first full-support fork has a proper five-support child already repeating its marker, illustrating the missing morphology. It is not a noflow.

For rigor the comparison with the previous family needs no assumption about caps, robustness, or its old dominance frontier. Regenerate all 945 distinct-leaf basal labelled profiles. Close under attaching all six possible mono leaves and all 15 distinct two-mark cherries, including arbitrarily long suffixes, retaining all exact outputs of width at most 64. There is **no period or dominance pruning** at this stage. This gives 6,615 exact profiles after checking 138,915 joins. Width is monotone, so any exact primitive suffix profile of width at most 64 is included. An arbitrary two-label off-arm contains the literal two-leaf cherry profile at its stem, by the scalar B/C support theorem. Replacing all such real off-arms by their cherry lower subsets, and mono off-arms by their leaf profiles, therefore gives a primitive suffix profile contained in the original one. Every possible suffix profile contained in the 60-load witness would yield a primitive one of width at most 60, but none of the 6,615 is a subset. Hence this is a genuine set-inclusion obstruction to the earlier suffix reduction, not just absence from one filtered list.

The seven-leaf multiset generation uses a bottom-up grammar with marker 0 repeated and the other five each once. There are exactly 5,670 distinct full normalized labelled profiles, or 106 S5 orbits fixing the repeated label, and none of those orbits has a pure pair period. Of these, 27 orbits contain no primitive suffix profile in the unrestricted cutoff closure; the smallest width among those is 60. Any seven-leaf profile has width at most 64, because it has six fork orientations, so the cutoff is exhaustive for this question. Six leaves are the smallest possible full-support trees and are all admitted basal seeds. Thus this is a smallest leaf-order obstruction, not a claim that 60 is globally the smallest width on larger trees.

## Replay

Run ./replay.sh with C++20, Python 3 and Lean 4.27. It regenerates both closed finite objects, independently checks their coverage and literals, and executes the ordinary Lean controls. No external catalogue or network is required. The full narrow-comb family with several repeated labels remains open in this checkpoint.
