# No irreducible 31-column five-row profile

Scope: exact finite replay and analytic coverage argument, with the earlier exhaustive four-row neutral-block classification as dependency. Not a result on every length, not Lean, and not an additional claim about the first-six or full Tokushige existence problem.

A neutral 3d-column block is a set of positions that can be marked with exactly d of each difference hue in every row. Here irreducible means no neutral block of size 3, 6, 9, or 12. The prior four-row atlas has no irreducible 12-column profile and has exactly the supplied 72 normalized weighted representatives at length 11, modulo independent constant row translations and placement of equal types (there may be further equivalences). The 12-column statement also excludes all larger sizes by restriction to 12 positions. This packet uses that certified scope as a dependency. The atlas is the 72-row output of the length-11 stage in the prior [91-column packet](../tokushige-six-91-cutoff/PROOF.md). Replay can optionally regenerate and compare it.

## One chosen row difference

Translate each column to make the first row zero, and regard a normalized five-row type as 0 and four ternary digits. For any fixed pair of rows e, slice the column multiset by the three residues of their difference. The two rows have constant difference in each slice, so one is redundant for neutrality, leaving four representative rows. A neutral block from that reduced slice is neutral in all five original rows: constant row translations only permute hue counts. Therefore every slice of a globally irreducible profile has size at most 11, and every size-11 slice is one of the 72 templates after independent row translation. At length 31, the only sorted residue-count patterns are (9,11,11) and (10,10,11).

## Exact early-neutral oracle

Enumerate each positional triple in its six base-rainbow markings. For each label row other than the normalized base, subtract one from its three hue counts. Save the signed centered histograms as a signature. A zero signature gives a neutral triple. A neutral six has exactly two occurrences of each base hue, so its marked positions split into two base-rainbow triples. Their signatures are opposite. Conversely two disjoint triples with opposite signatures give a neutral six. A pure tail histogram (3,0,0) up to order contributes a coordinate +2; it can never cancel another centered triple with minimum coordinate -1, so these signatures may be omitted. All seven remaining local signatures, namely zero and the six ordered repeat/missing pairs, are injected into signed digits -3..3 preserving negation. Four such digits in balanced base 7 give a unique exact integer key. In the incremental check, new triples all contain the appended position, so only earlier triples can be their disjoint partners. The control reconstructs a literal marking on each reported witness and checks its distinct indices and all five hue histograms.

## Two eleven slices

Give the two size-11 slices distinct residues 1 and 2, by shifting the collapsed row's label by a constant and choosing their order. Row permutations among the other three rows and a common translation of their three relative offsets preserve the split direction and block neutrality. They reduce the first 11-slice to 20 symmetry representatives of the 72 templates. The second is tried as each of all 72 templates and 27 translations, because its offset may differ arbitrarily from the first slice. This covers 38,880 pairs. Every pair has a positive neutral six, even without any pair-marginal filter or adding the nine columns. All explicit witnesses occur within the first 18 positions of the 22-column lists. The first-witness prefix-size counts are 29,502 at 14, 7,707 at 15, 1,452 at 16, 204 at 17, 15 at 18. Exactly 30,720 pairs also pass the optional partial-margin test (that test is never used for exclusion). Therefore no pair of rows can have two 11-residue slices.

## Ten exact heavy-fibre overlaps

It remains that every row pair has residue counts 10,10,11. Its unique heavy value is the sum in F3 of its columnwise differences: the other part sums to 10*(0+1+2)=0. Thus the heavy value for e=(i,j) is Q_j-Q_i, where Q_i is row i's sum in F3. Subtract Q_i from every entry of row i and renormalize each column by row 0. This makes every one of the ten heavy residues zero without changing neutrality, so every heavy slice is an equality fiber x_i=x_j.

Each edge e of K5 has domain the 72 four-row templates times 27 independent relative translations, lifted to weighted column types on its equality fiber by copying the collapsed row. Exactly 1,944 entries are produced per edge. For distinct edges e and f, the common equality fiber has three row classes, hence nine normalized types: the two equality forms have different two-point supports, so they are independent even when the pairs touch. Any global profile induces ordinary agreement of the two local count vectors on each of these nine types, not only equality of an overlap total. Conversely pairwise exact agreements on all overlaps uniquely reconstruct a global integer multiset, since any five row labels over three symbols contain a repeated label and therefore every global type belongs to an equality fiber. Multiplicity bound two is inherited and also necessary, since three identical types admit a neutral triple.

Ordinary arc consistency removes a value only when its packed nine-count overlap lacks any equal partner in the other domain. After two changing sweeps, all ten domains have size 912 and the third sweep is fixed. To branch on the first equality fiber e=(0,1), retain one representative per action of the six permutations of the other rows and the global sign (multiplying every hue by -1). These preserve all zero equalities, residue-count requirements, neutrality, and the atlas characterization; the code compares complete raw count vectors modulo these actions. This leaves 100 first-domain representatives. Then enumerate the remaining candidates by minimum remaining values, recomputing arc consistency after each branch. An optional exact range filter sums per-type minimum and maximum multiplicities over the incident domains; this safely bounds total size and each hue margin, and did not reject any node in the actual run.

The proof search finished after 102 branch nodes, far below its explicit 1,500 cap: 99 arc-rejected, one branching, and two completed assignments at depth two. Both reconstructed multisets have total 31 and correct margins, and both contain the same neutral six, with column type codes and marks:
    (12,0), (12,1), (30,2), (10,2), (28,0), (28,1).
The code checks this using the literal positional oracle; its log records both full reconstructed multisets and all ten assigned atlas/translation indices. There were no survivors and no cap hits.

## Replay

Inputs: tokushige-91-four-row-length11-profiles.json SHA-256 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77.
Both controls are dependency-free Node scripts invoked with the atlas JSON file as their sole argument:
- tokushige-31-two-eleven-control.js SHA-256 3c2ec773cd1b6165d28404192bff6f43c67741cd6017953e3c49a2c24c08da5f; exact .log SHA-256 8801ab273de80848ee1d9c5c18916708b606a9465b235e953f4cd8f86ad0e95c.
- tokushige-31-all-heavy-control.js SHA-256 64000c1f309cdd2bdfcc17e4d6285f6df80492c90904a652f8d0bbc43f794439; exact .log SHA-256 afd3ec1b9b859501adde65a404c938b36e1ad3e8d52573d811da8339ea2cc25a.

Exact finite replays ran in V8 and audited every positive marking. The bounded pilot closed this single length rather than leaving capped states. No novelty-priority, Lean or broader-length claim.

## Consequence for the first six

A five-row list of length at least 31 contains a neutral block of size 3, 6, 9, or 12 by restriction to 31 columns. In a six-row list, a fixed pair difference decomposes the columns into three such five-row slices. Without any permitted neutral block they each have at most 30 columns. Hence the total is at most 90; in length class 1 modulo 3 the cutoff is 88. Repeated deletion decreases length and preserves this class, and the semantic lift transports any shorter solution back. The [Lean bridge](../tokushige-six-semantic-lift/LEAN.md) checks this implication with both the combinatorial deletion hypothesis and bounded solvability explicit. Neither is discharged by Lean here, and the six-row problem is open.

Run `sh REPLAY.sh` for hash checks, the two exact Node replays, and a literal Python verification of both terminal witness records. To also regenerate the input atlas from the prior checked generator, run `FULL_ATLAS=1 sh REPLAY.sh` with both packet directories present.
