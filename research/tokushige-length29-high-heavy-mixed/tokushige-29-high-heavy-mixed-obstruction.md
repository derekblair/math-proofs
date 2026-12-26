# Tokushige length 29: high-heavy mixed census and bounded all-heavy tranche

This packet gives a pattern count and a scoped infeasibility result. The count alone is not a claim of attainability or infeasibility. The feasibility tranche covers all ten pair margins heavy with between one and three nonzero heavy residues. No feasibility search of other all-heavy patterns, 8/9-heavy patterns, or the all-light case. No Lean claim.

## Input scope and exact margin pattern action

Use the normalized zero-row-sum gauge from the dense-Z packet: because 29=-1 in F3, adding each row's own F3 sum to every entry gives zero row sums, and subtracting row 0 from each column preserves them. Earlier neutral-block slice results imply each pair has at most one size-11 bucket and none bigger. The only ordered margins are L=(9,10,10), Z=(11,9,9), P=(10,11,8), N=(10,8,11). Heavy residues on Z,P,N are 0,1,2 respectively. A heavy pair value labels an oriented abstract edge, using increasing row index as canonical orientation; L is an unoriented marker. Under a row permutation, reverse the residue sign whenever the canonical orientation flips. Global sign then negates all residues and leaves L fixed. These actions are exactly what the finite census uses. They preserve the zero-sum gauge, completeness of any earlier local condition and neutral-block irreducibility.

Use two bits per edge for the 4^10 possible patterns. For each not-yet-covered word having at most two L edges, independently enumerate its distinct images under all 120 row permutations and both signs, and mark those images. Tabulate by L count and B, the count of nonzero heavy residues (P/N). The orbit counts for B=0,...,10 are:

- 10-heavy (L=0): 1,1,3,9,25,46,74,81,63,29,10 (342 total).
- 9-heavy (L=1): 1,2,11,37,100,188,248,212,108,29,0 (936 total).
- 8-heavy (L=2): 2,6,32,101,242,368,372,212,63,0,0 (1,398 total).

For each bin the sum of orbit sizes agrees with the independent raw multinomial choose(10,L)*choose(10-L,B)*2^B. The three raw totals are 59,049, 196,830 and 295,245; all 2,676 representatives are counted. The feasibility tranche is L=0, 1≤B≤3, so exactly 13 orbits covering 20+180+960=1,160 raw patterns.

## General touching-triangle filter

For each heavy edge e, the equality raw difference=h_e is an 11-slice, with one row redundant for neutrality. The prior exhaustive 72 weighted four-row templates times all 27 relative row translations form its candidate domain. Expand each candidate to a raw weighted normalized-type profile, assigning the restored row its fixed phase. Two different heavy edges have affine-independent equality forms (distinct coefficient-vector supports), so nine common normalized types. Candidate states must agree on all nine integer counts on the intersection.

When two heavy edges meet at row o, orient each outward from o, reversing its ambient raw margin and phase if needed. Their other endpoints are rows u and v; their outward phases are a,b. Define U=x_u-x_o-a and V=x_v-x_o-b. The row and column margin vectors are the exact recentered signed vectors of the respective edges. The oriented third raw difference x_v-x_u is (V-U)+(b-a); hence the cyclic diagonal count for V-U=k is the exact count on the third pair at its correctly oriented residue k+b-a. This applies to all L/Z/P/N orientations and all phase discrepancies, not just a flat diagonal. For each needed ordered triple of margin vectors, enumerate every 3-by-3 count matrix with those row margins, column margins and diagonal counts: choose its first two rows, derive its last row and verify all entries are nonnegative. Record the possible ordered (first row, first column) pairs. These are exactly the histogram vectors seen by the other centered difference on a proposed heavy fiber. Use this table only as a necessary compatibility test, in addition to all nine overlap counts. Exactly 27 table instances were used by this tranche.

## Bounded result

Select a first heavy edge maximizing its stabilizer among row/sign symmetries of the fixed phase word, identify weighted fiber states only via that stabilizer, and thereafter choose a remaining fiber with shortest domain. Filter future candidates by pairwise compatibility. If a future domain is empty, no completion can extend those fixed assignments. For completeness the source records any surviving terminal (and never counts it as failure); it would also detect ambient overflow or literal neutral blocks on a partial union. There were no such extra prunes in this tranche.

Each orbit had a fixed cap of 2,500 visited nodes and 12,000 proposed choices; neither was hit. Table/overlap alone ruled out all phases: 929 visited first-depth nodes, 13,043 proposed choices and 12,114 empty future-domain prunes. No branch reached a second selected fiber. Maximum per orbit was 258 visits and 2,102 proposals. There were no terminals and no uncovered-tail completions attempted. This excludes the stated 13 orbits and no others.

## Replay

Run Node with tokushige-29-high-heavy-mixed-control.js and the frozen 72-template four-row length-11 JSON (SHA 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77). Source SHA 449ad4c313eaa46520bc958c51160f70e5719190deb341ac7bba3a6be5d64a32; exact log SHA f1ade1a90982f21f424fb55391fc45729e1eba21b7edf9d57d7a933afbdf0ff6. This packet makes no general length-29, first-six, discovery-priority, or Lean claim.
