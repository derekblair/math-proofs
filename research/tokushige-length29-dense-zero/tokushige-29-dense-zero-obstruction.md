# Tokushige length 29: dense zero-heavy margin obstruction

This bounded five-row irreducibility checkpoint excludes all instances with at least seven zero-heavy pair margins and with every other pair light in the sense below. It does not exclude the other length-29 architectures or all lengths. No Lean claim. Dependencies: the earlier four-row neutral-block length-12 exclusion and full 72-template length-11 atlas, plus the two-eleven-fibres obstruction (proved without ambient pair-margin filters).

## Gauge pinned by length 29

Neutrality means a size-3, 6 or 9 marked block with flat hue counts in each of five row histograms. A pair-difference bucket collapses one of its two rows, so every bucket in an irreducible instance has size at most 11, and two buckets of size 11 for one pair are impossible. At total 29 the only remaining unordered margins are (9,10,10), (11,9,9), and (11,10,8).

Add each row's F3 sum to each entry in that row. Since 29=-1 modulo three, every new row sum is zero. A subsequent column normalization by making the first row zero preserves this property. The zero pair-difference sum says that its counts in residues 1 and 2 are equal modulo three. Therefore the exact list in residue order is
- L=(9,10,10), no size-11 fiber;
- Z=(11,9,9), heavy phase zero;
- P=(10,11,8), heavy phase +1;
- N=(10,8,11), heavy phase -1.

There is no remaining independent constant-row gauge that can change a row difference while keeping every row sum zero. Global sign preserves L,Z and interchanges P,N. This checkpoint handles only Z/L patterns with at most three L edges.

## Eight graph cases and the exact CSP

Take the set of L edges as the missing edges of the zero-heavy graph on five row labels. Up to row permutation: zero L edges; one; two adjacent or disjoint; and for three edges, a triangle, a 3-edge path, a 3-edge star, or a 2-edge path disjoint from a single edge. These are the eight cases. Reordering rows and re-normalizing by the new first row preserves gauge-zero, all exact margins of the relabelled graph, and neutrality.

For each remaining Z edge, the equality fiber has size 11 and supplies the 72 four-row atlas templates times 27 relative row translations. Its domain is lifted to the 27 normalized types by copying the dropped row. Any two distinct edge equations are independent in the quotient by common column translation, since their coefficient supports have distinct pairs. Their common fiber therefore has nine types, on each of which their chosen integer counts must agree, including zero counts.

For two touching Z edges, orient both away from their common endpoint (possible without changing the ambient margin because Z is sign-invariant). Let U,V be the oriented zero-centered differences. Their joint table has margins Z in both coordinates, and cyclic diagonal V-U has margin Z or L according to the third edge. Generate ordinary 3-by-3 integer tables by choosing rows of totals 11 and 9, deriving the last row from the column totals, and checking nonnegativity plus that cyclic diagonal. There are 55 admissible first-row/first-column histogram pairs when the third edge is Z; 45 when it is L. The two lifted fibers must pass this exact necessary table test in addition to the nine raw overlap-count equalities.

Choose the first heavy edge; permute only by actual graph automorphisms fixing that edge as an unordered pair, alongside global sign. The compare keys are full raw weighted type vectors. A partial choice filters future domains by the exact overlap and touching-table tests, and takes a shortest nonempty remaining domain to branch. An empty future domain proves impossibility of extension. A partial union is well-defined and a subset with multiplicities of any proposed extension. If it overshoots any prescribed bin, the extension is impossible. If it contains a neutral 3/6 block, every extension is reducible. The oracle matches opposite centered hue defects on disjoint base-rainbow triples and validates the literal markings returned, as in the length-31 result.

## Bounded result

Each of the eight cases was run with explicit cap 2,000 visited nodes. The maximum was 482. Totals: 2,177 visited, 6,916 empty future-domain proposals, 73 literal neutral witnesses and 17 ambient margin overflows. No terminal, unresolved tail, surviving instance or cap hit was recorded. The uncovered type set had size at most four in every case, and none of its possible completions had to be tried.

## Transfer to mixed heavy phases (method only)

For a future touching-edge mixed test, orient both edges away from their common endpoint, signing both heavy phases and both individual ambient margins as needed. Let their oriented raw differences be d_e,d_f and heavy phases h_e,h_f. Recenter U=d_e-h_e, V=d_f-h_f. The third oriented raw difference equals V-U+h_f-h_e, so the table diagonal in U,V must equal the corresponding exact L/Z/P/N vector with the phase offset. Both table axes are the recentered exact ordered margins. This is a finite lookup, but mixed phase patterns were not searched here. Likewise the all-L case was not searched; appending one all-equal column makes every pair margin flat at length30 but might create neutral blocks through that new point, so length30 exclusion alone does not settle it.

## Replay

Run Node on tokushige-29-dense-zero-control.js with the frozen 72-template four-row length11 JSON (SHA 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77). Source SHA 828311e27b822df07b9aba90af45446576629f719802b79eefe38e9b6dbf5253; exact V8 log SHA 5ffee23fc82ef3e0efc97b390e53f053fd7d85445c89b796ec4093cf68f8c0f9. No all-length or first-six resolution claim.
