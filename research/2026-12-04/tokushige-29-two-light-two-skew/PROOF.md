# Tokushige length 29: exactly two light and exactly two skew heavy margins

Computer-assisted exact exclusion only of this one neutral-block-irreducibility tranche: five rows, length 29, two light L margin pairs, two nonzero-heavy P/N pairs, six zero-heavy Z pairs in the zero-row-sum gauge. No Lean, full length29, or cutoff-downgrade claim.

## Independent orbit count

Row relabeling negates heavy phase on reversing edge orientation; global sign negates it as well. L is invariant. In exact orbit marking, two light edges are either adjacent or disjoint. Their stabilizers under row permutations have sizes 4 and 8. Within either fixed light graph the remaining eight edges carry two marked nonzero heavy phases; on each cycle length d of their permutation, the fixed-pattern polynomial contributes 1+2z^d for positive sign product, or 1 when negative. Coefficient z^2 gives fixed-count sums over sign-plus and sign-minus of (140,20) for adjacent L, (152,40) for disjoint L. Division by signed stabilizer sizes gives 20 and 12 orbits respectively. The raw coverage is 3,360 plus 1,680 = 5,040; these 32 mutually disjoint orbits exactly match the direct census. Independent portable Burnside SHA 1c0f96123007ed980d79a40aeb8307ad369cbe77c76811d519c7e3cf8f9b501b.

## Exact local conditions and analytic affine table test

Prior complete four-row 11-column atlas of 72 weighted templates times the 27 translations supplies every heavy fiber state. Two distinct heavy equations give exactly nine raw normalized overlap types, and the multiplicities must agree on all nine. Light pairs have prescribed margins but no heavy fiber domain.

At touching heavy edges orient both outward from their shared row. Recenter differences U,V by their outward phases a,b; the exact third difference is V-U+b-a. Let A,B be the ordered row/column margins of the U,V table and G its cyclic-diagonal margins for V-U. To derive an exact non-enumerative condition, put d0=A0-B0, d1=A1-B1. Define t01=M01-M10, t12=M12-M21 and t20=M20-M02. Row minus column gives t20=t01-d0 and t12=t01+d1. Also G1-G2=t01+t12+t20, so
    t01=(G1-G2-d1+d0)/3.
With first row (a0,b0,c0), the first column is forced to (a0,b0-t01,c0+t20). Put e=M11. Row/column sums force all other cells once e is chosen, and the zero cyclic diagonal gives
    e=(G0-a0-B2+c0+A1-b0+t01)/2.
Thus each first row admits at most one table; exact integrality and nonnegativity are checked along with the prescribed row/column and diagonal sums. Conversely the reconstructed table is the required one whenever these checks hold. This gives a literal affine feasibility test, not an approximation. Portable audit tokushige-29-touching-table-affine-audit.js SHA 26a964eaae38e65eb3c57c7a690bc108e872012d166d55d9cc57384da439ceb3 compared the formula against exact enumeration on all 28 used keys and matched completely; log SHA f3245d6cb2412d4101946271fbd34d14b8a7cd774ae4da779c1ba64655e6c30c. The CSP also independently checks literal first-row/first-column pair sets by choosing row/column and center cell instead of two full rows, and audits its indexed root list against literal filtering in every phase.

## Bounded dispositions and literal branches

Per-orbit caps 2,500 visits and 12,000 proposals; actual maxima 936 and 3,995. Total 7,277 visits, 61,300 proposals and 54,023 empty future-domain failures. There are 24 depth-two visits across four phases. Eleven are rejected by literal neutral sixes, ten by ambient margin overflows, and the remaining three (phase 3311000000) have every third-choice probe kill a future domain. Thus no closure uses depth three or abstraction alone on a live branch. No terminal, cap, or uncovered-tail search. Explicit unresolved=[].

All marked blocks and overflow unions are exported. Separate witness audit tokushige-29-two-light-two-skew-witness-audit.js SHA 4650995a5cc153c871f1da8abd778056edc1ec1ddde76cc6db9eb9edcafa802c, exact log SHA a24e57dcbda92dd0eedc805b64b646767d434898d2da0b178003beeb15537127, directly recounts all eleven neutral histograms and ten overflowing bins and reports unresolved-empty. Focused replay of all four exceptional phases exports the full assigned unions and literal membership for every neutral mark; all marked positions were verified distinct and all five distributions equal to (2,2,2), independently using base-three strings. Full literal branch audit tokushige-29-two-light-two-skew-literal-branch-audit.json SHA a4bc782aa25e8d441318bbc6a0262ae0db82e2da1df39e506dbbc12c3d76f772 (3663 bytes).

## Replay and complement update

Run Node with tokushige-29-two-light-two-skew-control.js and frozen length11 atlas. Raw atlas note SHA c28ea2ecd3949100b5246bf5afa24d3d34253fa7e476d8cd4558d97f0394156b; canonical no-final-LF JSON SHA 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77. Optional lo,hi arguments select a disjoint half-open orbit range. Actual V8 runs used five seven-orbit ranges (last [28,32)) under matching -batches prefix. The two-light merger checks contiguous exhaustive coverage, duplicate phases, exact L/B and unresolved roster; SHA 0ef1271a215238baca28d2e39851ed376ab6adf1247bf3c251c855464e81a108. Main source SHA e931115e128f8de0394cc1a6c533fce982a53e9bdde6d88ee6e91f86a42318aa; exact merged log SHA 8d82d554c7a31e8f26f48921478e34f0934b52e8df3cf397368900433eb5728d (11625 bytes).

This removes only the newly checked 32 orbits and 5,040 raw patterns from the prior 3,855/791,241 complement, leaving 3,823/786,201 outside the documented exclusions. Within L=2 the count becomes 1,358/289,440. These remain unclassified architectures, not feasible profiles. The 85 cutoff is unchanged.
