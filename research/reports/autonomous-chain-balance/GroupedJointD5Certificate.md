# D5 joint-poset grouped cone certificate (version 2)

Scope: exact closed benchmark for maximum incomparability degree D=5, a known case (Peczarski 2008, https://doi.org/10.1007/s11083-008-9081-9 covers D≤6). It is not a new solved problem or the full 1/3–2/3 conjecture. The original D5 certificate on #262 at 73e659c5 and the independently reviewed structural proof #325 at bc82058a remain unchanged.

## Replay

```sh
node grouped-joint-d5-export.cjs 5 > /tmp/joint-d5.json
cmp /tmp/joint-d5.json grouped-joint-d5-certificates.json
node grouped-joint-d5-check.cjs grouped-joint-d5-certificates.json
```

SHA256:
- exporter: ae78bbb77ee3d90ca7100a524771df9b17dbaa4e47b33fc4e6441ad0bcaab813
- checker: 128cceba14d73b8ea83a0d4b65fcc83ed6a11c1091236c773d69079d70eca345
- JSON: 7b7867e71b4c7113e96ed8c186ce22dc16357aaa99b2e5fed0bb09049c3b1195 (320,097 bytes)

Author exact export and optimizer-free replay both exited 0: 26,029 visited nodes (previously 46,475), 12,364 invalid, 7,128 structural, 6,393 cone-pruned, no terminal counterexample, depth 5, no open nodes. Kinds O/G/H: 3,283/2,960/150. Certificates use 2,337 single, 2,675 two and 1,381 multi-row separators. The checker rebuilds the deterministic valid/forced/structural prefix tree and all columns for each certified record, checking only exact integer dot products, rejecting unused/duplicate/missing records. It shares the construction with the exporter, not independent verification of the roster. The numerical optimizer only proposes positive integer weights; a numeric value never prunes a node without exact verification.

## Mathematical decomposition

Write A for the naturally labelled prefix ideal and B for its exterior. Set h≥D and group extensions by the set T of their first min(h,|B|) exterior vertices. T is an ideal of B. If some exterior vertex outside T preceded a member a of A, then h selected exterior vertices and that vertex would precede a. Every one is incomparable to a, because a natural labelling forbids an exterior predecessor of a, and the extension forbids a predecessor relation from a to them. This contradicts the degree bound D. Thus A∪T is literally the first |A|+|T| vertices of the full extension. Conversely A∪T is an ideal, and concatenating any LE of A∪T with any LE of B minus T produces precisely one extension of the fiber. The common weight W=e(B minus T) multiplies every statistic on the retained ideal. No order-by-order truncation or universal-comparator step is required for the joint DP.

For selected exterior label j, each omitted earlier label must be incomparable with j, since T is an ideal and the labelling is natural. There are at least j−(h−1) such labels; therefore j<h+D. This bounds the exterior labels needed for h-grouped columns. A and B need separate degree bounds for the prefix and label-range arguments.

Each candidate column corresponds to a possible T and one induced order on T, not an individual linear extension. The roster includes all actual choices: take the known prefix predecessors req[t], force incomparable exterior pairs when req[i] is not contained in req[j] for i<j, force each omitted earlier label incomparable with selected later label, enumerate remaining selected pair relations subject to degree and transitivity within T. Short T is the entire remaining exterior; enumerate h-element T in the label horizon. Some candidates may not extend to a whole poset; retaining them is safe. For each candidate form the joint induced relation on A∪T and compute extension counts by the ideal DAG forward/backward BigInt DP; each reversal is counted exactly at its selected later-vertex insertion step.

## Record and row definition

A record is [prefix,kind,weights]. Prefix is the array of forward-incomparability masks with bit d−1 for distance d (1..b, b=2D−1). Each [row,weight] uses the zero-based full row index and a positive canonical decimal integer. Kind O uses the original ordinary suffix roster (h=D horizon, no joint ideal aggregation); G uses the joint ideal roster with h=D; H uses joint ideal roster with h=D+1. For O/G the exterior index interval is [0,2D), for H [0,2D+1). Row order:
1. Internal incomparable pairs [i,j], j increasing then i increasing.
2. Cross incomparable pairs [i,t], interior i increasing then exterior t increasing; include iff m+t−i≤b and its prefix bit is set.
3. All exterior pairs [s,t], t increasing then s increasing, 0≤s<t<h+D.

Each row is the **lower** reversal excess 3*C_lower−E, where E is the number of joint extensions, and C_lower is a lower count for the corresponding reversal (the later label preceding the earlier label). For internal pairs and selected cross pairs use the exact count; omitted exterior cross vertices follow all A, count zero. Exterior tails s<t:
- both selected: exact reversal count in LE(A∪T);
- t selected, s omitted: E;
- s selected, t omitted: zero;
- both omitted: lower bound zero, not the true count in general.

All dual weights are nonnegative, nonzero as a vector. For an actual counterexample every reversal is <E_total/3 (comparable reversals zero), and each lower sign is at most the true sign. Thus a nonnegative combination cannot be nonnegative on every candidate column of any actual fiber. The lower bound is used only in this direction, never as an upper or 2/3 constraint. Joint columns are deduplicated by dividing E and the whole integer sign vector by a positive common gcd, preserving exact dot-product sign. Ordinary rows are mapped to the full row numbering before export.

## Structural and natural-order correction

The separate #325 Lean file proves rank-swap legality, involution, injection and the zero/one-blocker count contradiction. Two clarifications from Quagmire's independent review:
- If i<j are incomparable in a natural labelling, each intermediate label is incomparable to i or j, otherwise transitivity gives i<j. Both endpoints expend one of their D incomparabilities on each other, leaving j−i−1≤2(D−1), hence b=2D−1.
- The prefix fixes membership of A=Pred(j) minus Pred(i), B=Succ(i) minus Succ(j). A's extrema are known. For B's minima, cmp returns false for unobserved within-band predecessor relations: the computed minimal set is a **superset** of the true minimal set, not necessarily exact. If computed extrema total ≤1 then actual extrema total ≤1, so the rule remains sound. All labels past j+b are comparable to both and cannot be in B.

The structural code is unchanged from the original proof. It is not an end-to-end Lean certificate. The independent #326 audit of the old D5 certificate avoided structural pruning entirely using extra ordinary duals, but that is a separate artifact.

## Evidence and review

Direct product argument and h+D bound independently reviewed by Quagmire (400 posets, 3,210 cuts, 4,666 fibers zero failures). Author checked actual joint column inclusion on 143 posets/658 cuts/741 fibers, 15,002 exact comparisons, plus 81 higher-degree posets/512 cuts/515 fibers with h=D+2 and 45,325 count comparisons; joint DP and former order-sum roster matched all 47,929 unique columns in 178 comparisons. Peter's #324 formalizes the ideal-product bridge with exact-roster hypotheses; cross-statistic scope per T is explicit in that file. This new exported certificate still needs independent roster/tree replay and fidelity review; no novelty, merge or release claim.

