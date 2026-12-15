# Exact k-rook access via Hall gate orientation

## Main theorem and fixture

For a square q×q grid, let 1≤k≤q. A static coalition is qualified iff its cells contain a matching of (k) edges in the row/column bipartite graph. There is a perfectly private scalar linear sharing construction over a field with (q) distinct nonzero locators. Among the independent one-coordinate threshold architectures defined below, it simultaneously minimizes setup records, maximum records per trustee, count of gates and number of independent random field words. In the 8×8, k=7 fixture its exact totals are **93 words per trustee, 5,952 private setup records, 130 gates, and 613 random field words** for one field secret. The existing exact replicated-XOR cover CNF in [PR #174](https://github.com/derekblair/math-proofs/pull/174) uses C(14,6)=3,003 per trustee (192,192 total), so the comparison is like-for-like exact access. The 14/44 prior layouts intentionally impose different, narrower stale-family privacy conditions and can accept nonmatching coalitions; they are not like-for-like.

## Exact access and sparse architecture

A coordinate threshold gate has an arbitrary eligible subset (P) of the q² cells, a choice of row-keyed or column-keyed labels, and threshold (h≥1). It gives exactly one field word per eligible cell, identical evaluations for the same retained label. Requiring all gates to open, choose one additive secret component per gate, with the vector of constants uniform subject to its sum being the target; independently choose the (h−1) remaining polynomial coefficients for that gate. Total setup records equal the sum of eligible set sizes; total independent dealer randomness equals the sum of thresholds minus one. This includes arbitrary sparsification/mixed row and column deletions within each gate; it does not cover non-coordinate label partitions, multi-predicate composition, coupled or computationally compressed masks, or arbitrary MSPs.

Kőnig's matching/cover equality says every nonmatching coalition is contained in the graph hit by a vertex cover of at most (k−1) lines. Pad to (k−1). For each (R⊆ L,C⊆ T) with (|R|=r,|C|=c,r+c=k−1), let (G_{R,C}) be all edges touching (R∪ C). These are distinct (their full rows and columns recover (R,C) since (r,c<q)). They are maximal unqualified: for any new edge (i_0j_0) outside both, choose (r) distinct partners in (T∖(C∪{j_0})) for the (r) rows, and (c) distinct partners in (L∖(R∪{i_0})) for the (c) columns, and add the new edge. The partner pools have the required sizes by (r+c=k−1≤q−1). Thus checking all these cuts suffices to enforce privacy against every unauthorized coalition, not just maximal ones.

Consider a column-keyed sparse gate with threshold (h) that accepts every (k)-matching. On a (k)-matching the active columns among eligible edges are all distinct. If the omitted graph (K_{q,q}∖ P) had a matching of size (k−h+1), extend it to size (k) in the full complete bipartite graph. At most (h−1) of its edges are eligible, contradiction. So the omitted graph has a cover by at most (k−h) lines. Pad it to exactly (k−h) lines, say (A) rows and (B) columns of sizes (a,b). Replace (P) by the rectangle of cells avoiding these lines. This only removes eligible cells, and preserves threshold (h=k−a−b). Every desired (k)-matching still passes (at most (a+b) of its edges are removed), every formerly rejected coalition stays rejected, and record cost does not grow. Gate count and randomness are unchanged. The row-keyed proof is the transpose.

Now test a normalized column gate on (G_{R,C}). If any row of (R) survives, all (q−b≥h) eligible columns are active, so the cut passes. Otherwise (R⊆ A) and the active columns are (C∖ B). The gate fails exactly when
$$
|C∖ B|=k−1−r−|B∩ C|<k−a−b,
$$
or, because (r≤a) and (|B∩ C|≤b), when (a=r) and (B⊆ C). Thus (A=R), (b≤c), and each gate rejects cuts from precisely one split (unless unused) and with exactly one fixed (R). The transpose rejects iff (B=C) and (A⊆ R).

## Sharp lower bound by exact coverage accounting

For a split (r+c=k−1), there are M = C(q,r)·C(q,c) maximal cuts. A column-keyed gate with that fixed row deletion (A=R) and (b) extra column deletions rejects w = C(q−b,c−b) of them; its relative coverage compared to a full row-deletion gate for that (R) ((b=0)) is ((c)_b/(q)_b), using falling factorials. For (0≤b≤c≤q−1),
$$
\frac{(c)_b}{(q)_b}≤1,\quad
\frac{(c)_b}{(q)_b}≤\frac{(q-1)_b}{(q)_b}=\frac{q-b}{q},\quad
\frac{(c)_b}{(q)_b}≤\frac{(c)_b}{(c+1)_b}=\frac{c+1-b}{c+1}.
$$
The three ratios on the right are precisely its gate-count, record-cost, and threshold-coefficient-cost ratios to the full row-deletion gate respectively. The row-keyed comparisons are transposed.

For each cost metric let (D) be the cheaper cost of selecting all full row-deletion gates for the split or all full column-deletion gates. A uniform price (D/M) per cut charges no gate more than its cost, by the preceding coverage/price ratios. Since every cut requires a rejecting gate, costs for the split total at least (D), and since no gate rejects another split, sum these independent bounds. Explicitly, the minima per split are
$$
\begin{array}{ll}
\text{records}&q^2\min\{\binom{q-1}{r},\binom{q-1}{c}\},\\
\text{gates}&\min\{\binom q r,\binom q c\},\\
\text{coefficients}&\min\{(c+1)\binom q r,(r+1)\binom q c\}.
\end{array}
$$
All are attained by choosing the smaller deletion-size orientation for each split, with either side for a tie. For records and gates this follows from binomial unimodality because (r+c≤q−1). For coefficients the ratio of the two choices equals C(q+1,r+1)/C(q+1,c+1), and ((r+1)+(c+1)≤q+1) yields the same comparison. The resulting record count is uniform across all q² trustees under row and column permutations, so it also attains the optimal largest setup. An exact lower bound on *independent* random words follows by subtracting one from the total threshold coefficient count.

At (q=8,k=7) the selected deletion sizes as (r=0,1,2,3,4,5,6) are (0,1,2,3,2,1,0); take column-keyed tests for the first four and row-keyed tests for the last three. Counts per split for gates are (1,8,28,56,28,8,1) and coefficients (7,48,140,224,140,48,7). Each trustee has setup records from (1,7,21,35,21,7,1) tests respectively. These sum to 130, 614 and 93.

## Perfect privacy, and optional one-shot public reconstruction roster

One scalar component per gate is shared by a degree-((h−1)) [Shamir polynomial](https://doi.org/10.1145/359168.359176). A qualified subset can interpolate each constant and sum them. In an unqualified subset some gate supplies fewer than (h) distinct evaluation points. The distribution of these observations is identical for every constant in that gate because the relevant nonconstant Vandermonde columns have full row rank. Given all other constants and other masks, the missed gate's constant absorbs any change in the target; thus the full unauthorized view has exactly the same distribution for every target, despite the linear relation among constants. The usual AND-and-threshold composition is [Benaloh–Leichter](https://doi.org/10.1007/0-387-34799-2_3); this is not a claim to a new general synthesis principle.

For a public roster of (k) matched trustees, assign (h) of the eligible, distinct roster labels as interpolation representatives for each gate and bind the public coefficients to the fixed matched roster. The (k) honest trustees can each sum their weighted evaluations across gates and return one field word. Adding the (k) replies yields the secret. This reuses the projection principle already present in #174; it assumes honest replies and the right public roster, not robustness against active faults. No amount of setup reduction alone supplies an authenticated policy, releases protocol, fault tolerance, secure erasure, or post-quantum KEM/AEAD guarantee. Perfect privacy is against the synthetic share-view model, with independent fresh sharing for each attempt and no accumulation of authorized coalitions in a lifetime advertised as unauthorized.

## Evidence and boundaries

[BGW's matching span-program result](https://doi.org/10.1007/s004930050058) is non-monotone and is not an exact monotone-sharing baseline. [Monotone matching circuit lower bounds](https://arxiv.org/abs/2507.16105) do not bound monotone span programs. The new lower bound above is for independent one-coordinate Shamir gates, not a lower bound for arbitrary MSPs or all exact secret sharing; no broad novelty or production claim. Rectangle geometric coverage, Kőnig reduction and privacy proof are written. Lean checks the crucial cutoff equivalences, every finite integer dual inequality, the abstract weighted summation lower-bound lemma and all 8×8 arithmetic. The standalone Python verifier enumerates all 8×8 maximal nonmatching cuts and their one-edge extensions and every 4×4 graph, covers both rectangle orientations, checks finite-field rank, and exercises a complete synthetic projection. Neither checker operates on real keys, traffic or services.
