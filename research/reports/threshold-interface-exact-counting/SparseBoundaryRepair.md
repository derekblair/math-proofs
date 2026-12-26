# Output-sensitive high-rank and high-disagreement repair

Dec. 6, 2026. This extends two earlier exact counting methods, [FeasibleAffineFlats.md](FeasibleAffineFlats.md) and [HIGH-RANK-DISAGREEMENT.md](HIGH-RANK-DISAGREEMENT.md), by replacing multiplicity-sensitive overflow listing and point-by-flat subtraction with (i) a fully sparse Boolean matrix product and (ii) one signed global orthogonal-pair count, or row-specific counts when top coefficients vary. The result is a deterministic superpolynomial exact #SAT saving in a new explicit boundary regime. It applies to arbitrary signed polynomial-bit top weights and, more generally, any efficiently evaluable Boolean top. Unrestricted THR∘THR remains open.

## 1. Sparse high-point discovery from affine-flat keys

Keep the exact augmented affine rows, rank-truncated feasible down-set, RREF and cumulative counts C(W) of FeasibleAffineFlats. Let k be the chosen rank cutoff, F_k the number of feasible flats of rank <=k, and H_k the number of assignments whose active span has rank >=k. Split n variables into two halves X,Y, with N=2^ceil(n/2) an upper bound on either length. Each rank-k flat W has an exact integer basis. Its annihilation condition on a pair (x,y) is an equality of two tuple keys, L_W(x)=R_W(y), using the augmented constant on the Y side.

For every W of rank k and every tuple key shared by its X and Y lists, create a distinct middle bucket (W,key). Define a Boolean matrix A with rows x and columns buckets, A[x,(W,key)]=1 iff L_W(x)=key; define B with bucket rows and y columns similarly for R_W(y). Store only nonzeros. Total input incidence size M<=2 N F_k. The Boolean product A B is supported **exactly** on high-rank assignments: a pair is in its support iff it annihilates at least one generated rank-k flat, equivalent to having active rank >=k. The output size is H_k, regardless of how many rank-k flats contain a pair. This avoids enumerating the F_k H_k possible repeated solution occurrences. Exact integer tuple calculations and hash/sort preprocessing take poly(n,input bits) times M, as in the previous MITM method.

Use the deterministic fully sparse Boolean multiplication theorem of Abboud–Bringmann–Fischer–Künnemann, [arXiv:2309.06317v1](https://arxiv.org/html/2309.06317v1), Theorem 1.6: for input M and output H=M^r, time O(M^{sigma(r)+epsilon}) for any epsilon>0, where sigma solves the rectangular exponent equation omega(sigma−1,2−sigma,1+r−sigma)=sigma. Lists of distinct nonzero output entries are returned. This is ordinary Boolean multiplication, not signed cancellation-sensitive sparse multiplication. When a known upper bound on M,H is used, pad the input with disjoint no-output entries up to M and a disjoint dummy rectangle of size Theta(H) at O(sqrt(H)) incidence cost. Since H<=M^2 in the relevant regime, this reaches the advertised scales without changing real output. Remove dummy entries afterward. The general output-sensitive backend or an exhaustive fallback gives a correct algorithm if a proposed parameter budget fails; no claim that the input always obeys the promise.

## 2. Replace all-flat subtraction with one weighted #OV correction

Let f(U) in {0,1} be the actual top output on the active gates in a flat U. For flats W of rank <k (the **low down-set**), define lower Möbius coefficients

    lambda(W) = f(W) - sum_{V<W} lambda(V).

The unique rising-chain labeling of the earlier report computes these by the lower-zeta inverse: process cover edges in descending label order, subtract source value from destination. Thus for **every** low U, f(U)=sum_{W<=U}lambda(W). Coefficients have polynomial bit length: the rank is <=n and a coarse bound is |lambda(W)|<=(F_k+1)^(n+1); since F_k<=sum_{j<=n}binom(m,j) when m polynomial, its logarithm is polynomial. Evaluate the predicted sum from already-computed cumulative counts:

    P = sum_{rank W<k} lambda(W) C(W).

For every low assignment its contribution to P is exactly f(U(x)), without excluding high assignments first. List the high pairs by the sparse product of section 1. Evaluate the actual top directly on all H_k listed assignments, giving T. The correction to remove their spurious contributions to P is

    R = sum_{z high} sum_{rank W<k, W<=U(z)} lambda(W).

Then the exact answer is P+T−R. Signed weights, zero rows, repeated and scaled gate rows, and arbitrary Boolean tops are all handled by the affine closure and exact Möbius formula.

For each low W pick any basis I_W of original gate row indices. Membership W<=U(z) is equivalent to all basis rows being annihilated by z. Let q_W be the 0/1 indicator of I_W in m dimensions and d_z the 0/1 indicator of **inactive** gate rows. Then W<=U(z) iff the ordinary integer dot product <q_W,d_z>=0. Thus R is a signed weighted bichromatic **orthogonal-vector pair count**. For each bit of |lambda| separately, select positive and negative query subsets, count their orthogonal pairs exactly, multiply by the signed power of two, and sum. Only polynomially many bit passes are needed; no large arithmetic values enter the #OV backend.

Use Chan–Williams [*Deterministic APSP, Orthogonal Vectors, and More*, SODA 2016](https://people.csail.mit.edu/virgi/6.1420/papers/detapsp_soda.pdf), Theorem 1.2 and Section 4: #OV on S vectors with dimension c log S is deterministic S^{2−1/O(log c)} for the stated range of c. Partition the larger of the two lists into blocks of at most S=min(F_k,H_k), pad small sides to S, and run the same theorem. To distinguish bipartite lists, append (1,0) to query vectors and (0,1) to data vectors; same-side pairs are not orthogonal. Dummy vectors get both bits one, so padding never contributes. If distinctness of vector objects is desired, append separate unique binary-ID coordinates on the two sides, with zeros on the opposite side; this preserves cross dot products and gives distinct indexed vectors. Duplicate gates and duplicate high feature vectors are counted with their actual multiplicities. With polynomial m and S>=2^{c_0 n} for a fixed c_0>0, the dimension is polynomial in n and the saving is 2^{Omega(n/log n)}. Thus R can be computed in O*(F_k H_k / 2^{Omega(n/log n)}) under that regime, rather than scanning all pairs. If one list is small, use the literal product. The zeta method, sparse multiplication, and #OV algorithms themselves are established prior algorithms; the composition is the reported contribution.

## 3. A new quantitative boundary regime

Take any fixed 0<a<=1/7, and suppose

    F_k <= 2^{a n+O(log n)},    H_k <= 2^{(1-a)n+O(log n)}.

The earlier direct repair bound F_k H_k can be 2^{n−O(log n)}. New cumulative-count preprocessing costs O*(F_k N). Sparse matrix input exponent is M_0=1/2+a, output exponent H_0=1−a, measured in base 2 per n. Use the safe square multiplication bound omega<=12/5. For candidate enumeration exponent E=1−a/7, the three shape exponents in the sparse theorem, expressed now in units of n, are

    A=E−M_0=1/2−8a/7,
    B=2M_0−E=15a/7,
    C=M_0+H_0−E=1/2+a/7.

They satisfy 0<B<=min(A,C) for a<=1/7. Tiling the outer dimensions by square blocks of side 2^{B n} yields rectangular exponent <=A+C+(omega−2)B<=1−a+6a/7=E. The monotone equation in the sparse theorem then gives a running-time exponent at most E, plus arbitrarily small fixed epsilon from the theorem and sublinear preprocessing overhead. Thus high-pair discovery has a fixed power saving 2^{(1−Omega(a))n}. For example a=1/12 gives input exponent 7/12, output exponent 11/12, and enumeration exponent <=83/84. The latter arithmetic is kernel checked. Literal high-pair evaluations cost O*(H_k), also with a power saving. The #OV global correction supplies the dominating 2^{n−Omega(n/log n)} time. If either list has log-size o(n), its crude product is already power-saving under the stated upper bounds; more explicitly, if F_k<2^{a n/2} or H_k<2^{n/2}, use the literal product and retain a fixed saving.

This regime is genuinely nonempty at the old multiplicity boundary. For an explicit family let s=floor(a n) Boolean selector bits, r=n−s other bits, and two affine equality gates per data coordinate:

    [2 * binary(selector) + x_i = b],   b in {0,1}.

Every selector-zero input has one active row for each data coordinate, of independent rank r; outside, no gate is active. Feasible flats of positive rank j consist of choosing j distinct data coordinates and one bit per coordinate: different choices have different data pivots or augmented constants, and opposite bits of the same coordinate are infeasible. Hence

    F_k = sum_{j=0}^k binom(r,j) 2^j,
    H_k = 2^r.

Choose k so F_k is the largest value <=2^{a n}; successive ratios are polynomial in n, so F_k>=2^{a n}/poly(n). Every high assignment has a different complete active set; deduplicating by active pattern does not reduce their number. The old product estimate is at least 2^n/poly(n), whereas the new theorem gives a superpolynomial saving. This family itself is simpler than an arbitrary dense circuit and is just a parameter calibration example, not a hardness claim.

## 4. General threshold gates with x-dependent centres

The same idea extends to the previous [high-rank disagreement method](HIGH-RANK-DISAGREEMENT.md), not only affine exact equalities. Let the bottom gates be arbitrary linear thresholds g_i(x,y), and permit any efficiently evaluable center beta(x) and any Boolean top f(x,g). Put e_i=g_i XOR beta_i. For subsets J of at most k−1 indices, compute the usual Boolean Möbius coefficients Delta_J(x) by evaluating f(x,beta(x) XOR 1_J) and doing the lower subset inversion. The number L of these queries is sum_{j<k}binom(m,j). Use the established dyadic box index to compute each M_J(x)=#{y: every e_j=1 for j in J} exactly. Use ranks of *distinct* Y scores, retaining all individual y labels in the same rank cell, so ties and duplicate scores are exact. Coefficients have at most k+1 bits. The predicted sum is

    P = sum_x sum_{|J|<k} Delta_J(x) M_J(x).

It agrees pointwise with the actual top when fewer than k mismatches occur. Need correct the remaining high region H, not every repeated k-subset occurrence.

**Sparse product:** For every k-subset J build the dyadic ancestors of each y and the disjoint dyadic box cover of the mismatch query of each x. A middle bucket is (J,box); connect x to the boxes in its query, and y to the boxes containing it. The Boolean product is supported exactly on pairs with at least k mismatches. Let M bound the *actual* total preprocessing incidence size over all queries and boxes of size <=k, both X and Y, including all stored ancestor incidences and query-box incidences. This also bounds the sparse product input size. Indexed lists are distinct even when their rank values coincide. The coarse estimate M <= O*(N (C m(n+1))^k) is not required to be tight; compressed distinct rank dictionaries can be much smaller.

**Row-specific #OV correction:** After listing H, group high points by their X half. At fixed x, compute all mismatch vectors for its H_x listed Y's. The contribution to remove is the weighted subset count over J and these mismatch vectors, exactly the same orthogonality formulation as section 2 with Delta_J(x) in place of lambda(W), for that row only. Thus using #OV separately on each row gives a superpolynomial saving on the total L H whenever both binding list sizes are 2^{Omega(n)}; otherwise use literal counts.

A concrete sufficient regime is

    L <= 2^{a n+O(log n)},
    M <= 2^{(1/2+a)n+o(n)},
    H <= 2^{(1-a)n+O(log n)},  0<a<=1/7 fixed.

Preprocessing and sparse discovery have the same power-saving analysis as above. If L<2^{a n/2}, all literal row pair counts take O*(L H), already power-saving. Otherwise, on rows with H_x<2^{n/4}, total literal work is at most O*(N L 2^{n/4})<=2^{(3/4+a)n+o(n)}, a power saving. On all other rows min(L,H_x)>=2^{Omega(n)}, so summing the standard exact #OV bound gives O*(L H/2^{Omega(n/log n)}). The whole algorithm therefore has deterministic 2^{n−Omega(n/log n)} time. This conclusion depends on the actual index-size and high-support bounds; it is not unconditional #SAT for arbitrary threshold circuits.

A calibration family uses a selector of s=floor(a n) X bits and m=n^C distinct data subsets S_i of size b=(C+3)ceil(log2 n), C fixed >=2. Let g_i be the OR of the data bits in S_i, gated by the selector being zero; one affine threshold implements it by a sufficiently large negative selector penalty. Use center zero. Outside the rare selector-zero region no mismatch occurs. Within it, a uniform input makes every g_i true except with probability <=m 2^{-b}=o(1), by the union bound. Choose k with binom(m,k) approximately 2^{a n} up to polynomial factor; k=O(n/log n), and L is within polynomial factors of this boundary. H=(1−o(1))2^{n−s}, while the old overflow occurrence count sum binom(d,k) is at least (1−o(1))2^{n−s}binom(m,k), with d=m on all-true points. Because selector bits lie on the X side, each Y score has <=b+1 distinct values, so total index size is at most O*(N L poly(n) (O(loglog n))^k)=2^{(1/2+a)n+o(n)}. This realizes the occurrence regime of interest with distinct gate functions. As above this is a calibration example, not a hardness claim; selector simplification can solve this particular family faster.

## 5. Verification and limitations

- `FlatSparseRepair.lean` kernel verifies the general finite signed sum/correction identity, interchange of weighted counts, orthogonality/containment, equality-key union, and 83/84 exponent arithmetic; Lean 4.36.0, standard axioms only, no sorry/native_decide.
- `flat-sparse-repair-replay.cjs`: exact RREF/tuple and sparse support bridge, signed Möbius formula, weighted OV and literal full count on 483 fixtures, 160,288 assignments, 10,086 generated flats, 28,450 high assignments, 93,818 repeated solution occurrences, 58,155 stored incidences and 82,968 weighted orthogonal-pair checks.
- `threshold-sparse-repair-replay.cjs`: independent compressed-distinct-score dyadic unions, arbitrary signs and x-dependent center/top, tie exact, sparse output and signed row correction. 399 fixtures, 88,032 assignments, 55,071 high points, 4,151,783 preprocessing incidences, 46,170 rectangles, 494,419 repeated occurrences, 253,082 correction pairs.
- The replays use literal tiny Boolean products and orthogonal pair counts to independently test reduction correctness, not the asymptotic fast algorithms. The bounds and graph-to-index/lattice algorithm are written arguments using cited primary theorems, not fully Lean formalized.
- No universal F_k/H_k or center/disagreement bound, no THR∘THR lower bound, no P vs NP claim. Actual Google unavailable, hosted primary literature reviewed; priority unestablished.
