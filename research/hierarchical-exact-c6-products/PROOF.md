# Exact C6 via cubic-rank hierarchical contraction

Input and output: ordinary adjacency lists of a simple undirected graph with a fixed vertex order; the number of unoriented simple 6-cycles, chords allowed. Recursively bisect the order. Let r≥1 bound the rational rank of every sibling adjacency block; neither r nor any factors are supplied. There is a deterministic exact algorithm of bit cost

    Õ(m r + n r³).

After constructing factors, the cycle-specific contractions take Õ(mr+nr²) operations per small prime (and Õ(log n) primes). This improves the r^6 typed-edge enumeration factor in the previous algorithm, not an unconditional all-graph exponent or an implementation benchmark. Graph storage can include isolates, and the n≤1 case returns zero directly.

## Exact factor discovery and denominator control

For a cut B, use actual basis rows U and nonsingular pivot square M. Solve candidate coordinates c from the column pivots of an input row R. Verify its whole binary row by the exact rational identity

    ||R−c^T U||² = |R| − 2 Σ_j c_j |R∩U_j| + c^T G c,
    G_ij=|U_i∩U_j|.

Only listed entries of R are read for the inner products; zero norm is equivalent to full equality over Q (do not test this modulo a prime). A failure requires one scan to find a discrepant column, which extends the pivot minor, and adjoining the actual new basis row. At most r failures occur in one cut. Maintain signed determinant D and adjugate J of M. For a one-row/column extension [[M,c],[b,z]], put t=zD−bJc. Block elimination gives the new determinant t and adjugate

    [[(tJ+(Jc)(bJ))/D, −Jc],
     [−bJ,                         D]],

where the displayed division is entrywise exact. Hence each update has O(r²) integer operations. To test a row use its current coefficient numerators with common denominator D and multiply the displayed norm by D², requiring O(r²+r|R|) operations, plus O(r·number of columns) on an actual rank increase. Earlier valid coefficients become zero-padded; recast once onto the final common determinant by exact division. Every coefficient, adjugate entry and intermediate in those operations has O(log(n+2)+r log(r+1)) bits by Hadamard on pivot minors, with O(log n) extra for summing intersections. The accumulations of intersection sizes per listed edge use only O(log n)-bit counters; no large-coefficient product is required per listed adjacency entry. Deterministic fast integer multiplication and division (https://annals.math.princeton.edu/2021/193-2/p04 for multiplication, and standard Newton reciprocal division) at the stated bit size gives Õ(m_cut r + |S|r³) bit cost. This includes dictionary membership in sorted adjacency lists, current inverse maintenance (r³ arithmetic over a cut, absorbed because |S|≥r), and storing both sides' factors. Edges appear across up to O(log n) levels of setting up the hierarchy, so sum the bound as Õ(mr+nr³).

Write each certified sibling block as B=U V^T / D with signed integer numerator U, binary V, and positive D (negate U if required). Use one common binary scale: let b be the maximum two-adic valuation v₂(D) over all cuts, and use the ring Z/(2^L) with L=6b+6 ceil(log₂(n+2))+2. For a cut with D=2^a d, d odd, multiply the stored numerator U by 2^(b−a)d^−1 in the ring, leave V unchanged. This represents the actual scaled adjacency 2^b A entrywise modulo 2^L, including both orientations of each cut (use transpose) and the zero diagonal. Here L=O(log(n+2)+r log(r+1)). No primality assumption or certified factor rank over the ring is used. For every homogeneous observable of degree e≤6 used below, its ring expression is 2^(be) times its original nonnegative integer count. That count is at most n^6, so the canonical representative is exactly the scaled count, without wrap; divide by 2^(be) in the integers.

For the strongest bound use small-prime CRT instead of that simpler binary-scale route. Form the product P of all positive pivot determinants by a balanced integer product tree; its bit length B₀ is O(n(1+r log(r+1))). There are at most B₀ distinct bad primes. Sieve up to X by doubling X until finding B₀+L₀ primes, where L₀=6 ceil(log₂(n+2))+2. Prime density gives X=Õ(B₀+L₀) (it suffices that pi(X)≥cX/log X for all large X); sieve plus actual doublings cost Õ(B₀+L₀). Use a product tree of the resulting primes and downward remainder propagation to recover P mod p for every prime, discarding divisors of P. Fast large integer products and divisions show Õ(B₀+L₀) total bit operations up to logarithmic factors: at each tree depth the total bit lengths of prime products are O(X log X), and every child remainder is obtained by one division of a parent remainder whose shared representation costs at most twice per depth. The initial root remainder costs similar time including P. At least L₀ primes survive. Keep precisely L₀, each O(log n)-bit since r≤n, and compute each observable modulo each retained prime, reducing each numerator and inverting the denominator mod p. Converting the O(nr log n) coordinate integers of O(r log r) bits uses Õ(nr²) bit time across all retained primes. Standard integer CRT restores nonnegative counts below n⁶; the product of L₀ primes exceeds n⁶. Neither prime selection nor rational verification is probabilistic.

## Exact hierarchical products and diagonals

Represent a matrix by its scalar diagonal and factors for both oriented sibling blocks at each node. At depth at most H=ceil(log₂n), if maximum stored width is q (number of columns in a factor pair), multiplying the represented matrix or its transpose by a vector costs O(n q (1+H)) ring ops: each sibling block is applied by two skinny factors, and the size sum per depth is n. No stored width is claimed to be a minimal mathematical rank.

For C=X Y, on a sibling cut whose parent has s vertices, form

    C12 = X11 Y12 + X12 Y22,
    C21 = X21 Y11 + X22 Y21.

Each summand is represented by applying a diagonal-child restriction of X, Y or their transposes to at most q factor columns. This uses O(s q² (1+H)) per node and gives at most 2q native columns for each direction. For C11 recurse on X11 Y11, then add X12 Y21 as a rank-≤q product; do the symmetric step for C22. Compute that update's factors by contracting the q×q middle matrix then applying it to one factor, taking O(sq²). Append the update to every oriented sibling cut in that child by slicing its factors to the two shores, and update each leaf diagonal by its length-q dot product. The update factors have only q columns, not q². Copies/slicing cost O(sq(1+H)) with appendable lists. At any descendant cut the stored result is the native ≤2q columns from its own recursion plus ≤q columns per proper ancestor correction, at most (H+2)q. Summed multiplication time is O(n q²(1+H)²). Thus a fixed number of products gives stored width r polylog n and Õ(nr²) ring operations. In particular obtain the complete represented A², A³, A⁴, A⁶ of the scaled adjacency and their actual diagonals. The replay independently checks every column of each resulting matrix against literal adjacency powers.

## Injective hexagon count

For each set partition π of the six named roles identify roles in each block. The number of maps constant on each block is hom(C6/π,G), with duplicate edges ignored because A has binary entries; any loop forces zero. Möbius inversion on the partition lattice says that the sum over π weighted by the product over blocks S of (−1)^(|S|−1)(|S|−1)! is the number of injective maps. One can derive this weight without a lattice reference: summing the block weight over a fixed block's refinements equals the sum of permutation signs on that block by decomposing into cycles, namely zero for block cardinality≥2 and one for a singleton. Divide the resulting injective count by 12, because each unoriented simple six-cycle has six starting roles and two orientations.

Only the following loopless simple quotient types can occur. The quotient is connected. A five-vertex quotient identifies just one pair, at cyclic distance 2 or 3, producing a square with pendant leaf or two triangles with exactly one common vertex. A four-vertex graph is a 3-edge tree (path or star), 4-edge unicyclic graph (square or paw), or the diamond K4 minus one edge. K4 itself would require using each of its six edges once in the closed original walk, incompatible with its four odd degrees. On three or two vertices the only connected possibilities are the triangle/path or the single edge. This list also includes the unchanged hexagon; a one-vertex quotient has a loop.

Writing d=A1 and using A now to denote the integer unscaled input adjacency, all quotient hom values are:
- hexagon: tr(A⁶);
- square with leaf: Σ_i d_i(A⁴)_ii;
- two triangles with common center: Σ_i ((A³)_ii)²;
- diamond: Σ_ij A_ij ((A²)_ij)²;
- square or triangle: tr(A⁴) or tr(A³), respectively;
- paw: Σ_i d_i(A³)_ii;
- 3-leaf star: Σ_i d_i³;
- 4-vertex path: d^T A d;
- 3-vertex path: Σ_i d_i²;
- edge: Σ_i d_i.

In the ring evaluate each formula with the scaled data. Their degrees are the number of distinct quotient edges, at most six. For the diamond, write the cut block of A as U V^T and of A² as X Y^T; all are ring factors. Sum over p,q,t the products

    (Σ_i U_ip X_iq X_it) · (Σ_j V_jp Y_jq Y_jt).

This is a literal expansion of the diamond edge sum on that block. Enumerate each of the two oriented blocks and sum across all tree nodes; the diagonal A_ii vanishes. Per node this costs O(s q'^3) with q'=r polylog n. This variant can be useful if factors alone are supplied without an edge list. In the actual adjacency input model, instead scan every undirected edge once. Its endpoints belong to a unique sibling cut at their least common ancestor; get the A² entry by one rank-q' factor dot product there, square, and multiply by two to cover both oriented entries. A_ij=1 on each scanned edge (or 2^b in the binary-scale variant). This costs Õ(mr) ring operations. Along with the hierarchy products this is Õ(mr+nr²) per prime and yields the stated raw bound, with exact factor construction included. Using only the binary-scale ring instead gives the independently useful Õ(mr²+nr³) bit variant.

## Comparisons and replay

Alon–Yuster–Zwick Theorem 6.1 (https://www.tau.ac.il/~nogaa/PDFS/ayz4.pdf) gives O(n^ω) arithmetic for exact simple C6 and already uses repeated-walk corrections. Chang and Fu, *The Number of 6-Cycles in a Graph*, Bulletin of the ICA 39 (2003), 27–30, is an explicit prior adjacency-power count (see [Cash’s primary comparison](https://www.sciencedirect.com/science/article/abs/pii/S0096300306007971)). HODLR multiplication is prior (https://sma.epfl.ch/~anchpcommon/publications/cime.pdf). The contribution claimed here is the exact graph-specific cubic-rank observable list and contraction with factor acquisition from ordinary lists, finite-ring bit model, and no hidden global rational denominator. The bounded-degeneracy exact comparator (https://doi.org/10.4230/LIPIcs.ICALP.2025.124, Theorem 1.2) does not assume small sibling rank, and vice versa; no claim to a new unrestricted record, global priority or Lean verification.

The same dense and medium growing-rank families from the rational-cut packet illustrate the revised exponent: the component matrix [[J,F],[F^T,0]] with q bulk and j special vertices per shore has rank exactly 2j+1 when F's rows include zero and every unit j-vector (take an identity minor on those rows/columns to see independence). Internal matchings force high global rank. Distinct strips can realize both large occupied type counts and any j between log₂q+O(1) and a fixed fraction of q. For medium m≈n^1.5 and r≈n^ε with 1/10<ε<1/4, the new rate Õ(n^(1.5+ε)) is strictly below the old explicit contraction term n^(1+6ε); e.g. ε=1/7 yields 23/14 versus 13/7. Applying the general dense algorithm even componentwise on this fixture yields only its published n^((1+w)/2) rate when instantiated at an available matrix exponent w≈2.372. This compares certified upper exponents, not a lower bound or a statement about the unknown true ω. This comparison isolates the old contraction term, not a lower bound on any other algorithm or an assertion about the old opaque polynomial factor-discovery bound. For every polylogarithmic rank both variants stay near input-linear.

Replay with Python 3.10+, via python3 -B replay.py and python3 -I adjugate.py. The latter checks 350 fraction-free adjugate extensions. The former independently verifies true simple C6 counts, every entry of all four represented powers plus input adjacency, literal hom counts for each quotient on a sample, the two diamond contractions, an independent small-prime CRT route, and cases where binary scale b>0. It checks semantics rather than timing guarantees, and the imported recovery.py is the compact rational oracle (the proof’s fast adjugate update and batch prime filter are not claimed implemented in that oracle).
