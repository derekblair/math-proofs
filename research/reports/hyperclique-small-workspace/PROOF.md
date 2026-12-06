# Beating brute force for 4-hypercliques at every positive space exponent

**Written algorithmic bound, not Lean-verified or independently reviewed; no priority claim or runtime benchmark.** For every fixed 0<ε≤1, given read-only random access to the membership predicate of a 3-uniform n-vertex hypergraph, there is a deterministic exact count of its 4-hypercliques in O(n^(4−ε/5000)) time and O(n^ε) workspace. The same model allows a 4-partite input with an independent predicate for each of the four triples of role classes. This does **not** reach polylogarithmic workspace or improve the best unconstrained-time hyperclique algorithms. It gives a positive exponent saving at an arbitrarily small prescribed positive workspace exponent.

As a consequence, for each fixed 0<σ≤1/4, explicitly listed unweighted Max-3-SAT on N variables has an exact deterministic O*(2^((1−σ/5000)N)) time, O*(2^(σN)) workspace algorithm. The asterisk suppresses polynomial input factors (for polynomial input size, there is enough constant slack to absorb them into these exponents). In particular the result is not a polynomial-space Max-3-SAT claim.

## Use only an initial part of Fischer's signed recursion

We use the exact identity in [Fischer, The Hyperclique Hypothesis is False, Lemma 3.2](https://arxiv.org/html/2611.03880#S3.SS2). Its auxiliary polynomial T_3 sums traces of four cyclic factors over four external coordinates; in one common ordering the factors have shapes a×c, c×b, b×c, c×a. Root values are scalars (a=b=c=1) and there are n choices for each of the four outer coordinates. Pad n to a power of the fixed integer q=2^48 by isolated dummy labels; this is at most a constant factor.

A step selecting one outer pair shrinks each of its two domains by q. There are q main children multiplying a (or b, for the alternating pair) by q, and binom(q,2) correction children multiplying c by 2. The sum of child polynomials is exactly the parent. The pivotal storage fact is that **each child array entry is one parent array entry with a possible sign change**, not a linear combination. Do not materialize any child array. For a leaf query, trace its indices back along the stored recursion path, using the digit and shape rules of the identity, and query a single original input entry. Store the path and shape bookkeeping with O(log² n) bits and take at most polylogarithmic time. A depth-first traversal can discard the leaf's workspace before the next leaf; a single signed global accumulator suffices because the recursion only sums.

If n=q^m take depth D=2 floor(ε m/8), alternating the two shrunk pairs. Thus all four outer coordinate ranges at the leaves have common length L=n/q^(D/2), and all internal matrix dimensions satisfy a,b≤q^(D/2), c≤2^D≤q^(D/2). Put B=q^(D/2). Then L is an integer multiple of B and B≤n^(ε/8). Small bounded depth has only a dimension-dependent effect on constants, handled by direct enumeration.

## A tiled base case that never keeps the full contraction

Tile each of the four outer coordinates into blocks of B. A leaf tile can contain the four outer coordinates and the two output matrix indices of one paired contraction, so a constant number of arrays of at most B^6 elements suffices. For an AB/CD pairing, fix x,y inside a tile and stack the A matrices over z and the B matrices across w; compute all A_xyz B_xyw values in that part of the tile via a (Ba)×c times c×(Bb) product. Its output is stored indexed by z,w and the two output indices. Then perform the complementary CD products for fixed z,w, stacking x and y, and take the entrywise trace contraction on that tile. Finally discard the two arrays and move to the next external tile. This is the same algebra as Fischer's full base case, with both mutually transverse pairings formed on the same local tile so they can be dotted without materializing an entire outer product.

Splitting into square blocks of side c gives O((Ba)(Bb)c^(2/5)) operations per such product, because ω<12/5 by [Williams–Xu–Xu–Zhou](https://arxiv.org/abs/2307.07970), and Ba,Bb≥B≥c. Padding to the next c-multiple costs at most a constant factor. The complementary products have symmetric cost. Sum over all x,y in each tile and over all tiles to get soft-O(L⁴ ab c^(2/5)). Filling arrays and taking the trace dot each fit the same bound.

For the BC/DA pairing instead, the two output indices have size c, and the summed inner coordinates have size b and a respectively. Fix the appropriate shared outer pair for each product and tile the complementary pair in exactly the same way. This costs soft-O(L⁴ c²(a^(2/5)+b^(2/5)))≤soft-O(L⁴ c²(ab)^(2/5)). All output tiles still use at most B^6 elements. Choose the smaller displayed cost bound. A weighted geometric mean with weight 8/11 on the first product gives exponent 46/55 on both ab and c, hence the simpler upper
```
soft-O(L⁴ (abc)^(7/8)).
```
The branch comparison may be made by raising the positive bounds without their constant factors to fifth powers; there is no floating-point dependence.

A fixed exact rational bilinear recursion with exponent below 12/5 can evaluate each square block in O(B²) ring elements by evaluating recursive subcalls sequentially. Use a fixed prime avoiding its constant base coefficients' denominators and a modulus power large enough for centered recovery of the final integer count. Each element then takes O(log n) bits. An upper bound n^C for the signed sum or output follows from the fixed constant q, D=O(log n), and a,b,c≤n; in fact only the final answer needs unique recovery because all computations are valid modular identities. Polylogarithmic factors include on-demand input regeneration. Total workspace at any instant is soft-O(B^6)≤soft-O(n^(3ε/4))=O(n^ε). This permits n^ε ordinary workspace; it does not hide a full matrix in read-only or catalytic storage.

## Sum leaf potentials

Use Φ=(abc)^(7/8). At each recursion step the sum of child Φ's is (q·q^(7/8)+binom(q,2)·2^(7/8))Φ, i.e. q²ρΦ with
```
ρ=q^(-1/8)+(1−1/q)2^(-1/8).
```
Thus ∑leaf Φ=(q²ρ)^D. Since L⁴=n⁴/q^(2D), the total time is soft-O(n⁴ρ^D), including traversal overhead. The estimates below are exact small integer comparisons:
```js
if (2n*23n**8n <= 25n**8n) throw Error("2^-1/8 upper");
if ((23n*64n+25n)*16n >= 15n*25n*64n) throw Error("rho upper");
if (2n*15n**12n >= 16n**12n) throw Error("rho exponential bound");
```
They give ρ<23/25+1/64<15/16<2^(−1/12). Since D≥ε m/4−2 and q=2^48, this gives raw exponent saving ε/2304. The stated ε/5000 leaves slack for all the polylogarithmic factors. For a simple uncolored hypergraph, take four identical role domains and put a zero on any forbidden repeated-label triple; the count is 4! times the ordinary hyperclique count. For distinct roles in a partite input no division is required.

## Exact Max-3-SAT with small exponential workspace

Split the Boolean variables into four near-equal blocks. Any clause touches at most three blocks; assign it to one deterministic triple containing all its blocks, filling unused positions arbitrarily. Each of the four block triples can compute its own satisfaction count on the three local assignments. Enumerate the four target integer counts (a polynomial number in the explicit clause count), and for a fixed vector give each triple the implicit 0/1 hyperedge predicate that its local total matches the target. Optimum objective is the largest sum of a feasible vector, and bit fixing recovers an attaining assignment using polynomially many additional calls. The implicit domains have size n≤2^(N/4+1); a membership query reads only the input and its three local words. With ε=4σ the hyperclique time exponent yields 1−σ/5000 and ordinary workspace exponent σ after polynomial factors. For polynomial-size inputs the strict slack before both final exponents absorbs those factors. Counting optimum assignments uses the exact counts for all maximizing vectors and polynomial additional space.

The result does not claim to settle the logspace question posed by [Ameli, Mohrin and Nederlof §4](https://arxiv.org/html/2611.24750v1#S4). A fixed positive ε is essential to this analysis.

## A polylogarithmic-workspace corollary

To keep only polylogarithmic workspace, fix any desired logarithmic saving C>0 and use D=2 floor(A log₂ log₂ n) for a sufficiently large constant A depending on C, rather than D proportional to log n. For sufficiently large n, D is even and at most m, so the same tiled argument is valid. Then B=q^(D/2) is a fixed power of log n, and the saving factor rho^D≤2^(−D/12) is O((log n)^(−A/6)). The polynomial-in-log(n) overhead from array access, loop counters and fixed-base matrix recursion has fixed degree independent of A, since D≤log_q n and all entries have O(log n) bits. Choose A large enough to absorb that overhead and save (log n)^C. This yields exact 4-hyperclique counting in O(n^4/(log n)^C) time and (log n)^{O_C(1)} workspace. In the implicit Max-3-SAT construction on polynomial-size inputs the same choice, with A enlarged to absorb the polynomial local-query overhead, gives O(2^N/N^C) time and polynomial workspace. These are logarithmic or polynomial-factor speedups, **not** constant exponent improvements in these tighter space models.

The [finite signed replay](check-tiled-traces.mjs) independently evaluates both paired tile formulas and both kinds of recursion children against literal traces. It does not implement the asymptotically fast matrix multiplication or measure its time or space.
