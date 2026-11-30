# A sparse-mask obstruction to independent thin-product tiling

This is an accounting theorem for a defined black-box strategy, not a circuit or RAM lower bound. Primary benchmarks:
- [Alman–Vassilevska Williams, arXiv:2610.06783](https://arxiv.org/html/2610.06783), Theorem 1, Theorem 25 and Corollary 26.
- [Majdoddin, arXiv:2610.17420](https://arxiv.org/html/2610.17420), Sections 1.1 and 9, extends the N^epsilon thin range to epsilon < ln(4)/(5 ln(5)), approximately .17227, using a five-term partial-product identity. In particular the data-structure instance at D <= N^(1/18) gives preprocessing O(N²/D^.092) and query time O(D^.403).
- [Uznański, arXiv:2610.10494v2](https://arxiv.org/abs/2610.10494v2), rectangular upper bound over characteristic zero.

## Explicit sparse masks

Let q be prime and h=q². Take all points (x,y) over F_q as row indices and all nonvertical lines (a,c), representing y=ax+c, as column indices. Want exactly incident pairs. There are h indices on each shore and t=q³=h^1.5 pairs; every point and line has degree q. Two distinct lines have at most one common point; equivalently, two distinct points lie on at most one common line. Thus the bipartite incidence graph has no 4-cycle.

For any U,V on the shores of sizes at most R, let e=e(U,V). If V is nonempty, every unordered pair in U contributes to at most one common neighbor in V. Therefore sum_{v∈V} binom(d_U(v),2) <= binom(|U|,2). Cauchy–Schwarz gives e²/|V| - e <= |U|(|U|-1). Hence e² <= R e + R³, implying e<=R+R^(3/2)<=2R^(3/2) for R>=1. Empty sets trivially obey the same bound.

## Oracle-tiling model and theorem

For X of shape h×b and Y of shape b×h, a demanded monomial is X_{u,k}Y_{k,v} for wanted (u,v) and an inner index k. There are tb such monomials. A direct-orientation thin tile selects arbitrary outer subsets U,V of size at most R and arbitrary inner subset K of size D. It invokes a thin wanted-entry algorithm zero-padding to R×D×R; D<=R^delta; it can request any qualifying subset of W∩(U×V). Give the call its advertised charge R²/D^gamma, ignoring extra per-query, input, output and assembly costs. Consider any such cover of the requested triples, allowing overlapping tiles, arbitrary numerical weights, unequal outer subset sizes, pair subsets in each call, and fallback products of single monomials charged one apiece. Costs are added across calls; the model does not permit sharing preprocessing between calls, packing disjoint blocks into encodings, changing the contraction orientation, globally mixing variables, or using rectangular or alternate routines.

**Theorem.** If delta(1+gamma)<=1/2, the total advertised charge for any cover on the explicit masks is Ω(tb). In particular shape tiling cannot itself supply a better worst-case bound than the direct dot products on these masks.

Indeed a call accounts for at most 2R^(3/2)D demanded monomials. That is at most 2R²/D^gamma because D^(1+gamma)<=R^(1/2). A single direct monomial also covers at most its charge. Summing even an overlapping cover gives the bound. The result is about advertised call charges, not the time a faster implementation might actually take on these calls.

The published threshold of N²/sqrt(D) returned entries already bounds gamma<=1/2 for any advertised total-time guarantee at that threshold, on explicit outputs and fixed comparable power-shaped D. Independently, the concrete reported exponents are much smaller. Even the permissive values delta=.173, gamma=.5 give delta(1+gamma)=.2595<.5. The output cap is not needed for our coverage theorem; enforcing it only makes tiles smaller. The argument applies to numeric charges on the bounded-integer problem, but makes no claim to transfer characteristic-zero field-operation bounds to bit complexity.

For every fixed b=h^beta, beta>=1, the advertised volume obstacle is Ω(h^(beta+1.5)). In the characteristic-zero arithmetic model the known full rectangular product bound is h^(beta+1+1/(4 beta)+epsilon), strictly smaller. This comparison says why directly substituting independent thin calls is not a useful exponent proof even when the mask is polynomially sparse; it is not a new faster matrix multiplication algorithm.

What remains open here: whether one can combine symbolic information across tiles (rather than summing their independent charges), or build a tensor encoding for the sparse incidence mask in the long-middle regime. Using straightforward thin tiling with different cutoffs, or merely noting the output mask is sparse, does not address that gap.

## Reproduce finite checks

python3 verify.py checks all outer subset pairs for q=2 and 20,000 seeded pairs each for q=3,5,7, checks no C4 independently, confirms exact degrees/cardinalities, and checks the comparison against the loose exponent budget. The displayed theorem is a proof, not an empirical extrapolation.
