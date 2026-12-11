# Binary dimension lower bound for robust information retrieval

December 8, 2026. This concerns the abstract model in [Mazor–Pass, ECCC TR26-347, Definition 7](https://eccc.weizmann.ac.il/report/2026/347/download/). It applies the classical index-coding independence bound, a special case of the [maximum acyclic induced subgraph bound](https://research.ibm.com/publications/index-coding-with-side-information). A targeted December 8 search found the established index-coding bound but not this exact parameter consequence for the specified RIR definition. No priority claim.

## Exact finite lower bound

There are L database bit positions, each assigned a binary address of length u. Different positions may share an address. A fixed b-bit public hint and the values at addresses of distance at least (1−δ)u from position i must determine bit i, for all binary databases. No linearity of hint or decoder is assumed.

Let r=ceil((1−δ)u/2)−1, and let V be the volume of the radius-r Hamming ball in the u-cube. A uniform center's ball contains L V/2^u positions on average, counting multiplicity. Choose a center containing at least the ceiling of this expectation; call its set of positions F. The triangle inequality gives distance at most 2r<(1−δ)u between any two positions in F. Fix every database bit outside F to zero. Each decoder for a position in F now gets the same local information for all assignments on F. Distinct assignments on F must have distinct hints, because otherwise one decoder would output the same answer on two different desired bits. The exact bound is

    b ≥ |F| ≥ ceil(L V/2^u).

The strict choice of radius excludes even addresses at the threshold. Multiplicities and unequal address loads cause no problem for the averaging.

## The needed lower-tail scale

For 0<δ≤1/4, with B uniform-binomial on u fair bits, there are absolute constants c>0 and C such that Pr(B≤r)≥c exp(-C δ²u). Here is an elementary proof with C=2 and a small universal c. For u≥64, Chebyshev gives central mass ≥3/4 on the interval |B−u/2|<√u; there are at most 3√u integers there. Hence a mode m=floor(u/2) has atom probability ≥1/(4√u). At m−s with s≤u/4, the atom divided by that of m is

    ∏_{i=0}^{s−1} (m−i)/(u−m+i+1) ≥ exp(-4s(s+1)/u).

Indeed m−i≥u/4 and the difference of denominator and numerator is at most 2(i+1), so each log ratio is at least −8(i+1)/u. Take the floor(√u/8)+1 integers ending at r. They are nonnegative, at most m, and each has s+1≤δu/2+3√u/8 and s≤u/4. Thus each atom is at least (1/(4√u)) exp(−2δ²u−2); summing the at least √u/8 terms gives the lower bound. For 1≤u<64, r≥0 and the distribution gives at least 2^-63, so c=2^-64 works for all u.

If b≤δL, the finite bound now forces u=Ω(δ⁻² ln(1/δ)) as δ tends to zero. Theorem 8 of the source has this order in its explicit binary dimension, so the dimension order cannot improve under that advice budget by substituting a different binary address map or nonlinear exact hints.

The original full-family GIR packing enumerates g^(2u) ordered address pairs. If it is to enumerate polynomially many pairs and g≥δ^-a for a fixed a>0, then δ⁻² ln²(1/δ)=O(ln N); in particular δ=Ω(ln ln N/√ln N) in the vanishing-δ regime. This limits the parameters of that explicit full-family template, not the time complexity of general counting or alternative retrieval methods. It does not validate the source's counting theorem.

## Optional bounded-error extension

Suppose a uniform random database is decoded with probability of error ≤e<1/2 for each bit, possibly using public randomness R independent of the database. Giving all outside bits to all decoders for F can only help. Condition on those bits and R. The input bits on F retain entropy |F|; the binary Fano bound, with the average error for each bit, gives H(D_F | hint,D_outside,R) ≤ |F| h₂(e) by subadditivity. The conditional mutual information is at most b, so b≥(1−h₂(e))|F|. Private decoder coins can be replaced by a minimum-error conditional decision. Consequently the binary-dimension order also holds for fixed e<1/2 and b≤δL. This is a coding converse only.

## Exact controls

Run `node research/dossiers/binary-rir-dimension-converse/check.cjs` from the repository root. Literal small-cube author controls check center averaging, ball volumes and the strict no-side-information condition on 480 mapped instances; 95,100 centers and 64,235 within-ball pairs checked. They are not a GIR execution. Independent review and Lean are not claimed.
