# Weighted parity trellis for the SCCs of a matching support

This supplements PROOF.md. It is a structural improvement for the
all-colors rainbow residual oracle, not a better worst-case exponential
base for every near-factorization. It computes exactly the same weighted
signed target coefficient, using independently sampled private weights
if the coefficient is used as a one-sided detector.

## Exact decomposition

Find an ordinary perfect matching M0 and discard matrix entries that
cannot appear in any perfect matching using the contracted SCC criterion
in PROOF.md. If no ordinary matching exists, reject. Group the remaining
rows by those components and group columns by their M0 partners. The
matrix is block diagonal. Use the same order of row and partner labels
inside the blocks. The block determinant product differs from the
original determinant by sign(M0); permutations used to group the pairs
contribute a squared sign, hence no further factor.

For block i let a_i be the parity mask of one local matching and let L_i
be the exact difference space from PROOF.md, of dimension r_i. These
vectors remain in the full ambient original color space. The local
signed weighted coefficients, classified by parity toggle x in L_i,
are denoted f_i(x). Compute the complete array with 2^r_i signed
determinant evaluations on that block and a fast Walsh inverse. The
evaluation and inverse are permitted by the same injective choice
of pivot coordinates on L_i; they use signs on original colors, not a
new color hash. The local parity keyed by x is a_i+x. The required
global toggle is g=t+sum_i a_i. Thus the original coefficient is
sign(M0) times the XOR convolution of the local arrays at g.

For a fixed block order, define A_i=L_1+...+L_i and B_i=L_(i+1)+...+L_b.
A live partial toggle x at boundary i must be in the intersection
A_i intersect (g+B_i). When the initial affine membership test passes,
this is one computable coset of A_i intersect B_i. Let w_i be the
dimension of that intersection. Gaussian elimination on basis columns
for A_i and B_i with source labels gives both an offset and an
intersection basis. Run the usual additive-state dynamic program,
tracking the weighted signed sum and storing only the at most 2^w_i
legal states. Zero signed weights can be dropped. For each transition,
either enumerate the previous state and local toggle, or enumerate the
pair of previous/next states and look up the local toggle by XOR; choose
the smaller bound. The initial boundary state is 0 and the last is g.
This gives, suppressing polynomials,

    time  Σ_i (2^r_i + min(2^(w_(i−1)+r_i), 2^(w_(i−1)+w_i)))
    space O*(2^(max_i max(r_i,w_i))).

The procedure compares to the smaller of this bound and the single
O*(2^r) affine oracle. No optimum ordering algorithm is claimed.
The ordinary state construction is closely related to standard
linear-code trellises ([Forney, Dimension/Length Profiles and Trellis
Complexity of Linear Block Codes](https://doi.org/10.1109/18.340452)).
The specialization here is to SCCs in the matching support and the
coupling of their exact determinant parity distributions. No priority
claim is made.

## Deterministic low-rank SCC regime

If each r_i≤1, no determinant or randomness is needed for decision
or witness recovery. The rank-one result of PROOF.md means the local
attained toggles fill L_i. If g is in their sum, use elimination to
write it as a sum of local toggle choices, then recover each local
match by the deterministic cycle flip for rank one, or keep the
local reference. Reassemble original columns by the recorded M0
partner mapping. This is polynomial and works even when the L_i
overlap. If g is outside the sum, reject. Rank-two counterexample in
PROOF.md shows why a general whole-block span test does not suffice.
More generally for detection one may quotient the toggles of all
hard blocks by the sum of the rank-zero/one spaces: every vector in
that sum is attainable by independent easy blocks. This last quotient
observation concerns existence and witness completion, not preservation
of the full weighted coefficient.

## Concrete separation and replay

For odd q let n=5q. Take the cyclic near-one-factorization on survivors
Z_n with c(u,v)=(u+v)/2 mod n. This is an actual one-factorization
after appending the deleted vertex and pairing it to the missing
vertex of each color. Restrict edges to within the q cosets of the
subgroup of order 5. In each coset indexed by 0..4, keep edges
01,02,03,13,14,24. The color supports of the blocks are disjoint
cosets (the average of two same-coset vertices lies in that coset).
The local ordinary assignment parities are exactly {28,31} in that
coset's natural color labels, with both achieved. Thus the global
rank is q=n/5, but all local ranks are one and all widths are zero.
The single affine oracle, if run as written, evaluates 2^q determinants;
the trellis evaluates 2q, and the all-low-rank witness procedure uses
none. This is a separation between these algorithms on this family,
not a general lower bound. The family is deliberately decomposable.

The single-SCC complete graph still presents the full affine-rank
obstruction in PROOF.md, so no improvement except polynomial factors
to worst-case O*(4^m) for n=2m−1 is shown. Simple random two-block
splitting also did not yield a bound: a cover survives a balanced
vertex partition only if chosen cycles stay within blocks. A
Hamilton cycle survives no nontrivial such partition, so failure probability
cannot be bounded below for arbitrary allowed inputs. This rules out
that partition argument, not all partition-based sieves.

Run sh replay-trellis.sh. The reference compares signed weighted
coefficients against both the complete uncompressed Walsh sieve and
literal permutation enumeration for 660 random controls, including
53 with nonzero widths, plus a separate explicit overlap fixture.
The deterministic solver has independent witness controls on 73
low-rank random cases and the explicit overlap fixture. The proper
cyclic separation is checked at n=5,15,25,35,45. These finite controls
are not a proof of asymptotic speed or an end-to-end Lean result.
