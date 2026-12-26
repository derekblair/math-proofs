# Two affine orbits remain for the rank-two sixteen-defect spectrum

The anisotropic rank-two profile of the balanced nine-variable
nonlinearity-242 problem now leaves only ((t,m,d)=(0,16,140)).
This note reduces its sixteen signed ternary defects to **two**
explicit affine/sign-character orbits. These are candidates for the
defects, not balanced nine-variable functions. Finding or excluding
the complementary signed table (u) remains necessary.

## A small integer Walsh spectrum

Let (L) be the active spatial two-plane and (e) the fixed term
(-epsilon) on (L), zero elsewhere, in the ternary inverse of
the half-difference (v). At (t=0), (v=e) on (L).
Thus (h=v-e) vanishes on (L) and is the centered integer
lift of (Hdeltamod3), where (delta) is the sixteen-term
signed defect array in the previous reduction. In particular
(|operatorname{supp}h|=136). The Walsh transform of (e) is
(-2(-1)^Q) over the integers. It follows that
[
 Hh=(-1)^Q(Y+2),qquad Yin{-14,-6,2,10}.
]
Every magnitude of (Hh) is 4 or 12, with no zeros, and
(Hh=4delta) on the defect support. In addition,
(Hhequiv4pmod8) pointwise: on the two sectors
(Hvequiv2(-1)^Qpmod8), and (Hh=Hv+2(-1)^Q).

If the defect support lies on a proper affine subspace, every
translation by a vector perpendicular to its direction acts on
the ternary inverse by multiplication by a fixed sign. Its
centered integer lift (h) has the same action over the
integers. Hence (Hh) vanishes outside that affine subspace,
a contradiction. The defect support has full affine rank eight.

We also need that the xor of its sixteen frequency points
is zero. Let (r=(Hh-4)/8), pointwise integral. Its integer
multilinear coefficients are integral by Möbius inversion,
and the coefficient of degree (jge3) is divisible by
(2^{j-3}). Reducing (r) modulo four, write it as a sum
of Boolean monomials of degree at most three with coefficients
zero or one, plus twice monomials of degree at most four.
The low bit has degree at most three, and the high bit has
degree at most six by the pairwise carry formula. Since
(Hh/4=1+2r) takes the values (-3,-1,1,3), its
magnitude-one indicator is one plus those two bits, over
(mathbb F_2). This is the indicator of the defect support;
it has degree at most six and is orthogonal to all degree-one
monomials in dimension eight. In particular its first
moments vanish.

All integer coefficients of (Hdelta) consequently have
a single residue modulo four: the change from the coefficient
at zero is (-2sum_{langle a,xangle=1}delta(x)),
divisible by four because the support xor is zero.
If this residue were two, each of the 120 coefficients
vanishing modulo three would have magnitude at least six;
their squared sum (120cdot36>4096) contradicts Parseval.
So (4mid Hdelta).

On the 136 nonzero ternary entries, let (n_4,n_8,n_{16})
be the magnitude counts of the integer transform. The
centered lift agrees with the raw sign at magnitude 4 or 16
and reverses it at magnitude 8. By symmetry of the Walsh
matrix,
[
 4n_4-8n_8+16n_{16}=langle h,Hdeltaangle
                    =langle Hh,deltaangle=64.
]
Thus (n_8-n_{16}=40). Substituting in the integer
Parseval energy gives
(4096=4096+288n_{16}+144n_{12}), where (n_{12})
counts the magnitude-twelve entries outside the ternary support.
Consequently the integer Walsh magnitude distribution of
(delta) is exactly
[
0:120,qquad 4:96,qquad 8:40.
]

## Exhaustive normalization and orbit reduction

Choose an affine basis of the sixteen points. Normalize that
basis to (0,e_1,ldots,e_8), and make all nine signs positive
by an affine sign character. The remaining seven signs have
either four or six negatives: the value of (Hdelta) at
zero is (16-2n_-), divisible by four and of magnitude at
most eight, with (n_-le7). Reorder the seven extra points
so that the negative signs occur first.

Write the extra points as columns of an (8	imes7) binary
matrix. Each row has odd parity by the support xor condition.
Take the lexicographically least sequence of row integers in
the orbit under row permutations and permutations of the
same-sign extra columns. Its rows are sorted; when adjacent
same-sign columns have tied prefixes, the higher-bit column
cannot have the greater next bit. Both pruning rules follow
by swapping the two offending rows or columns and inspecting
the first changed row. They need not identify a unique
representative to give exhaustive coverage.

When a row is assigned, every frequency with later coordinates
zero already has a determined integer Walsh value. Its value
is 16 minus twice the number of contributions of sign (-1),
counting basis and extra terms. Test the magnitude cap and
prefix counts against the three quotas. At a complete matrix,
require binary moments of (operatorname{supp}(Hdeltamod3))
through degree two to vanish. Then center the ternary
coefficients, transform this centered lift again, and check
the exact low sign and all the high magnitudes of (Hh).
Discard any repeated support point. The resulting 1,011
normalized candidates satisfy all these necessary conditions.

To compare candidates, form the **signed binary affine dependency
code**: a codeword selects a subset of the sixteen points of even
cardinality and xor zero, and its sign bit is the xor of the
selected frequency signs. A coordinate permutation identifies
two such signed codes exactly when it extends to an affine
map of the points and a residual affine sign character.
Indeed, equality of the relation kernel extends the coordinate
map to the span of the homogenized vectors ((1,x)). Equality
of the sign on that kernel says the sign difference is a
functional on this span. Both implications are reversible.
The orbit replay finds and explicitly verifies a permutation
for every one of the 1,011 candidates. They are partitioned
into these two classes:

| Representatives (eight sorted row integers) | Negative extra columns | Candidates | Weight-four dependencies |
|---|---:|---:|---:|
| 19, 21, 25, 35, 37, 41, 67, 69 | first four | 836 | 8 |
| 19, 37, 56, 62, 73, 84, 94, 103 | first four | 175 | 0 |

The different numbers of weight-four dependencies prove that
the two classes are inequivalent. In the spatial domain the
plane (L) must map to an affine two-plane on which the
centered ternary inverse vanishes. The two representatives
have 32,946 and 32,850 such planes, respectively, before
taking account of their stabilizers.

### Replay
```sh
g++ -std=c++20 -O3 radical-sixteen-fullrank.cpp -o /tmp/radical16
/tmp/radical16 >/tmp/radical16-candidates
python3 radical-sixteen-orbits.py /tmp/radical16-candidates
```

This is an exact finite necessary-condition reduction. It is not
a completed exclusion of rank two or a Lean proof.
