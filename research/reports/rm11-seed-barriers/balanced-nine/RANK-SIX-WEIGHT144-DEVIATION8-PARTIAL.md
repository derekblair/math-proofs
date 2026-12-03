# Rank-six weight 144, deviation eight: partial exclusions

This is a partial, solver-free attack on the balanced nine-variable
nonlinearity-242 problem (arXiv:2610.17897, Open Problem 1). It does
not exclude every deviation-eight branch, does not settle the
weight-144 profile, and is not checked in Lean.

Let the spatial error from the elliptic rank-six sign be supported on
`8-w` points: `8-2w` deletions and `w` flips. Let `r` denote
affine dimension of that support, `m` the number of low Walsh
entries, and `Omega = {a : Y(a)+8 is nonzero mod 3}`, where `Y`
is the normalized root mean. The preceding weight-144 reductions
give `16 <= m <= 40` and `4 | m`, with U defect budget `84-2m`
and at least two singular zeros. The three non-origin V rows
have combined weight `112-m/2-2w`: total V weight is
`172-(8+m)/2`, and the origin row has `64-(8-2w)` occupied
entries. The rows are ternary on the 64-point space.

## Replay and scope

Run `python3 rank-six-144-t8-partial.py` in this directory. The runner
builds the three new C++ files and the existing exact affine color
compressor. For zero or one flip it recomputes the complete
necessary scalar census for dimensions 3 through 6; there are
too many support points for a smaller dimension. It then excludes:

- Zero flips, dimension 3, (|Omega|=32), (m=32,36);
- zero flips, dimension 4, (|Omega|=20), (m=20,24);
- zero flips, dimension 4, remaining cases (m, |Omega|) = (28, 20), (32, 32);
- zero flips, dimension 5, both surviving scalar cases:
  ((m,|Omega|)=(28,26),(32,32));
- one flip, the only surviving scalar case:
  (r=4,(m,|Omega|)=(28,28)).

The first four rows of the census exclusions use a 32-sector
hyperplane of mean (-8). The others use exact signed row
enumeration and a triple join. The runner intentionally does not
classify the zero-flip dimension-3 flat or w >= 2. For the
dimension-four 28-low case, the signed atlas has 327,424 distinct
magnitude rows in 14,144 exterior-mask classes. The join checks
1,579,008 weight-and-mask compatible triples and finds none
meeting all remaining sector costs.

## Scalar census

An affine support basis can be sent to (0,e_1,...,e_r).
The shape compressor enumerates all choices of the other points
and identifies supports only by an explicitly checked affine
bijection; all input signs are zero. When using one representative,
every possible flip marking is still checked.

The elliptic quadratic is handled by enumerating every alternating
Gram matrix on the (r)-space that has a nonsingular completion in
dimension six. Any two such completions are equivalent by a polar
isometry fixing the ordered restricted basis: maps on the restricted
subspace preserving the polar form extend by Witt extension in
a nonsingular alternating space. Equivalently, the basis plus its
restricted Gram matrix labels an orbit of the ambient symplectic
group. The quadratic with this polarization is the zero-diagonal
quadratic plus a linear form. To see why the latter cancels in
(Y), write (q_v(x)=q_0(x)+B(v,x)). Its Gauss sign is
(s_0(-1)^{q_0(v)}); shifting the dual root label by (B(v, ·))
cancels the extra character on the error's coefficients, and the
Gauss sign times the dual phase becomes (s_0(-1)^{q_0(B^{-1}a)})
in that shifted convention. Thus the scalar pass uses
$$
Y(a)=-8+s_0(-1)^{q_0(B^{-1}a)}
      \sum_{x\in S} (1+\mathbf{1}_{\mathrm{flip}}(x))(-1)^{q_0(x)+a(x)}.
$$
The elliptic U active mask is a translate of the same dual quadratic,
complemented if (s_0=+1). All 64 translates are allowed as a
safe relaxation, as are all deletion-row signs up to common sign.
The integer dynamic program joins all four-entry local menus
by (m), defect budget, and the singular zero lower bound.
No assumed shared cap on U and V has been used.

## Exterior obstruction and exact join

The mean (-8) local sorted absolute V menus are ((6,6,6))
at surplus zero, ((2,2,6)) at surplus two, and ((2,2,2))
at surplus three. On an all-(-8) hyperplane each row needs
at least two magnitude-two positions. The restriction is the Walsh
spectrum of a spatial sum or difference of two ternary values,
bounded in ([-2,2]). Zero magnitude-two positions would force
this spatial vector to vanish modulo three and hence to be
identically zero. With one magnitude-two position, modulation
and global sign make the vector congruent to 1 modulo 3 everywhere,
so its entries are (1,-2). Parseval gives squared norm 35 and
exactly one (-2), yielding magnitude 29 at that position instead
of 2. Therefore a pure exterior hyperplane needs at least six
surplus across the three rows.

In the exact join, let (A,B,C) be the mean-(-8) positions
of magnitude two in the three rows. All local menus on those
positions hold exactly iff
$$
A\mathbin\triangle B\subseteq C\subseteq A\cup B.
$$
The pure-sector surplus is exactly (|A|+|B|+|C|).
The signed row generator exhausts ternary spectra for each possible
set of exterior tags (each such sector costs at least two low
entries), and retains only integral even Parseval weights.
The join indexes those rows by the two-magnitude bit mask, enumerates
the third mask from subsets of the intersection of A and B, checks weight, and uses
the complete local menu cost bitsets on the other sectors.
This is an exact necessary-condition test; the independent U
and V row relaxations need not describe realizable candidates.

## Higher flip counts and the 36-low flat

The expanded runner **rank-six-144-t8-closure.py** extends the same
census to two, three, and four flips. Three flips leave no scalar
case. Four flips leave one tight rank-three, 40-low mean profile;
its 513 distinct magnitude rows do not form a triple with the
required weight and local menus. Two flips leave rank three, 24
active sectors, and 24, 28 or 32 lows. The first two counts have
a pure exterior hyperplane with insufficient surplus. The 32-low
case has one mean orbit and 315,584 distinct magnitude rows in
7,616 exterior-mask classes. None of these classes contains a
triple with the required weight and outside tag incidences.
The result was also checked from an independent scalar census
with ambient polar frame representatives.

Thus the only branch left by this runner is the zero-flip
eight-deletion affine 3-flat with eight active sectors. In that
flat, the [previous 28-low exclusion](RANK-SIX-WEIGHT128-DEVIATION8-RANK3.md)
applies without regard to the U row or to the residue weight:
it uses only the same 0 and -8 V mean pattern and the bound
m <= 28. The [36-low flat](RANK-SIX-WEIGHT144-DEVIATION8-FLAT36.md)
is excluded by the separate placement replay. The 32-low flat
is not included in those replays. These are exact finite checks
plus written reductions, not Lean certificates.

**Follow-up:** The [32-low flat parity replay](RANK-SIX-WEIGHT144-DEVIATION8-FLAT32.md)
closes the last branch. Together, these reports exclude deviation
eight within the rank-six weight-144 profile. Larger deviations
and the full balanced nine-variable problem remain open.
