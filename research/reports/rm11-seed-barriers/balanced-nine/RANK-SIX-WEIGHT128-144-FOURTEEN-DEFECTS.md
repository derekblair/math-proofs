# Both remaining rank-six residues need at least sixteen lows

This strengthens the [low-defect bound](RANK-SIX-WEIGHT128-144-LOW-DEFECTS.md)
for the rank-six weight-128 and weight-144 residues of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897).
It excludes m=14, so now t<=20 at weight 128 and t<=32 at
weight 144. This is an exact computer-assisted restriction,
not a Lean proof or a full solution.

## Candidate ranks and extra root moments

Use z,w,t,m and the signed defect lift h as before.
For m=14 its support weight is 101+3z/2. The maximum
t is 22 or 34, respectively, with t=2 modulo four.
If the affine rank of delta is R<8, the earlier phase
bound forces its affine hull to include the radical
two-space, so the root ternary spectrum lies in an affine
(R-2)-flat. Hence z+w is a multiple of 2^(8-R).
For R<=5 there are too many zero sectors even at w=17.
For R=6 one needs w>=16 and even, which leaves just
t=34, z=2, w=16. But then z+w=18 is not divisible by
four, the required factor. Thus only ranks seven and eight
need to be enumerated. At rank seven one needs w even
and at least eight. The exact census regenerates the
relaxed (rank,weight,flip count) parameters, using only
these and root uncertainty; it does not assume any full
rank at the root.

For each integer magnitude histogram from the normalized
signed lifts, form all four-entry sector possibilities.
Each records s, s^2, the number of lows, and the histogram
of |Y+8-3s| as in the previous twelve-defect screen.
Let R0 denote the mean of the four Y+8 values. The new
sector coordinates are R0, R0^2 and (R0-3s)^2. Their
required totals are 8t, 64(z+4w), and 64(z+w).
Indeed R0 is the sign-normalized transform of the root
perturbation e, which has z signed units and w signed
doubles. R0-3s is the sign-normalized transform of the
ternary h root, of support z+w. These identities include
orthogonality between deletions and flips. A solver-free
check of 62 fixed integer separators leaves just one of
the 63 histograms, and that one can only occur at weight
144 with (t,z,w)=(34,18,8).

## Radical phases in the surviving histogram

The remaining absolute magnitude counts of Hh are
0:98, 4:8, 12:120, 16:6, 24:24. The folded absolute
residue modulo eight has two categories, zero and four,
each with 128 entries. The radical frequency two-space
must preserve these categories. There must be exactly
32 sectors in category zero. At w=8 their s values
can only be -2 or 6, and neither allows opposite signs
among the nonzero Hh entries of a single sector.
The other sectors require no sign condition here.

The exact normalized census gives 257 signed lifts of
this histogram. For each, try every possible radical
two-space that is a period of the folded categories.
For each such space try all four restrictions of the
character removed in affine normalization, imposing
sign uniformity on category-zero sectors and integral
coset means. Multiplication by the remaining character
can only change whole coset signs. The exact Fourier
replay checks 685,419 candidate spaces in total, with
199,432 phase choices surviving the sign and integrality
tests. Their squared coset mean energies are 2048, 2176,
2304 or 2432, never the required 64(z+w)=1664.
Thus m=14 is impossible at both weights.

Replay with Python 3 and a C++20 compiler:
`python3 rank-six-m14-root-moments.py`. The normalized
census uses double-lex ordering as a covering of all
signed affine types; none of the replay relies on a
numerical optimization solver.
