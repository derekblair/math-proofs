# Both remaining rank-six residues need at least fourteen lows

In the rank-six weight-128 and weight-144 cases of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897),
the V sector has at least fourteen low coefficients. Thus the
root deviation t is at most 22 for weight 128 and at most 34
for weight 144. Neither profile is closed. The checks are
exact but not Lean-verified.

## Combine the two ternary transforms

After shifting the distinguished row for the radical-linear
type, the [phase identities](RANK-SIX-WEIGHT112-SMALL-DEFECTS.md)
apply to either rank-six profile. Let e=v|L+epsilon have
support size z+w. Let delta=sigma(Y-1), with support size m,
and let h be its centered ternary inverse. Write s(a) for
sigma(a) times the transform of the signed subset of epsilon
at the w flips. Then the four normalized Hh values in each
active sector lie in
`{-6,2,10,18} - 3s(a)`;
the middle two entries before shifting count lows.
Also sum s=8w, sum s^2=64w, and at most 16+2w active sectors
can contain a zero of Hh. For odd w no sector can contain a zero.

A useful extra restriction comes from the affine hull of
the support of delta. The integer support of Hh lies inside
that affine hull. If its direction misses any of the radical
two-space, no whole radical coset lies inside the hull, so
every active sector contains an Hh zero. But w<=23 on the
present lanes and 16+2w<64. Therefore the hull includes the
radical directions. If its affine rank is R, its projection
onto active frequencies has affine rank exactly R-2.

The ternary support of H_6(e) must project from the delta
support, because a changed root mean modulo three requires
a low. If that root transform has support size k and affine
rank r, the active projection of delta has rank between r
and r+(m-k). Meanwhile the ternary inverse of its k-term
root word must have support z+w. This allows the same exact
small-support census to prune both directions: for h use
its required weight 108-m/2+3z/2 in dimension eight, and
for e use the rank-wise census in dimension six. The replay
also enforces the two Parseval budgets, t+m divisible by four,
and the root uncertainty product m(z+w)>=64. The zero-root
profiles were already ruled out. This gives six scalar
profiles for weight 128 and forty-five for weight 144 up to
m=12, before the following signed lifts.

## Eight and ten defects

Enumeration of the normalized centered inverses gives their
exact integer Walsh magnitude histograms. Except for the
three types below, the simple peak cap 18+3w or zero-sector
count already excludes each small case.

* The eight-defect lift has histogram 0:192, 12:56, 52:8
  with w=16. Every sector that has any zero is wholly zero:
  s=-2 or 6 there, and neither 12 nor 52 can occur when
  s has either value. Thus exactly 48 sectors have zeros,
  saturating 16+2w. The equality case of
  s^2-4s>=-4 off the zero sectors forces s=2 there.
  The allowed magnitudes then do not include 52.
* For ten defects the surviving histogram has 0:126,
  12:120, 40:10. Again a sector containing zero has s=-2
  or 6, and no permitted magnitude in that sector other
  than zero appears in the histogram. This would make
  126 divisible by four.

The prose above groups the latter histogram's different
scalar parameter cases together; the verifier checks all ten
distinct (m,R,weight(h),w) combinations explicitly.

## Twelve defects

For m=12 the census has sixteen lift histograms after
the simple magnitude and zero checks. For each one,
enumerate every admissible four-bin sector at each possible
value of s. Record its sector count, s, s^2, low count and
absolute magnitude counts. Each required total is an exact
integer vector. Fifteen fixed integer separators are
nonnegative on every possible sector vector but negative
on its required total. These are checked with integer
arithmetic, without calling an optimizer.

The sole histogram left has w=9, z=18, t=36, with Hh
magnitudes 3:64, 9:108, 15:72, 25:12. Exactly twelve
distinct active directions contain one V low (the root
ternary transform already has support twelve), giving one
25 and three 9s in each such sector. A radical frequency
two-space must leave the folded absolute residue mod 8
constant on each coset. In this histogram that is the
same as preserving the indicator of magnitude three.
The exact normalization yields three signed tables.
For each, enumerate the radical two-spaces passing these
conditions and the four character restrictions on that
two-space, to restore every possible sign phase removed by
the affine normalization. The sum of squared coset means
is either 1920 or 2496 in all 432 remaining checks. But
the actual means are the six-variable Walsh transform of
h|L, which has support z+w=27 and hence energy 1728.
This is the last contradiction.

Replay `python3 rank-six-low-defect-screen.py` with NumPy
and a C++20 compiler. All candidate signed words are
normalized by an affine basis and affine sign character.
The bit-packed enumeration uses lexicographic row or
double-lex symmetry reduction only as a covering, not
as a claim that distinct encodings are inequivalent.
