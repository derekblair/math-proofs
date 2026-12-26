# No twelve-defect candidate in the anisotropic rank-four case

The rank-four, weight-160 profile of Lou–Xu–Wang Open Problem 1
now requires at least **fourteen** ternary defects. This excludes
the entire twelve-defect case, not the remaining fourteen-or-more
defect cases. The proof uses a finite exact census. It is not
Lean-verified or independently reviewed.

By the [full-rank and inner-product screen](RANK-FOUR-FULL-DEFECT-RANK.md),
if m=12 only the following full-rank normalized signed spectra
need be considered. Here w counts flips on the spatial four-space
L, h is the centered ternary inverse, and E=<h,H(delta)>.

| w | Weight of h | E | Normalized spectra |
|---:|---:|---:|---:|
| 1 | 147 | 66 | 180 |
| 0 | 150 | -36 | 120 |
| 0 | 150 | 0 | 90 |
| 0 | 150 | 72 | 96 |

Undoing the normalization applies an affine permutation and
an affine character to G=Hh. The character's constant sign
does not affect absolute coset means. The original Walsh
identity gives G=sigma(Y+2)-3H(lambda)/2. Since Y+2=4
modulo 8 and H(lambda) is constant on each coset of L's
annihilator, G is constant modulo 8 on each of those cosets.

For a normalized G, first form the sign-invariant residue
function min(G mod 8, -G mod 8). The annihilator's transformed
direction D must be a linear four-space of periods of that
function. The period spaces for the four rows have cardinality
16, 32, 8, 8 respectively. Thus the last two rows are immediately
impossible. For each D in the first two, try every restriction
of the undoing character to D and retain only residues constant
on every D-coset. The character can be extended arbitrarily
off D because two extensions can differ only by a constant
sign on each coset. An affine frequency offset can only
permute the cosets.

Take the mean of the signed values on each coset and disregard
its sign. By character orthogonality, these are the absolute
four-variable Walsh transforms of the actual spatial restriction
h|L. The replay additionally reconstructs the affine spatial
flat and cross-checks the means directly from h on it.

* When w=1, that restriction has one zero and fifteen signs.
  Its entire integer transform is **odd**. All 180 surviving
  direction/phase pairs instead have only even means.
* When w=0, the restriction is epsilon with an even number
  of sign flips: m=12 forces t even and t equals the deletion
  count. The bent epsilon has transform ±4; flipping an
  even number of its values preserves divisibility by **4**
  of every coefficient. All 3,720 surviving direction/phase
  pairs instead have a mean not divisible by 4.

Therefore no normalized spectrum can lift back to a twelve-defect
candidate. In the preceding census t=6 survived only with
m=12, so it is also excluded and t<=4. The half-distances
144, 146, and 148 still survive as necessary possibilities.

## Replay

```sh
g++ -O3 -std=c++20 radical-weight-energy-by-rank.cpp -o /tmp/weight-energy
/tmp/weight-energy 12 8 --list-m12 > /tmp/rank4-m12.txt
python3 rank-four-twelve-defect-exclusion.py /tmp/rank4-m12.txt
```
