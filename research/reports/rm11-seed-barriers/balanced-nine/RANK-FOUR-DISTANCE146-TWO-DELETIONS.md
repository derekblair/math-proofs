# Distance 146 cannot have two zero entries on the dual four-space

This excludes (t,m,w)=(2,16,0) in the remaining anisotropic
rank-four, weight-160 case of Lou–Xu–Wang Open Problem 1.
The possibilities (0,20,0) and (2,16,1) remain, both with
the distinguished half-sum fiber empty. The proof is exact
computer-assisted mathematics, not Lean verification.

## Reduce the exceptional sectors

In this profile the half-sum u has occupancy 110, with two
occupied entries on the distinguished spatial fiber.
By an active-space translation and global sign, its two signs
can be taken at positions 0 and p, with values 1 and ±1.
Their 16-point Walsh magnitudes are two on one frequency
half-space and zero elsewhere. That half-space contains either
four or six of the ten active frequencies (computed directly,
or from the quadratic's bent spectrum). Each such active
direction needs a low spike modulo three. Hence h2>=4,
and h0+2h2=16 implies h0<=8. As in the
[distance-144 argument](RANK-FOUR-DISTANCE144-EXCLUSION.md),
a nonzero shared occupancy parity would require two zeros
in every singular sector and h0>=12. Thus all fibers are even.

There are at most six low coefficients across the active
sectors. At least four active directions need one each,
so no sector can have more than three. An active direction
whose first fiber projection is zero cannot have a single
low coefficient, because its ternary inverse would never
vanish. Enumerating these possibilities up to the 120
linear symmetries of Q gives 15 patterns of individual
sector low counts together with the first fiber magnitudes.

## Exact moment certificates

For a sector with k=1,2,3 low coefficients, normalize their
frequency points to 0, or 0 and e1, or 0,e1,e2 by an affine
change of radical frequency. An affine sign character can
make all k selected coefficients positive; this only
permutes or negates the inverse magnitudes. The checker
tries all signs on the other ±12 entries, retaining even
integer inverses within the local amplitude bound 16.
The resulting magnitude multisets for every k are exact.

For each first fiber pattern, zeros in a singular sector
have even count and XOR zero, and in the zero-active
sector there are at least four. Enumerate the counts with
total h0, then the allowed multisets of the active
projections. Encode each exact ternary local fiber by
its individual squared energies, support, and counts of
each exceptional magnitude. Subtract the first fiber and
require the remaining fifteen rows to reach the conserved
moment totals (singular energy 64-4z_a, active energy
144-8k_a, remaining support 108).

Of 62 configurations, 59 admit a modular separating
functional: the value on every possible row is zero
modulo its modulus but the required sum is not. In the
three others, one double sector has a specified count
of rare magnitudes six, eight or ten. Enumerate every
multiset of rows contributing these rare values and
subtract it. The remaining branches are ruled out by
checked modular separators or integer linear inequalities.
Rows already exceeding any remaining nonnegative moment
may be omitted. The verifier uses exact integer local
arithmetic and no numerical solver.

Replay: run `python3 rank-four-distance146-two-deletions.py`
with NumPy and the adjacent certificate file.
