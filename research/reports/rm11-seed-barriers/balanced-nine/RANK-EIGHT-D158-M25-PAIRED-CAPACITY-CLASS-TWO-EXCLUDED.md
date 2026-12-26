# Exact radical-half capacity excludes rank-six class 2

In the 25-point eight-cut reduction, this excludes rank-six
class 2 in full. It is the eighth class excluded in the 18-class
[local atlas](RANK-EIGHT-D158-M25-SIGNED-EIGHT-CUT-ATLAS.md).
The proof uses exact integer checks, not end-to-end Lean.

In the [paired radical screen](RANK-EIGHT-D158-THIRTY-ONE-POINT-PAIRED-RADICAL-MOMENTS.md),
let p count corrections in the active phase half, q count corrections
at centered zeros, and a count the zero-centered corrections in the
active half. Then exactly k−p−q+a ordinary corrections are in the
inactive half. For a fixed radical z and active bit h, subtract that
number from the actual number of centered zeros in the inactive half.
The result is the capacity in the [opposite mean inequality](RANK-EIGHT-D158-M25-PROJECTED-CORRECTION-CERTIFICATES.md).
Compare it with 2k−2(109−w)/3+4q, using the weakest allowed total paired
count. This is an exact count for the specified half, rather than a
maximum over all radicals or an upper bound that ignores ordinary
corrections.

Apply the eight paired moment bounds to every surviving slot.
For rank-six class 2, the nine previously unresolved (k,q)
scopes collectively have 59,436 candidate slots before the
half-capacity test. Only 52 pass it. Fifty-one have an empty
signed palette at some radical pair. The last slot has
k=12, q=2, p=2, a=0, z=48, h=1. The local menus force active
energy 256, whereas Parseval requires 64p=128. No local or
opposite lift remains in the class.

The attached direct checker reconstructs each pair from the two
total Walsh coefficients, instead of enumerating the two split
coefficients used in the main screen. It agrees on all nine scopes,
including the 52 capacity survivors and zero final survivors. The
global screen considered 127 scopes (omitting counts already
excluded by later work) and excludes 31, leaving 96 unresolved
by these tests. All slot counts are counts in necessary conditions;
surviving a screen is not a witness.

Run either script against the `moments` directory from the
[projected certificate archive](RANK-EIGHT-D158-M25-PROJECTED-CORRECTION-CERTIFICATES.md).
The main script also takes that archive's `m25-projected-coverage.txt`
as its second argument. The independent class-2 checker takes
only the moments directory. The full balanced nonlinearity
conjecture remains open.
