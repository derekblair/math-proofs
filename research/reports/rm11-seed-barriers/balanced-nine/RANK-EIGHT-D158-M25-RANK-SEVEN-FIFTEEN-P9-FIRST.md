# First nine-active-point count-15 case excluded

Exact external computation excludes slot (q,p,a,z,h) = (0,9,0,1,0)
for the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The 1,797 attained inactive-side rows normalize to 58 representatives.
The audit checked 27829 sealed shards spanning 28473393 exact
lift branches. Both opposite-side implementations rejected all 5278
quota-zero calls. A separate audit verified 256 direct Walsh controls
and independently recounted quotas over all pins.

Some charts prohibit one sign at a coordinate. The phase code now
rejects phases selecting a prohibited sign. Applying the chart's
symmetries to the new output exactly reproduced the old full phase
enumeration, after filtering prohibited signs, on four charts covering
2,065,802 phases. A synthetic control also reproduced 444,416
permitted phases and rejected 444,416 prohibited ones.

The [coverage ledger](m25-r7-k15-coverage-p9-first.tsv) indexes
104 of 128 exact exclusions; 13 eight-active-point and 11
nine-active-point slots remain. These are external computations, not
Lean certificates or a solution of the full open problem.

Concatenate the archive parts below in order and base64-decode.
The gzip SHA-256 is 9453ae7b594161926e60c079b6eac511dd18492c0b40090e9e77fe1d766276de.
Extract and run bash replay.sh using Python 3 and a C++20 compiler.
Live computation, separate audits and the phase controls passed.
A full independent rerun from this extracted archive remains pending.

- [00](m25-r7-k15-p9-first-part-00)

- [01](m25-r7-k15-p9-first-part-01)

- [02](m25-r7-k15-p9-first-part-02)
