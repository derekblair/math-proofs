# Seventeen spectral points cannot have minimum cut three or four

For the weight-136 rank-eight residue of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), this excludes a minimum short side of size three or four at either seventeen-point correction profile: 29 corrections at half-distance 156 or 26 at half-distance 158. The two-point case is separate; this does not settle either half-distance or the open problem. This is exact computation with written reductions, not a Lean proof.

Use the same signed small-side restrictions as in the [fifteen-point screen](RANK-EIGHT-D156-D158-MAXIMAL-FLIPS-EXCLUDED.md). The small-side signed Walsh transform gives the following sufficient cover of candidate centered weights u, smaller-side correction counts k, and collapsed-pair count p. The upper bound on p in every row is total corrections minus k. Use only even k between the stated limits and not greater than the total.

| Selected minimum cut | u | k | Minimum p |
|---:|---:|:---|---:|
| 3 | 96 | 26, 28 | 0 |
| 4 | 32 | 18 through 26 | 2 |
| 4 | 80 | 18 through 28 | 0 |
| 4 | 128 | 26, 28 | 0 |

The small-side rank is seven in these retained cases. For u=32, the centered support is a five-flat, so at least two correction sites outside it must occur to reach rank seven; those sites require collapsed pairs. The other geometry constraints only use coset capacities. The larger side has affine rank seven: a tangent form constant on it could be extended in two ways, and one extension would have a short side at most half the chosen minimum.

For each direction let c and d be the two ternary projections of the centered global residual v−ε, up to invertible signs/scaling. They are sum and difference on each underlying pair. Over the ternary field their zeros agree exactly when both underlying entries are zero or exactly one is zero. At a collapsed pair both projections are zero; if the original pair contains exactly one correction, both are nonzero. Thus for p=0 the two projected zero sets are disjoint; each projected correction must avoid both zero sets. Use this stronger condition for opposite weight 77 at distance 156: the small-side weight-80 case has 48 zeros, exactly three cosets of a four-dimensional period. Enumerate all 11,811 period directions and all three distinct zero cosets. Reject a candidate correction prefix only when every such union hits that prefix or an opposite zero. This is necessary, not an assumption that every retained union realizes a signed row.

The opposite census first normalizes the eight affine-basis signs, enumerates basis-exchange representatives, and applies the original scalar and period tests. For size 14 it retains 8 signed groups from 10,155,904 rows (300 scalar cases); for size 13 it retains 83 signed groups from 422,432 rows (184,213 scalar cases). The full local phase/mean test, with the stronger p=0 condition only in its stated regime, admits zero means across all 91 signed groups.

Decode and unpack [the replay bundle](w136-m17-cuts34-1843.tar.gz.b64) and run `bash replay.sh` with Python 3 and a C++20 compiler. The included bank logs and `verify.py` also allow the independent final signed-group replay without redoing the representative census.
