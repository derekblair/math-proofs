# Exact quotient intake for a five-dimensional minimum-direction span

Follow-up to the [four-dimensional exclusion](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-FIVE-MINIMUM-DIRECTIONS.md) in the 33-point, minimum-cut-12 branch of the rank-eight, weight-136, half-distance-158 reduction for [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). This report implements necessary filters assuming that the minimum directions span dimension **exactly five**. The filters still leave candidates. They do not rule out that dimension, establish a signing, verify an end-to-end Lean theorem, or claim an asymptotic algorithm improvement.

## Split inverse Walsh reconstruction

Pick four independent minimum directions and let H be their span inside U, the five-dimensional span of all minima. Enumerate the possible occupancies of the projection onto H, with its own minimum directions spanning H. This is the earlier four-coordinate row scan, but with the lower count reduced to four because not all minima need lie in H. There are 3,072 orbit representatives. Choose the fifth vector to annihilate the nondegenerate part of Q|H; its remaining cross character and digit bias determine the allowed palette for the other sixteen Walsh values. At least one of them must be a minimum, and the total minimum count is at least six.

For a given four-coordinate profile let n_i be its occupancies (0≤n_i≤16). Write the odd-frequency Walsh slice as two eight-entry halves with unnormalized inverse transforms G and J. The unnormalized inverse of the whole odd slice has entries G_i+J_i and G_i−J_i. If D is that inverse divided by sixteen, the two five-coordinate occupancies above cell i are (n_i+D_i)/2 and (n_i−D_i)/2. They are integers in [0,8] exactly when the odd inverse is congruent to 16n_i modulo 32 and bounded in magnitude by 16·min(n_i,16−n_i).

Precompute the upper-half bank, hashed by its eight residues modulo 32. For a lower half G, the sum congruence specifies the matching hash key for J and the difference congruence gives the independent condition 2G_i ≡ 16(n_i+n_{i+8}) mod 32. Then test both magnitude bounds. Five direct full-palette checks, one across each quadratic restriction represented in the census, agree with the hash join. Across all profiles, **57,943,306** labeled representatives pass the integral occupancy test. This is not a count modulo all changes of five-dimensional coordinates.

## Parseval lower bound on small Walsh entries

On each of the seven nonzero complementary frequencies no minimum is allowed. The default Walsh row is −7 or 5, determined by its quadratic digit; the alternatives 1 and −3 differ, respectively, by eight. Write X_i for the normalized inverse of an actual row, and D_i for that of its default. If k small entries differ from default, Parseval on 32 positions gives

    Σ_i (2X_i − 2D_i)² = 8k.

Each difference 2X_i−2D_i also has magnitude at most k/2. The value X_i must be in {−n_i,−n_i+2,…,n_i}, now with n_i the five-coordinate occupancy. Thus the distance from 2D_i to the permitted inverse lattice gives both a per-coordinate bound and a total squared bound on k. The default scaled inverse is integral since the Walsh coefficients of a five-variable anchored quadratic are multiples of eight. When computing the lower bound, consider every affine cross type compatible with the same polar-orthogonal normalization.

Globally, there are only 51+2a−16z values 1 or −3, where a is the total number of minima and z indicates the origin. If every permitted exterior row type needs more than floor((51+2a)/7) small entries, discard the candidate. This is conservative: it treats the seven types independently, includes small entries already consumed within U in the budget, and allows z=0 even if the origin is forced. It leaves **25,378,647** labeled representatives, before type-multiplicity and moment constraints. No surviving representative is asserted feasible.

The [terminal log](w136-m33-min12-rank5-intake-0813-terminal.log) and [replay source](w136-m33-min12-rank5-intake-0813.tar.gz.b64) are included. Decode, verify compressed SHA-256 `d8fc623dfad73ff5b7fa7d0939e56ad3fc00cf1e7be70a154e6ad78975b3ebfd`, unpack and run `bash replay-intake.sh` with C++20 and Python 3.
