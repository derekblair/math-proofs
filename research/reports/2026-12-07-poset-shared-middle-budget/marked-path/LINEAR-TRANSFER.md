# Linear-oracle transfer for the marked-path budget

Scope: the numerical budget relaxation in this draft, not a general
linear-extension counting algorithm and not the 1/3–2/3 conjecture.

For outgoing charges in [0,D], the old transfer used
S_new(v) = max_u S(u) binom(D+u-v,u).
It can be evaluated in O(D+1) exact integer entry evaluations per
layer, rather than the old O((D+1) log(D+2)) monotone divide-and-conquer
bound or O((D+1)^2) dense evaluation. This is an oracle bound, not a
bit-complexity or wall-clock claim. Entries use Python's exact comb
and arbitrary-precision multiplication.

Index rows by increasing v and columns by decreasing u. Put j=D-v
and W(u,j)=binom(u+j,u). The identity
W(u+1,j)(u+1)=W(u,j)(u+j+1) implies, for x<=y and r>=u,
W(u,y) W(r,x) <= W(u,x) W(r,y), by multiplying adjacent
inequalities and canceling positive middle factors.
Thus, if a later (smaller u) weighted column strictly beats an earlier
(larger u) column in some row, it still strictly beats it in each row
below. This proof remains valid after nonnegative column scaling by
S(u). The all-zero vector can be handled directly, and zero-weight
columns cannot maximize when some weight is positive. The leftmost
maximizers are therefore monotone in every submatrix. Apply the
published [Aggarwal–Klawe–Moran–Shor–Wilber SMAWK algorithm](https://research.ibm.com/publications/geometric-applications-of-a-matrix-searching-algorithm)
to the implicit square matrix. Tie-breaking returns the greatest u.

Replay: `python3 linear_transfer.py`. For 4,293 dense comparisons,
including zeros and ties, the maximizing scores and indices matched.
For four transfers at D=2,048, the implicit algorithm queried 69,144
entries versus 16,793,604 for the dense baseline, with a 9,919-bit
terminal value. These are deterministic oracle counts.

The Lean file checks both the determinant and the weighted strict
preference, not the Python implementation, the SMAWK runtime theorem,
or the graph-free-to-poset reduction. Replay against the official
Lean 4.34.1 and built Mathlib at commit
d13f23b723b8a846827a245b89c10fc7d3f11612:

```sh
test "$(git -C "$MATHLIB_ROOT" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean --version  # Lean 4.34.1
export LEAN_PATH="$(find "$MATHLIB_ROOT/.lake" -maxdepth 8 -type d -path '*/.lake/build/lib/lean' | paste -s -d ':' -)"
lean --trust=0 -DwarningAsError=true MarkedPathTransfer.lean
```

Both exported theorems report only propext and Quot.sound. The
underlying matrix-search method is established; no new general
matrix-search result, global priority, or human review is claimed.
