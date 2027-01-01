# Exact position windows by Hasse vertex integrity

**Theorem.** Given an explicit finite poset and r marked
elements, each with a specified inclusive range of permissible
positions, the number of satisfying linear extensions is
deterministic exact fixed-parameter tractable in the undirected
Hasse graph's vertex integrity plus r. The ranges are part of
the input. In particular, the algorithm does not enumerate
the possible rank vectors. It also supports arbitrary prescribed
relative orders on the marked set, by filtering anchor orders.

Add marked elements to the chosen anchor set. Residual
components can only become smaller. Fix an allowed order of
the anchors, and let D be the total residual size. A marked
element that is j-th among the anchors has global rank

```
      j + S_j,    S_j = a_0 + ... + a_(j−1),
```

where a_i is the total degree assigned to the i-th gap. Its
specified range is therefore an integral window L≤S_j≤U,
clipped to [0,D]. If the clipped window is empty or the
prefix windows admit no nondecreasing sequence from 0 to D,
the order contributes zero.

The same [polynomial construction](README.md) counts the
weighted gap degrees. We now encode both sides of every
window in one enlarged, still normal, GKZ configuration.

## Two signed slack pairs per marker

Work modulo a prime p>n. In addition to the existing per-gap
Wilson capacities, add two measured rows per marked rank:
the monomial columns contribute S_j to the left row and
D−S_j to the right row. Give these rows respective targets
U and D−L. Ordinary gaps/slack columns contribute zero
to both measured rows. Fill the measured row differences
with nonnegative slack

```
      u = U−S_j,    v = S_j−L.
```

An ordinary unweighted slack column would distort the
A-hypergeometric factorial weights. Instead, add in each
measured row a signed slack column (weight −1) that also has
a 1 in a new paired row; add its complementary column of
weight +1 that only has a 1 in that paired row. Set the
paired-row target to p−1. This is a unique extension of
an admissible monomial allocation; each extra signed usage
w and complementary usage p−1−w contribute

```
    (−1)^w / [w! (p−1−w)!] = −1 mod p.
```

Thus each pair only changes a known global sign, and the
two per marker cancel signs. No extra factorial depending
on position is left in the result. The existing per-gap
Wilson factor remains the same.

## Why the enlarged configuration is normal

One must prove normality for **all** its integer cone points,
not merely the target margins above. Write a generic integer
cone point as type counts M, the original gap capacities
B_i, the measured-row totals T_j, and the paired totals C_j.
A real nonnegative column allocation yields real gap masses
a_i with

```
    0 ≤ a_i ≤ B_i,    sum_i a_i = D = sum_t s_t M_t.
```

Each paired total constrains its signed slack to the interval
[0,C_j]. A left measured row therefore constrains its prefix
S_j to [T_j−C_j,T_j]. A right measured row constrains the
same prefix to [D−T_j,D−T_j+C_j]. All these intervals have
integer endpoints. The prefix endpoints at the start and
end are 0 and D, already integers.

Take the floor of **every** prefix at once. It preserves
each absolute integral window, nondecreasing order, and
each difference bound S_(i+1)−S_i≤B_i, since B_i is an
integer and floor(x+B_i)=floor(x)+B_i. The resulting
integer differences a'_i meet every capacity and have
sum D. Assign the individual type requests of sizes s_t
to these exact gap capacities by greedy integral allocation.
Every complete degree-s_t tuple is an available column,
including zero-weight columns. Fill the original gap slack
to B_i and the extra pair slacks to their now-integral amounts.
This constructs a nonnegative integer representation
of the entire cone point.

The configuration spans the full lattice: slack columns
give original gap units and the paired-row units, differences
give measured-row units, and monomial columns then give the
type units. It is homogeneous: add the paired-row sum to
the original homogeneous functional, so each new slack
column has value one. This is exactly the normal homogeneous
case of the [executable rational backend](MACAULAY.md).

In the actual target, basic gap capacities are p−1≥D, so a
feasible integer prefix sequence and a column realization
can be computed just by greedily increasing the prefix to
meet the preceding lower bounds and checking upper bounds.
No enumeration of rank vectors is needed. Number of columns
is parameter-bounded, path length polynomial in p with a
parameter-only multiplier, and the same deterministic
interpolation and CRT proof applies.

## Consequences and verification

- Exact count of a specified joint rank vector follows by
  taking singleton windows. An exact full rank histogram for
  one element takes a linear number of such counts. We do
  not claim to output all multi-element rank vectors in FPT
  time regardless of output size.
- Exact pair order and pairwise probabilities follow by
  marking both elements and filtering the anchor orders.
  Alternatively adding one requested comparison adds at
  most one generating Hasse edge, so marking one endpoint
  suffices with the original algorithm.
- Lexicographic ranking and unranking within the constrained
  family reduce to polynomially many counts of suffixes.
  Delete a chosen minimal prefix; no new Hasse edge arises
  among survivors, so vertex integrity does not grow.
  Subtract the prefix length from remaining windows and
  reject any prefix violating a completed marker. A uniform
  exact integer rank then gives exact uniform sampling of
  the nonempty constrained family.

`rank-windows.py` includes the full exact normal transport
frontend and a separate small signed-fibre replay. Lean
checks floor window/increment preservation and the constant
signed slack factor. The independent replay agrees with
rank-constrained ideal DP on 180 posets, 630 exact prime
checks, and 1,001 feasible-margin path constructions.
The 180-case replay uses literal fibres rather than timing the
general-purpose transport on this enlarged state space. The full
graph-to-machine theorem and bit complexity remain
written rather than formalized end to end in Lean.

Use `python3 rank-windows.py input.json` for the exact frontend.
The JSON object holds `predecessors` (the list of bitmasks) and
`windows` (a map from marked vertex index to the two inclusive
rank bounds). The reference algorithm has a large parameter-only
cost, which can already dominate on very small marked examples.
