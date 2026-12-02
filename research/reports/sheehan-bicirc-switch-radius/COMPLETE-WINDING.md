# Exact counts in all five winding classes

Take the 4-regular graph and reference cycle from the [switch-radius
report](README.md), with 2m vertices and m≥4. For a Hamilton cycle
H, let J be the sum of the signed shifts of its left-to-right
edges, divided by m. Let W=J+1. This agrees with the winding of the
directed difference used in the other reports. The numbers of
Hamilton cycle edge sets in the five classes W=0,1,2,3,4 are

`1, B_m, S_m, B_m, 1`,

where [B_m = m F_m + (L_m−T_m)/2](WINDING-ONE.md), and S_m is the
following exact integer sequence. The seeds for m=4 through 11
are 38, 92, 221, 555, 1366, 3361, 8296, 20451. For every m≥4,

```
S_(m+8) = S_(m+7) + 2 S_(m+6) + 4 S_(m+5) + S_(m+4)
          - S_(m+3) - 3 S_(m+2) - 2 S_(m+1) - S_m.
```

Thus the exact unrefined total is 2+2B_m+S_m. This is an exact
calculation for one classical graph family, not a result about
the existence of the second cycle in every quartic graph.

## Extreme classes and reflection

The two distinct shifts at each left vertex sum to a number
between −1 and 3, inclusive. Therefore the normalized winding W
is between zero and four. At W=0, the total shift is −m, so
every left vertex uses the unique minimum pair of shifts, −1 and
0. This is the reference cycle. The reflection

`L_i → L_(−i), R_j → R_(1−j)`

sends the offset d to 1−d. It is an automorphism of the host;
it sends W to 4−W and sends the edge-replacement cost k to 2m−k.
This proves the W=3 and W=4 formulas without any new counting.

## Central winding by a fixed connectivity transfer

At step i, choose exactly two of the four allowed edges at L_i.
Each right vertex is allowed final degree two only. If it has no
remaining incident left vertex when a step is complete, require
degree exactly two and forget it. Up to the final step, every
nontrivial connected component of selected edges must be a path
whose endpoints are two distinct right vertices of degree one.
Record their matching. Connecting two endpoints of the same path
closes a cycle, so reject that operation before the last step;
at the last step require the unique remaining path to close.
Then every left and right degree is two and the graph is connected.
Every actual Hamilton edge set chooses precisely one sequence of
local pairs, and all proper prefixes of that sequence obey these
checks. This proves the transfer counts edge sets without overcounting.

The shift statistic needs no unbounded counters. For an edge from
L_i to R_j with j=(i+d) mod m, write i+d=j+mε. Summing over all
chosen edges cancels the i and j terms: each left and each right
index occurs exactly twice. Hence J is the sum of the signed wrap
values ε. Only the first and last two left positions can wrap.

For m≥6, the first three left vertices give a fixed prefix state.
Its permanently named right vertices are R_0, R_1, R_(m−1).
At a normal next position i, the only other previously touched
right vertices not already retired are R_(i−1), R_i, R_(i+1),
named by relative offsets −1,0,1. One common transition chooses
offsets from −1,0,1,2, retires −1 at degree two, and shifts the
generic names one place left. There are m−6 such steps, from
i=3 through m−4. The final three left positions have one fixed
suffix after renaming relative to i=m−3. The boundary gadget
can be generated with m=6 because the first and last three
steps are then adjacent and the six live right labels remain
distinct. Earlier non-boundary right vertices are forgotten
before the suffix, so there are no further boundary cases.

This gives a finite row representation S_(6+n) = o(A^n v),
where v is the prefix multiplicity vector, A is the common
transition, and o counts suffix completions of flux J=1. The
exact generated table has 108 reachable states, 210 nonzero
transition entries, and 95 states in the initial support.
These integers and the ordered table are reproduced by
`fixed-transfer.py` and the Lean generator.

## Exact recurrence certificate

Let P(X) be the monic eighth-degree polynomial of the stated
recurrence, so R=P(A)v is its vector defect. The concrete
integer data satisfy

```
A^4 R = −R − 2 A R + A^2 R + 2 A^3 R
o(R) = o(A R) = o(A^2 R) = o(A^3 R) = 0.
```

Thus o(A^n R)=0 for all n by induction, and expanding P gives
the recurrence for m≥6. The two earlier steps m=4,5 and the
seeds at those orders can be checked by direct degree-pair
enumeration. Lean verifies the 108 coordinate equalities of
the span certificate, the four zeros, the first eight
observations beginning at m=6, and the all-orders linear
recurrence for the actual explicit sparse operator. The
translation from graph edge sets to transfer states above is
a separate written proof, not an end-to-end Lean graph
formalization.

## Reproduction and baseline

From the configured Lean project directory, run
`bash /path/to/sheehan-bicirc-switch-radius/verify-complete-winding.sh`.
The script regenerates the exact Lean data, compares the
literal sources, replays the fixed operator, and checks its
independent raw strip transfer on the overlapping orders.
The raw transfer retains absolute labels and cumulative
weights rather than normalized states and wrap flux; the
smaller edge-pair brute check is in `replay.py`.

The graph with undirected jumps one and three was already
the subject of a [2011 competition enumeration
problem](https://bubblecup.org/Content/Media/Booklet2011.pdf);
its editorial uses the [Golin–Leung step-graph
transfer](https://repository.hkust.edu.hk/ir/Record/1783.1-21434)
to count the unrefined total. The quantities isolated here
are the exact winding classes relative to the specified
reference tour. No priority claim is made.
