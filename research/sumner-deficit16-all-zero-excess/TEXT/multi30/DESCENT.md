# Independent descent of all multiple-branch deficit-16 cases to order 30

The two preceding multi-branch packets classify at order 31 exactly
2,019,975 previously untreated strict zero-incoming-excess reversal
classes. In every one, the qualifying center p has 15 incoming leaves
and a reserved outgoing singleton. Delete one of those incoming
leaves. The result is the actual order-30 realization of the same
signed outward forest, and now the target tournament has 57 vertices.

At order 30 there are 14 incoming branches of p and at most five
outgoing branches in these shapes. Thus the qualifying center's
orientation normalization is unambiguous. No distinct vertex can
also qualify: that vertex would have degree at least 15, whereas p
has degree at least 17 (the reserved singleton plus at least two
further branches). The sum would exceed 30. So these remain
distinct signed outward reversal classes and disjoint from all
positive-incoming-excess and higher-degree classes.

## Directed-spine (including centered) cases

The proof of a right projection is independent of the number of
incoming p leaves. The arm begins at p, which is its first vertex.
Every exterior left job other than a p leaf is attached at a branch
arm index i>=1. If its size is s and its certified required tournament
order is u, then s+i<=13 because the largest outward branch is 13.
Since u<=2s, the left offset 2(u-s)+i is at most 25. Schedule all
remote jobs first by decreasing offset. With 14 terminal incoming
p leaves, their total mass supplies 28 units of width slack before
the final prefix. Hence every remote requirement is still bounded
by the width of the last prefix, and reducing the left width by
2 is valid. The right width and center are unchanged. This proves
the exact same directly certified subgroup at actual host 57.

## Adaptive cases of width at most five with branch order at most ten

Take the common split (L,h,R) of the certified order-59 theorem and
any of its exact median models, with its chosen connected core
containing p. Conversion to the host-57 split (L-2,h,R) must be
valid in every model separately.

Let d_p be p's number of preceding central positions, and c_p the
number of those which point to it, including unoccupied positions.
Since the whole block is median, its prefix ending at p is median
as well. Endpoint feedback gives c_p>=d_p/2. Thus the common offset
t_p=2*c_p-d_p of the exterior p in-leaves is nonnegative.

Tighten any exterior job capacity to the proved universal bound
of its order when this is lower than the former bound. This cannot
make a previous feasible queue infeasible: it decreases only the
associated offsets. Sorting jobs in decreasing order of offset t
minimizes the largest required width, by swapping adjacent inversions:
the greater one moves to a strictly smaller prefix and the new
larger prefix belongs to the smaller one. For an ordered prefix
of mass P ending at t, the requirement is L>=2*P+t-1.

Every left job attached to p is actually one of its in-leaves, and
at least m=15-(h-1)>=11 such leaves are exterior. If a left job has a
remote anchor, the core includes a vertex from an outward branch,
so at most h-2 of the in-leaves are in the core and m>=12. The
remote component is still in its anchor's original branch and
does not contain that anchor, hence has size at most nine. The
proved small-order table (capacities 1,2,4,6,8,10,15,16,18 for
orders 1 through 9) then bounds its surplus u-s by nine. Its
adaptive signed offset is 2*(u-s)+2*c-d <= 18+(h-1)<=22.
Since t_p>=0, it differs from t_p by at most 22<=2*m-2.

In the sorted queue place the m incoming p leaves consecutively,
after all other jobs with t>=t_p. Write P* for the prefix through
their last leaf. Any prefix through an earlier job has mass at
most P*-m and offset t with t-t_p<=2*m-2, so its width requirement
is at most 2*P*+t_p-3<=L-2 already. Delete the first p leaf in
its own group. Every remaining prefix at or after the first leaf
corresponds to an old prefix with 1 more vertex, so it fits width
L-2 as well. The right queue and the central embedding are
unchanged. An exterior leaf always exists, and all p in-leaves
are interchangeable by a rooted signed automorphism. This is
therefore a valid common split for every model of host 57.

No assumption is made that host-59 adaptive capacities are attained
on a smaller host by arbitrary monotonicity. This descent has been
proved using the exact exterior queue inequalities.

## Actual separate host-57 literal fallback

The previous seven-shape and last-four packets give the immutable
complete exact fail-only lists for the width-at-most-five scan.
Regenerate the 413 pooled 4+10 misses, the 3 small-shape misses,
the 24 misses in 5+9, the 4 misses in 6+8, and the zero misses
in 7+7. Include all 1,286 stable 1+13 literals regardless of their
width: their larger possible branch order was not used in the
descent lemma above. This gives 1,730 signed outward literal inputs.
Their actual 30-vertex trees are independently decoded, and the
solver tests the exact median models of the 57-vertex host directly.
The high-width lists are not treated as proofs merely because the
corresponding larger host already passed.

The product of this descent with both previous packets increases
the certified order-30 lower bound to 5,536,263,506 from the exact
eligible count 5,536,584,066, leaving at most 320,560 unproved raw
cases, all of sole-order-14 shape. The order-31-and-above bound is
unchanged by this separate n=30 theorem. No order-29, unrestricted
Sumner, historical priority, or Lean claim is made.
