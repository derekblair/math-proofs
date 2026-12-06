# Seedless path saturation and a bounded branching kernel

These statements concern the six-mark quotient of a trivalent tree.
They do not assume a line seed, and do not solve all six-mark cases.
A rooted profile consists of attainable marked loads with its stem
set to nonzero colour A. Before the two sides are joined, such a
profile is always nonempty: recursively choose the two child stem
colours to be the other two nonzero colours. Terminal conservation
is imposed only at the matching of the final profiles.

## Independent pure differences from arbitrary branches

Use A=(0,1), B=(1,0), C=(1,1) and write a normalized word by its
high and low binary coordinates (p,v). High has even total and low
odd total. A normalized rooted profile Q is closed under tau,
the swap of B and C. Thus q=(p,v) and tau(q)=(p,p xor v) are
both available with the same stem; their difference is pure A on p.

For a branch of support S the possible p words linearly span
the even space E_S. Indeed p is supported on S and has even
total. For any proper nonempty submask of S, compress its marks
to one group and the rest to another. Label projection commutes
with the leaf load sums. The compressed group is supported and
nonmono, so its scalar colours contain B and C; in particular
its high bit can be 1. Hence no nonconstant subset functional
annihilates the entire p span, proving equality. For a full
six-support arm this span has dimension five. A nonmono arm of
any size at least two supplies at least one nonzero p.

For a path fork there are two allowed local palette orientations:
carried profile recoded by L=(A B), off-path profile by R=(A C B),
or carried by R and off-path by L. This is because the
alternative is the global tau of the ordinary orientation.
The maps are linear. Fix a palette mode at every fork so choices
of off-path q versus tau(q) then add independent pure-colour
differences to the final load. Different off-path arms are
disjoint rooted subtrees even when they contain the same label
names. Their stem-normalized choices are independent.

## Work backwards through palette choices

Let S be the composition of carried recodings at all later
forks. At the current fork the available final directions of
the off-arm's pure A difference are S(C) and S(B); its forbidden
direction is S(A). Selecting S(C) uses carried L so that the
next earlier forbidden direction is S(B). Selecting S(B) uses
carried R so that the next earlier forbidden is S(C). Thus
the chosen direction stays available at the next step. Any
arbitrary intervening unselected fork may simply keep choosing
the same direction, with any one actual point of its nonempty
profile. Equivalently the forbidden state can move to either
of its two other colours at an unselected fork.

With ten full-support off-path arms, select five in each of two
consecutive blocks. Work backwards, fix any available final
direction in the later block, and hold it even across intervening
unselected forks. On entering the earlier block pick a different
available final direction and hold that. For each direction
choose independent nonzero p words, one from each of its five
selected full-support arms; this extends one at a time because
each such arm spans all E_6. Each actual selected arm contributes
its pair of tau mates. Ten independent binary choices then
form the full affine cube of dimension ten on the two distinct
palette axes. Starting from just one arbitrary attainable initial
point changes only its translate. Its parity is still the
normalized A parity, so this cube is the ENTIRE set of normalized
loads and meets any nonempty opposing branch.

With nine full-support off-path arms, a nonmono opposing
profile (support size at least two) supplies one independent
pure-A pair of its own, unrecoded at the last stem. We need
four A differences and five B differences along the path.
Start the backwards automaton with A forbidden. At a selected
fork choose A or B not forbidden, increment the corresponding
counter, and change the forbidden state to the third colour.
An unselected fork changes the forbidden colour to either
other state. Any gap of length at least two can simulate a
zero-length gap: in the complete no-loop three-state graph,
all states are reachable from any after two or more steps.
So only gaps of length zero or one need to be certified, one
before each of the nine selected forks in backwards order.
The ordinary Lean certificate gives acceptance on arbitrary
such binary gap sequences of length nine; the independent
checker also enumerates all 512 of them. A trailing earlier
unselected segment does not affect selected contributions.

Choose the opponent's nonzero p first, then extend it by
the four selected full-support A factors. The five B factors
independently span their own even space. The sum of the two
endpoint profiles consequently contains a full affine cube on
these ten directions. The *sum* parity is total zero, not A,
because each endpoint is normalized A. Thus this cube contains
zero, yielding a match. This nine-arm result need not saturate
the carried profile alone. Neither threshold is claimed sharp
for whole flows.

## Branching kernel and the remaining corridors

Let I be the common intersection of the six label Steiner
subtrees in the original tree (if nonempty). An edge in I has
all six marks on both sides. At every interior path vertex
of degree three within I, the actual off-path rooted subtree
is another factor of full support. With nine such vertices,
end the path on an edge in I; its opposing branch is nonmono,
so the nine-arm result forces a flow without requiring a seed.

In a noflow instance, suppress degree-two vertices of I.
Any reduced leaf-to-leaf path then has at most eight internal
branch vertices, hence at most nine edges. If its diameter is
at most eight, a vertex centre has radius at most four, giving
at most 24 leaves. If the diameter is nine, the middle edge
has two binary sides of depth at most four, giving at most
32 leaves. The reduced core therefore has at most 30 branch
vertices and 61 edges. This is a branching kernel, not a bound
on the number of tree vertices in the corridors or exterior
arms.

The same two-direction argument also applies if the off-path
support sequence has two disjoint consecutive blocks each
partition-connected: every partition into t parts must be
crossed by at least t−1 arm occurrences in each block.
Use the support-rank theorem to select five independent
actual p words from distinct factors per block, because their
linear spans are E_S just as for the original low differences.
Hold different final palette directions on the two blocks.
Thus along every individual noflow corridor, either its full
off-path sequence is partition-deficient, or remove the fork
completing its first partition-connected prefix. The preceding
and following segments are each partition-deficient, by
minimality of that prefix and the two-block theorem. Each
deficiency has a nontrivial partition into t groups crossed
by at most t−2≤4 arm occurrences. Apart from the prefix-ending
fork and up to four crossings per side, all arms are contained
within one group of the corresponding partition. That is at
most nine exceptional sites per corridor, not a bound on how
many within-group sites occur. The partitions may differ
between the two sides and between corridors.

An actual robust family shows why this support structure
alone cannot bound physical corridor length. Put a path of any
length between two caps, with every off-path leaf along it
labelled by mark 0. Each cap root has two disjoint child trees
that each contain all six labels once. Every nontrivial marked
partition crosses at least one edge in each of the four
child trees, so robustness is at least four. All trunk edges
belong to I. The suppressed core has only two branch vertices
and four leaves, while the trunk length is unbounded. This
family is **not** a noflow counterexample: an exact periodic
profile walk verifies it has flows at every length.

## Reproducibility and credit

Ordinary Lean proves the six-state scalar support fact, exact
palette linearity, and the arbitrary nine-Boolean-gap induction
from a small certified envelope table (level sizes
1,2,4,7,8,9,8,7,7,7). The structural graph proof above is not
claimed to be kernel-formalized end to end. Python verifies
all 512 gap patterns, 64 exact fixed-palette full affine cubes
and 64 exact nine-arm contacts with real rooted opposing
support sizes 2–6. It also verifies 64 literal two-block full
cubes with NO full-support arms, 144 explicit support-sequence
localization controls, and exact terminal cuts and core structure
for five lengths of the robust family. The robust family's
all-length flow sequence has three states then repeats.

The partition selector is the vector independent choice
theorem of [Rado](https://doi.org/10.1093/qmath/os-13.1.83)
and the classical support hypergraph partition rank, not a
new matroid theorem. The additional graph content is the
seedless backwards palette scheduling and its consequences
for saturated marked loads and common-core structure.
