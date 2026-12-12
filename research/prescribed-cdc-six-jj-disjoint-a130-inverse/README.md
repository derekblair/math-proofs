# Disjoint J/J high-weight fixed A130: cap-free inverse proof

This exact calculation settles the single normalized isolated-A
lower profile row 130, not every old size-16 row or all the disjoint
geometry. The four old thin five-support arms omit 0,1 on one side
and 2,3 on the other. The selected lower A is row 130 of the pinned
17,595 literal old lower profiles:

    0 0 a050802000000000 282888448008

As in the previous affine-support and mixed-five-leaf proofs, a
genuine noflow configuration can be renormalized so A has no affine
good neighbor, and neither opposite-pair relation in either
cross-end grouping is five-leaf dominated. The exact old catalogue,
flattening and good-edge computations from those proofs are
dependencies. The fixed row has 30,077,300,822 projected quartets
after those gates (according to the separately checked row census).
Here they are settled without enumerating a B choice per quartet
and without using any upper cuts.

The two C/D domains are the exact jointly nondominated and
affine-bad neighbor lists of this A: 13,727 each, for
188,430,529 ordered pairs. The candidate B domain of 14,063 contains
every allowed B from the same graph relaxation: any true noflow B
needs some nondominated neighbor in each of the C,D domains. The
method actually treats every B in that larger domain without
requiring its own nondominated edge to the particular chosen C,D.

## Anchored quotient reuse

Use normal stem A and usual two-color recodings L and R, with
sigma the involution fixing old B and exchanging old A,C. For
some actual line supports of size four on C and D and one
orientation, collect the six independent recoded even-displacement
generators into a space W. Four independent bits remain after
taking the quotient of the 10-bit even-load difference space by W.
The right physical endpoint contains `c+d+W` for every good
recoded line anchor c,d: the tuple independently ranges through
the two full lines, not just their anchors.

Compute exactly the set H_C and H_D of projected recoded anchors
having their full line present. From the left use the actual
projected L(A) set P_A, and the actual projection H_B of every one
of the 256 possible raw R(B) loads (no old B profile constraint).
The sufficient condition

    H_B subset of P_A xor H_C xor H_D

implies every B load can match the right. For each b, its projected
representation supplies one actual a and two good anchors. Then
a+b is in the whole right W fibre at their common code.
`AnchoredQuotient.lean` verifies this exact algebra under the
stated projection/fibre assumptions. Computing grouped masks
over all exact line anchors and both right orientations proves
89,346,632 distinct C/D pairs. The optional anchor mask file is
only an internal generated proof stage, with an exact byte hash.

## Full inverse on remaining pairs

For the remaining 99,083,897 pairs, compute the entire literal
right endpoint under both orientations, using 64-bit XOR slices
with affine total known. In the chart obtained by applying
L-inverse, it is exactly

    Q = (C xor sigma D) union (sigma C xor D).

The ordinary left endpoint in this chart is A xor sigma B.
Arm B omits x=1. For each a in actual A, look at the full slice
of Q with load at x equal to a[x], remove this now redundant
coordinate and XOR its other coordinates by a's exact loads.
The union gives the **entire** set of sigma B codes able to match
some a. Removing one more implied colour leaves 256 possible
encoded loads. The C++ bitwise extraction is compared to full
direct physical fork computations for every B code on the first
200 C/D pairs, 51,200 exact witness checks.

The exact inverse is full on 99,081,230 pairs. On another 2,586 it
has strictly more than 240 points, so it intersects every old B
of cardinality at least 16. For the final 81 pairs, return to the
old B palette, take the tau closure of the available loads, and
check the remaining complement by cardinality, necessary B/C
occurrences on every marked role, or exact containment of all
candidate B profiles. The code independently checks the old
B-domain cardinality, tau closure and all local B/C occurrences
directly from all literal profiles before using these implications.
There are zero remaining cases, and no cut filter is involved.

## Exact limit of the stronger method

It is false that every right pair in the *whole* size-16 family
already gives all 256 inverse loads. The independent ordinary Lean
`InverseSixteenControl.lean` checks a concrete raw fixture
A=1993, C=581, D=708 by finite `decide`: exact missing B loads
are [112,120,240,248], yet not one remains after enforcing tau
closure on a real foe. This falsifies only the unconditional
arbitrary-single-load technique, not the physical flow conjecture
or the fixed A130 theorem. The fixture is independent of the fixed
A130 branch.

## Reproduction

Use `./replay.sh path/to/verified/profiles.txt` with GNU C++20 and
Lean 4.27. The catalogue is checked against SHA-256
`93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3`.
The default regenerates every exact input. The optional second
argument supplies a directory with already generated residual.txt,
profiles.txt and owners.txt, each validated against its frozen
SHA-256. Domain and anchor stages are always independently
regenerated and checked before the terminal. Source only. This is
a finite hand-proved reduction and exact C++ calculation with
ordinary Lean algebra/fixture checks, not a full kernel theorem
of the six-mark graph conjecture.
