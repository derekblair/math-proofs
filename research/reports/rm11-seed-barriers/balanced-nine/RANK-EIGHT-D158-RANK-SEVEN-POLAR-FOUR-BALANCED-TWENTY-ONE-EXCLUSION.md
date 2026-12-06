# Twenty-one singletons are impossible in the balanced rank-four case

This excludes $s=21$ and restricted quadratic weight 64
in the seven-dimensional, restricted-polar-rank-four case
of the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The proof is an exact finite reduction, not yet checked in
Lean. It does not exclude restricted quadratic weight 48
or settle the original problem.

The [pair parity reduction](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-TWENTY-ONE-PARITY.md)
forces the saturated exterior: $H$ has sixteen unit
amplitudes on $C$ and twelve amplitude-two sites $O$ outside.
In coordinates with $C$ the zero sheet, put $B$ equal to
the sign difference set of $H$ and its bent phase $L$.
For $|B|=8$ the centered spatial vector is
$1_{O\cup B}+2,1_D$. For $|B|=10$ it is
$1_{O\cup B}+2,1_D-2\delta_t$, where the zero site is
the retained anchor $t\in B$. In particular $O\cup B$
has XOR zero, and its binary Gram matrix must have polar
image exactly parallel to $C$.

## Finite test

The [cubic-plus-flat intake](RANK-EIGHT-D158-RANK-SEVEN-QUARTIC-EXTERIOR-NORMAL-FORMS.md)
includes all 90,469 rows with saturated amplitudes before
the subsequent phase and occupancy tests. Normalize the
affine plane and take all 896 bent sign phases. It suffices
to retain the signed interior mask and the unsigned
outer set: translation moves the origin anchor, and a
character multiplying both signs cancels in their
difference set. After quotient occupancy, XOR, and Gram
tests there are 698,836 distinct normalized support
pairs of the first type and 421,444 of the second.

For each support pair, enumerate every nonzero radical
digit $b$ and every possible deficit frequency $a$ in
the eight-lift quotient. The seven-element list of
defects and the common-XOR rule are exactly those in the
parity reduction. The quotient masses fix the doubleton
counts on every outer sheet. Take all six distinct
doubletons of those counts disjoint from the singletons,
every allowed tangent linear phase, and all possible
anchors $t$ when $|B|=10$. For the case $|B|=8$ the
centered data and tangent phase are independent of the
unoccupied anchor, so forgetting it is safe.

The checker first matches the four pairs of sheets at
every tangent frequency in the digit-one lifts. For
each such frequency either exactly one pair has
magnitude four, or all four pairs have magnitude two
with odd negative parity. These are the exact
four-site inverse Walsh spectra for four values
of magnitude four. The checker combines that test with
the XOR equation for the tangent phase. It then evaluates
the centered spectrum on every lift, checking digit-zero
values $0,\pm8$, and the exact zero budget (7 or 3 as
appropriate).

The complete first pass covered **1,120,280** support
pairs in **1,956** outer groups. It found **42,126,336**
matches to the digit-one and XOR tests, and **none**
satisfies the remaining exact spectrum and zero budget.
The [first-pass log](w136-rank7-r4-balanced-twenty-one-1224-terminal.log)
records the full group range. The
[source archive](w136-rank7-r4-balanced-twenty-one-1224.tar.gz.b64)
regenerates the intake from the public cubic table's
prepared input, reruns the exact matching, and also
includes a separate final-magnitude test. The complete
first-pass result above uses the full signed Walsh check,
not the separate test.

With weight 80 ruled out by the moment identity,
only restricted weight 48 can still support twenty-one
singletons at polar rank four. Lower singleton counts
are not decided here.
