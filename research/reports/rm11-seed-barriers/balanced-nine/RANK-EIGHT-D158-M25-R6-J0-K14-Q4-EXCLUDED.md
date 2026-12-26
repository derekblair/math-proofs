# Rank-six class-zero count fourteen, quota four excluded

No rank-six class-zero short side of size 14 with exactly four
occupied centered-zero sites remains in the minimum-cut-eight,
25-point, weight-136, half-distance-158 chart. This is a restricted
exact computation and scalar contradiction, not a Lean certificate
or a solution to the balanced-nine nonlinearity problem. The
count-fourteen quotas 1, 2 and 3 remain open in this chart.

## Modes and the hard exception

The quotient mode screen for opposite threshold 26 has 46 canonical
modes, all interior. The indexed paired-palette join and literal
sheet lift completed for 45 modes. One mode had an unsealed search,
so it is excluded instead using a pointwise energy certificate.

In that last mode the active count is 14, its zero quota is four and
the direction is z=61 with affine phase h=0. Let c be the half-paired
correction Walsh coefficient, one even integer in [-14,14] per
paired position. If the palette condition holds, the two coefficients
A_y-3c and A_(y xor 61)-3c must share a palette sign s in {-1,1}.
Here the positive palette is {6,-2,-10,-18}, and the negative
palette is its negation. The energy and correlation identities
give sum(c^2)=896 and sum(sc)=112 across the 64 pairs. Thus
sum(c^2-4sc)=448.

For each pair the attached short script checks the 15 possible c
values. The four (6,30) or (30,6) pairs each force c^2-4sc >= 32.
The 32 (0,0) pairs each force c^2-4sc >= 12. The other 28
pairs each force c^2-4sc >= 0. This gives a lower bound of 512,
contradicting 448. The script reconstructs each row directly from
the frozen class-zero Walsh base; it does not use outputs from the
timed-out search.

## Final independent replay

The other 45 modes yield 1,148,736 signed pins. Direct exact
integer-character evaluation checked every pin. Independent
signed orbit re-expansion matched all raw pins to 16,284 distinct
orbit representatives. The optimized and plain opposite solvers
agreed on all 16 shards: 16,284 tests, zero completions. The
plain implementation omits optional pruning but still shares the
underlying mathematical reduction. The attached ledger separates
the 45 enumerated modes from the scalar exception.

## Reproduce

Use the prior count-eighteen archive for the base and shared
lift, orbit and opposite tools. Use the earlier count-fourteen
quota-zero handoff for the independent direct and signed-orbit
audit sources, and the count-twelve replay for the linear group.
Strip the m25-r6- filename prefix from scripts and source files.
Compile C++20 sources with -O3 -mpopcnt. Run:

1. Install the supplied mode ledger as k14-q4-generic-jobs.tsv.
2. Run bash run-rank-six-quota-coupled.sh 14 4 46. The known
   last mode may time out; it must not be counted as searched.
3. Run python3 audit-k14-q4-last-mode.py tree/case-6-0.base,
   then bash gather-k14-q4.sh and bash run-k14-q4-final.sh.

For a fast terminal-only replay, decode the four numbered base64
parts separately to binary and concatenate in order, then use
xz -dc. Decode the resultant table using
python3 k14-q4-bank-codec.py decode <binary-table> <orbit.pins>.
When replaying only the terminal opposite stage, pass that pin
file to both solvers rather than claiming raw-pin coverage.

Compressed SHA-256:
`548e307f0555d3df61df0ee53853c1e2ac9985ea853dcb3bbadaee37afca92ef`.
Decoded text SHA-256:
`d07f0f9e9308ca7fc8feeeb2b5dc4081e6a8ec4ee4b20a0d781b7d17fc5f0973`.
