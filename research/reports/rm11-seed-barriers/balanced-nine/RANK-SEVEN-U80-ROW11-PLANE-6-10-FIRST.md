# Row 11: a smaller full census and 807 exact exclusions

Row 11 is the only unclosed row in the rank-seven, 31-point,
minimum-ten branch of Lou, Xu and Wang's [open problem](https://arxiv.org/html/2610.17897v2#S4).
The alternative plane (6,10) gives a complete census of 4,858
indexed profiles, compared with 17,980 in the default coordinates.
The projective partition changes: do not add the two censuses or
transfer individual profile exclusions between them.

The new plane has three identical normalized frequency targets
of weight 13 and a fourth of weight 9, allowing channel symmetry
and reuse of exact support banks. The explicit primal-dual audit
compares both coordinate systems against the same signed ten-point
short orbit and the same 48 frequency zeros. It verifies 32,768
binary character pairings. This is a change of coordinates, not
a new restriction on the physical candidates.

The first completed batch covers every profile at sizes 6
through 12 and at size 21: 807 total, of which 80 were eliminated
by the affine support bound and 727 by exact search. There were
6,844 nominal phase trials (all at size 21), zero compatible
projected signings and zero physical survivors. The remaining
sizes 13 through 20 are still in progress. No end-to-end Lean
proof or solution to the original problem is claimed.

Run `bash replay-rank7-row11-plane-6-10-first.sh ledger` to regenerate
the coverage or `verify` for selected cold replays; `full` repeats
every unscreened profile. Run
`python3 rank7-row11-plane-6-10-audit.py` to compare the coordinates.
