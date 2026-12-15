# Marker 58: exact affine decoding with one genuine parity residual

Scope: the two live crossing-orbit representatives of mixed E41
W16/B12 5/7 focal-c9 marker 58, not terminal cardinality. The prior
complete crossing packet (SHA256
10e909ec629c9019ea2d7f477f8ff8774432639034154afdb8d536933a90c31e)
accounts for 13,544 expanded raw permutations; one u1 orbit lifts
to 24 crossings and one u3 orbit lifts to eight. Both exact
representatives are input verbatim from its log.

The facet-even-square sets have XOR D=dC and exactly
u=(32−|D|)/2 common squares. The lower facet must be a subset of D
plus exactly u outside squares. The necessary equations are the
existing affine Q7 cube-cocycle and diagonal-degree model (checked
also in ID63 decoder archive SHA256
04fdb67b0901c04501b765a02afa7c1f34587309532976b5b6cce40b3d7e9528).
Here every one of the 672 incidence columns is independently
rebuilt from literal cube-face/diagonal rows. Both targets are independently
recomputed from each literal vertex's crossing degree and marker
58's own anchors and lower-anchor balls, not another marker's RHS.

Modulo the span of the D columns, exhaust all 642 singleton
outside choices for u1, and all 208,335 first pairs of the 646
outside indices for u3 with indexed complement k>j; each valid
u3 combination has exactly one such split. Check both results
against the earlier direct decoder. The pair/singleton cap
220,000, hit cap 100, inside kernel cap 10 do not fire. The
tiny independent oracle checks 160 exhaustive synthetic triple
systems plus a deliberately capped example.

The u1 case is complete empty; u3 is complete with exactly one
outside solution, inside kernel dimension zero, and exactly
one legal full parity state for the representative. The lower
set, upper set and their three common squares are in decode.log.
The positive state is checked by all 1,792 literal full cube
cocycle constraints, exact size 41, odd diagonal weights (8,16),
and direct axis incidence (11,11,9,15,9,9,9,9), sum 82. Under
the proved boundary/geometry orbit actions, the unique legal
state over this crossing representative transports to one
over each of its eight expanded crossings. There is no assertion
of a 683-edge graph with this parity state. No terminal constraints
or candidate edge-set search was attempted.
