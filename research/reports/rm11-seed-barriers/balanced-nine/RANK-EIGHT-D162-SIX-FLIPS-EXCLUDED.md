# Six flips are impossible at rank-eight half-distance 162

This excludes the six-flip branch in both remaining rank-eight
profiles for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
At this distance only eight and ten flips remain. This is a written
reduction with exact finite checks, not a Lean proof or a resolution
of the unrestricted problem.

At six flips, the [affine-code moment bound](RANK-EIGHT-D162-FEW-FLIPS-FORCED-UNPAIRED.md)
forces an unpaired direction of smaller size at most 12. All sizes
below nine are already excluded. The
[deficient-rank calculation](RANK-EIGHT-D162-SIX-FLIP-DEFICIENT-SIDES-EXCLUDED.md)
gives no deficient side of sizes 9 through 12. The full-rank
nine-point local bound and its six-term sign-pin replay are
[independent of the opposite size](RANK-EIGHT-D166-SIX-FLIP-LOW-RANK-EXCLUSIONS.md),
so they apply here. Only full-rank sizes 10, 11 and 12 remain.

Apply the [integer Walsh and opposite-radical-mean checks](RANK-EIGHT-D162-FOUR-FLIPS-EXCLUDED.md)
with six unpaired flips. The opposite spectral sizes are 21, 20,
and 19. The scalar prefilter produces 95, 825, and 21,855 signed
rows respectively. Every row fails an exact necessary condition.

The size-12 joined replay checked 21,846 rows directly and treated
nine by explicit signed-affine equivalence to checked rows. After
these equivalences the totals are 34,057,531 scalar correction
sets, 27,936,768 rank-six phases, 6,682,403 pin passes, and 2,085,669
correlation-budget passes. There were no opposite mean matches.

For exact acceleration on the hard size-12 shapes, attach a
last-four-dimensional affine relation-column label to each
spectral point. An invertible map on relation labels that
matches label multiplicities gives a permutation of the
points preserving the whole affine relation code. Permute
within equal-label fibers and keep the maps preserving the
spectral signs up to an affine character. These induce affine
maps on spatial correction locations, preserving every
condition in the replay. For instance the all-positive extra
columns (21,70,24,96) have 128 such spatial maps: 160 budget
passes at k=3 and 15,056 at k=5 reduce to 4 and 138
representatives. Both representative checks give zero means.

A complete direct replay needs no symmetry helper (it may take
longer). The opposite support size is 31−(8+e).

```sh
c++ -O3 -std=c++20 rank-eight-d164-s12-s13-small-corr-shapes.cpp -o /tmp/shapes
c++ -O3 -std=c++20 rank-eight-d162-short-means-count-prune.cpp -o /tmp/short
for e in 2 3 4; do
  /tmp/shapes "$e" 6 > "/tmp/w6-$e.rows"
  /tmp/short "$e" 6 "$((23-e))" < "/tmp/w6-$e.rows"
done
```

For the displayed size-12 shape, generate its spatial maps with
`python3 rank-eight-d162-short-shape-matroid.py 21 70 24 96 > /tmp/maps`.
Compile `rank-eight-d162-short-means-matroid-orbits.cpp` and run
it with arguments `4 6 19 /tmp/maps`, reading the lines
`21 70 24 96 1 1 1 1 3` and `21 70 24 96 1 1 1 1 5` separately.
