# Withdrawn: arithmetic audit hold

This packet is not a valid global certificate for 0.22170. Two transposed branches recover the cube base, which need not be squarefree. Arguments in the dispatcher and its supporting notes use squarefreeness. The exact tape replays the stated inequalities, not this missing arithmetic hypothesis. The last unaffected exponent is 0.22180. The original report follows for audit only; do not cite it as a proved bound.

# O_epsilon(X^(2217/10000+epsilon)) exact deterministic cubefull-pair listing

The preceding 1109/5000 (=0.22180) proved exponent is lowered to
2217/10000 (=0.22170) for the same model: list every pair of consecutive
positive cubefull integers both <=X, with deterministic bit work
O_epsilon(X^(2217/10000+epsilon)) for every epsilon>0. This change neither
finds a pair nor proves none exist. The new analytic rules and exact
rational finite closure are not formalized in Lean.

The pinned predecessor source is cubefull-22180-source.tar.gz, SHA-256
af778f0aa53451daae5ae4390340f9098d8e4a9ef4ea23aa801b5b24f2cc9f9d on
derekblair/math-proofs PR #285 head dc4fbff7713c105cf3a398c79b95da0bfa3121b1.
For this extension read TWO-SHAPES.md. The only changed dispatcher
branches are high, opposite coincident original-axis events. The new
cases isolate the second possible high shape and apply the existing
p-adic recovery in the swapped coordinate order. Both selected high
shapes now use the proven p-unit below-full-contact short-mass discount.

Run ./run.sh with Python 3 and no network or third-party packages
required. The proposer (optional, for rebuilding the tapes) needs
SciPy, but supplies no accepted certificate on its own: the independent
verifier checks strict exact rational Farkas witnesses and consumes
every query in each tape. Results across all 12 cases: 162,811 queries,
139,621 exact strict cuts, 316 cells, max depth 22, common positive
face thickness 77/160000. Included tests cover 139,440 signed planted
coefficient fixtures, 2,266,060 exhaustive modular inputs across 268
polynomial fixtures, 144 valuation patterns and 12 exact controls for
both high degree thresholds and endpoint wiring. Those fixtures are
not examples of actual consecutive cubefull pairs.

Prior art: Blomer–Schöbel, *Twins of powerful numbers* (2013), DOI
10.7169/facm/2013.49.2.12 (p. 355), gives exponent 105/394 for a count
of pairs, not a deterministic listing bit-time theorem. The exact
same-model comparator claimed here is our own pinned .22180 bound;
no world-priority claim is needed. Nothing in this packet concerns
the different problem of mixed squarefull/cubefull pairs, or the
third-shape follow-up.
