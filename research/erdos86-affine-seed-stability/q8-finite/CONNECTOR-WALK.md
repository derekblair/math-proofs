# Closure under exact maximum-connector changes

Starting with the 49 labelled published/gauge 682-edge witnesses in
RADIUS9.md, changing any one direction's connector, fixing the two
facets, and keeping or increasing the edge count reaches exactly 50
labelled graphs altogether. One is the new non-odd witness. There
are two directed nontrivial moves, the forward and reverse exchange
between it and a single seed. No 683 arises in this component search.

For each pair of fixed facets, choose any maximum matching M of their
intersection, using augmenting paths. A minimum cover must contain
exactly one endpoint of each matched edge and no unmatched vertex,
since the matched edges are disjoint and their number is already the
minimum cover size. Use a Boolean variable p_i for each matched edge,
true when the left endpoint is in the cover. An intersection edge
from matched left i to matched right j imposes p_j ⇒ p_i. An
unmatched left endpoint forces its neighbor's right side into the
cover; an unmatched right endpoint analogously forces its neighbor's
left side. The search propagates both values through these implications
and branches both ways on each remaining variable. This is complete
for minimum covers, including many possible covers for the same matching.
The complements give all maximum connector independent sets.

    python gauge_components.py
    python connector_walk.py

The run below the safety cap ends with an empty work queue. Each move
is checked against every literal square. This closure is not a
classification of arbitrary 682-edge graphs.

For the new non-odd seed, radius_general.cpp also gives negative
strict-improvement searches with arbitrary additions up to radius nine:
it uses only one-missing-edge blocking squares, so its relaxed
condition does not require the seed to be odd-square.

    python - <<'PY' > NONODD.in
    import json
    s=json.load(open('NONODD-682.json'))
    print(1,len(s))
    for e in s: print(*e)
    PY
    g++ -O3 -std=c++20 radius_general.cpp -o radius_general
    for r in 5 7 8 9; do ./radius_general "$r" < NONODD.in; done
