# Stronger ring-witness lower bound for every fixed archive budget

For the ideal cycle model with at most t arbitrary raw slots exposed
across the whole archive, put r=t−1≥2. At fixed r and n→∞, fixed-support
witness families have normalized liminf at least
```
1 − 1/(2r) + 1/(6r²) − 1/(6(r+1)²).
```
The key is that exactly r copies of a nonstandalone interval must have
pairwise disjoint extras, so two of those rows transfer each companion
run's length deficit into a gap in the other row. A length-adaptive
charge adds the strictly positive last two terms to the old capacity
lower bound. The total small-run charge is O_{r,η}(n) when r and the
proof cutoff η are fixed. This is not uniform in a growing r, not an
exact constant, not a KEM, and not a Lean proof.

Cold controls: 12,917 literal extra-set hitting cases, 70,668 ordered
gap inequalities inside exact-r disjoint families, and 4,032 exact
rational checks. The original three-slot proof/archive is unchanged.
