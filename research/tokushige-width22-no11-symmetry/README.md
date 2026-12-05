# Exact symmetry reduction for the width-22 no-11 search

After normalizing the anchor rows, swapping the anchors and negating the labels reflects each local difference key. For equal retained widths, the independent change that swaps the two retained fibers generates a four-element action. Both preserve all difference-bin bounds and literal balanced-block witnesses. The current roster falls from 27,300 keys to 12,080 exact orbits. Summed retained-prefix cardinalities drop from 354,136,136,560 across all keys to 165,195,533,155 across the canonical representatives, before applying existing certificates. These are exact work-accounting totals for the prior retained scanner, not running times or counts of admissible full arrays.

The inherited retained-only certificates and the three new pilots together cover 655 orbits (1,744 keys). Another 436 orbits have compatible earlier-width residual data but still need current-width completion; they are not counted as proved. The separate size-11 branch is not covered.

There is also a separate exact classifier for hidden fibers with two positions: split each anchor-balanced six into two perfect matchings and look only for complementary typed triples. It agrees with literal mark enumeration on 120 small controls. This classifier does not exclude every two-position fiber.

Archive SHA-256: `c3c15e55941a88a063c74d29fdaa8b9d93fef024eb97cf48dbbe7c7577ba0c88`. Unpack and run `sha256sum -c SOURCE.sha256`, then from the `toku22-structural-worker` directory run `python3 orbits.py | cmp - ORBITS.log`, `python3 coverage.py | cmp - COVERAGE.log`, and `python3 check_small.py | cmp - TINY-CONTROL.log`. This is a research reduction and exact audit, not a Lean proof or new first-six cutoff.
