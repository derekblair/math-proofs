# An explicit large-spoke rule for one previously unresolved Petersen residue class

The companion [pumping proof](PUMPING.md) establishes this rule at all orders for the (b=20, a ≡ 31 mod 40) class identified in [Kao v1.18.0, §9.4](https://raw.githubusercontent.com/koolkao/gillibert-fair-traversal-abelian/main/NOTE.md). It does not extend the *complete* all-pairs cutoff beyond 10,000. The new rule uses neither random search nor a per-instance choice of switch. The checker verifies all 13 representatives (31 ≤ a ≤ 511), with rim lengths from 1,361 to 261,521.

Let (m=a^2+400, k=-a/20 mod m, P(i,j)=i+jk mod m). The graph uses both signs of (k), so this signed choice agrees with the normalized jump. In fact (20k=11m-a) for this residue class. Omit the spokes indexed by (-a,…,-1) and by the four vertical dominoes starting at ((-2,13),(1,12),(-2,7),(1,6)), where a domino is ({P(i,j),P(i,j+1)}). Require the two outer endpoints (P(0,17)), (P(-1,3)). On each rim take the unique (0/1) edge solution to the resulting degree sums, checked via (e_{
m next}=d_{
m rim}-e_{
m prev}) and cyclic closure. For the checked cases the seed incoming edge at index (-1) is 1 on both rims.

In the resulting graph alternate along the following length-12 cycle, with (O) and (I) distinguishing the two rims. Replace its selected edges by its unselected edges:

```text
O(-1,-1), O(0,-1), I(0,-1), I(0,-2), I(0,-3), I(0,-4),
O(0,-4), O(-1,-4), I(-1,-4), I(-1,-3), I(-1,-2), I(-1,-1).
```

The switch removes four further spokes, leaving (h=m-a-12). The checker reconstructs the path in Python, confirms the switch alternates and preserves degrees, then calls the independent path checker to validate every vertex, edge, spoke, and the threshold (3h≥ 2m-1). At (a=511), the normalized jump is 117,710 and the path uses 260,998 spokes. The averaging argument in [PROOF.md](PROOF.md) then gives fair traversal for each checked representative.

```sh
python residue31_rule.py 511
```

A [uniform local proof](LOCAL-PROOF.md) establishes the rim recurrences, switch alternation, and exact degrees for every representative. The ladder and cap contractions plus the fixed strip transfer prove connectedness for all representatives. No Lean verification is claimed.

A [linear-size quotient](LADDER-QUOTIENT.md) now certifies connectedness for all 61 representatives through (a=2,431), and separately for (a=10,031), without materializing the quadratic-size graph. This increases verification within the single residue class only.
