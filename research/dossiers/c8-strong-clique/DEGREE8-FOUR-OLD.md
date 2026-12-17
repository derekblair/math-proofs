# Degree 8: four old vertices

The main reduction is in [DEGREE8-PARTIAL.md](DEGREE8-PARTIAL.md).
This case, d=3, now excludes a violation by exact finite
checks on projected graphs. It is not Lean verification.

At least 36 H-edges are needed, so the interior edge floor
is C=4. The positive components of H[I] have index sum at
most three. A single triangle cannot meet the floor.
J5 plus a triangle, and three triangles, are already
excluded by the split tests in DEGREE9-PARTIAL and
DEGREE10-PARTIAL. The remaining possibilities are one
connected factor-critical J5, two triangles, or one
connected factor-critical J7. The census finds nine
order-five charts and 416 order-seven charts. The two
triangles have a single chart. Isolated vertices need no
separate labels.

Use the exact edge identity
|E(H)|=32+C-m-b-sum r_x. Enumerate all old ambient charts,
all their possible retained old H-edge subsets and all
padded slack vectors of total C-4-m-b. For each J chart,
old x must have at least 8-d_M(x)-r_x H-neighbors outside U.
Keep its actual J contacts and test the remaining necessary
peripheral stock, as well as the missing-pair and two-root
rules from DEGREE8-PARTIAL. These require only the
existence of the appropriate local projected subgraph,
not a single placement simultaneously certified for each
old and each pair.

If an order-seven J has at least 13 edges, no H-edge is
disjoint from J, by the existing seven-port exclusion.
Thus H[U] is empty and every exterior H-neighbor of each
old lies in J. In this case require its ambient J-contact
row to meet the full padded lower bound and do not assign
any H petals. The earlier rooted hereditary checker is
applicable to a connected factor-critical interior chart
as a restriction of H, where strong adjacency survives.

All 426 chart tests return zero survivors. Before the matching reduction, at degree eight,
only d=0 and d=1 with an interior triangle remain. The
[matching reduction](DEGREE8-MATCHING.md) closes both.

## Replay

```sh
c++ -O3 -std=c++17 four_old_degree8.cpp -o /tmp/c8-4old
c++ -O3 -std=c++17 component_degree8_middle.cpp -o /tmp/c8-mid
python3 factor_critical_five_degree8.py | /tmp/c8-4old 5
printf 'FC 6 6 5 3 48 40 24\n' | /tmp/c8-4old 6
/tmp/c8-mid 3 7 | /tmp/c8-4old 7
```

[Exact output](degree8-four-old.log).
