# Complete two-triangle projection with nine fixed matching colors

The exact disjoint union comparison covers 53 normalized skeletons and
all 6,609 free marked cases whose projection is two triangles. Its five
families are the one-color six-loop case (26), the two loop-(4,2) cases
(296 and 792), and the two loop-(2,2,2) cases (2,940 and 2,555). This is
about a local necessary structure only, not arbitrary projections or
plane existence.

After each of the five source packets passes replay, verify disjointness
and equality of all per-skeleton counts to the primary census here:

```sh
python3 join-projected-c33.py CENSUS.log \
  ../pp12-k6-nine-fixed-single-loop/INDEPENDENT.log \
  ../pp12-k6-nine-fixed-loop42-same-triangle/INDEPENDENT.log \
  ../pp12-k6-nine-fixed-loop42-split-triangles/INDEPENDENT.log \
  INDEPENDENT.log \
  ../pp12-k6-nine-fixed-loop222-two-triangles-three-crossings/INDEPENDENT.log | cmp - PROJECTED.log
```
