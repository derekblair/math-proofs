# Complete loop-(4,2) scope for nine fixed colors

The five cold-replayed packets cover all 38 skeletons and all 8,024
free marked representatives in this single loop profile, across the
two-triangle and six-cycle projections. They do not cover the other
nine-fixed-color loop profiles or establish plane existence.

After replaying the sibling packets, verify the exact disjoint
per-skeleton join:

```sh
python3 join-loop42.py CENSUS.log \
  ../pp12-k6-nine-fixed-loop42-same-triangle/INDEPENDENT.log \
  ../pp12-k6-nine-fixed-loop42-split-triangles/INDEPENDENT.log \
  ../pp12-k6-nine-fixed-loop42-six-cycle-opposite/INDEPENDENT.log \
  ../pp12-k6-nine-fixed-loop42-six-cycle-adjacent/INDEPENDENT.log \
  INDEPENDENT.log | cmp - JOIN.log
```
