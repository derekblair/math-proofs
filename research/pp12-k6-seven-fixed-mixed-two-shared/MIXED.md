# Complete mixed support-pair exclusion for seven fixed matching colors

The mixed support shape means that one moved color orbit projects onto
a six-cycle and the other onto two disjoint triangles. There are exactly
three unordered support-pair orbits up to the six-block permutations.
After each exact source packet passes its own replay, run:

```sh
python3 mixed-join.py \
  ../pp12-k6-seven-fixed-mixed-4-shared \
  . \
  ../pp12-k6-seven-fixed-mixed-disjoint | cmp - MIXED-JOIN.log
```

The receipts cover 57, 142 and 107 skeletons, respectively. Both exact
rooted solvers exclude all 40,178 free cases across those 306 skeletons.
This completes mixed supports within the local seven-fixed-color model.
Identical six-cycles and both-double-triangle supports were handled
separately. The nine distinct six-cycle/six-cycle support orbits and
general order-12 plane existence remain open. No Lean proof is claimed.
