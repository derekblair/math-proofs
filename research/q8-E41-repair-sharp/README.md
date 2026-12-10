# The Q8 repair radii 13 and 11 are sharp at weight 41

The universal repair-radius upper bound for a 41-defect square cocycle in Q8 is exactly 13 in the worst case. When some coordinate crosses exactly nine defective squares, the sharp worst-case bound is 11. Two explicit edge sets produce weight-41 cocycles attaining these bounds. The independent certificate minimizes over all possibly improving cuts using the exact small-shore bound: it checks 3,213 shores on the support of the first edge set and 469 on the second, with no positive savings.

The second example has a nine-crossing axis but its smallest crossing count is seven. It does not prove sharpness under the additional constraint that every axis has at least nine crossings. Neither fixture is a 683-edge C4-free graph, and the [published 682–683 range](https://arxiv.org/abs/2611.27284v2) remains open. Not Lean-verified.

Source SHA-256: `240b003dbb5c069f948cd9cabddb1fecab8b91ad136f8f19934e93c9d4adee07`. Extract and run `sha256sum -c SOURCE-sharp.sha256`, `bash replay.sh`, and `python3 sharp_fixture.py | cmp - SHARP.log`.
