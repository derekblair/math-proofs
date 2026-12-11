# The last thirteen-active slot at count 17 is excluded

For [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the slot `(q,p,a,z,h)=(1,13,0,79,0)` in the 25-point, affine-rank-eight,
weight-136, half-distance-158 branch has no extension. This exhausts
all normalized thirteen-active slots at count 17. Other active counts
and the full conjecture remain open. The verification is external,
not a Lean certificate.

The inactive bank has 840 attained rows and eight fixed representatives.
All 3,091 shard seals account for 3,161,532 exact affine-parity branches.
Both opposite-side implementations reject all 5,250 local pins at
quota one. The separate audit recounts this quota and checks 256 direct
Walsh controls.

Concatenate [part 0](m25-r7-k17-last-thirteen-part-00) and
[part 1](m25-r7-k17-last-thirteen-part-01), then base64-decode.
Gzip SHA-256: `9df741db3d94f340aa62eb19a939c160b3c9236ae863297b66d980e15d3721c5`.
Run `bash replay.sh` after extraction. The live stages completed;
a separate complete extracted replay has not been performed.
