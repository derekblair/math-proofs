# All 11 quota-zero four- and five-active count-13 slots excluded

Exact external computation excludes all eleven normalized slots with
no corrections at chart zeros and four or five active sites. The scope
is the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

There are five four-active slots and six five-active slots. Across all
eleven, the active-half enumeration gives 489 rooted representatives,
146,835 canonical phases and 172,978 lift branches. Two phase
enumerations agree on a fixed-row control in each nonempty slot.
The audit finds 22,737 pins, checks 2,665 by direct Walsh transforms,
and independently recounts the opposite quotas. Both opposite-side
implementations return zero live pins in 36,661 calls each.

The [earlier count-13 batches](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P9-THIRD.md)
and this one exclude 136 of 266 representatives. Other quotas and other
active counts remain open. This is exact external computation, not a
Lean proof or a solution of the full open problem.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`51b9f78f766461c96612670ab8aef7ad34a390404695a110b7c7a8655a4bb4ae`.
Extract and run `bash replay.sh` using Python 3 and a C++20 compiler.
The live audit passed; a fresh replay from the archive is pending.

- [Part 00](m25-r7-k13-p4p5-q0-1322-part-00)

- [Part 01](m25-r7-k13-p4p5-q0-1322-part-01)

- [Part 02](m25-r7-k13-p4p5-q0-1322-part-02)

- [Part 03](m25-r7-k13-p4p5-q0-1322-part-03)
