# A 33-point ten-cut has short affine rank at least six

The [ten-correction rank bound](RANK-EIGHT-D158-TEN-CORRECTIONS-RANK-AT-LEAST-FIVE.md) reduces a ten-cut in the 33-point distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4) to ranks five, six and seven. Here the rank-five option is excluded by exact integer checks.

Among 239,200 normalized affine-basis presentations, the scalar and joint moments retain one rank-five short spectrum histogram; its 15 presentations form one signed relation class. The lift of its centered ternary row has weight 44, and all ten corrections are required. Thus no local correction may lie outside its support. Enumerate the exact XOR buckets of the ordered half-subsets, reduce by the actual short-row stabilizer, apply necessary Fourier bitsets and then all scalar and signed checks. The 753,887 joined pairs give 133,814 scalar passes and 61,894 rank-six quadratic phases, but **no signed pins**.

Decode and unpack the [source replay](w136-m33-min10-r5-0522.tar.gz.b64), then run `bash replay.sh`. The [fresh terminal](w136-m33-min10-r5-0522-terminal.log) reproduces the counts. Ranks six and seven, the ten-cut overall, and the original conjecture remain open. No Lean check or priority claim is made.
