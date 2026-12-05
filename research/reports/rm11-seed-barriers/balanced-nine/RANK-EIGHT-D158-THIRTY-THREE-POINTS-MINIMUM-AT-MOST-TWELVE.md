# Every 33-point binary affine spectrum has a cut of size at most twelve

This excludes minimum cuts of size thirteen or more at 33 spectral points in the weight-136, rank-eight, distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). It is an unsigned bound on every set of 33 distinct points of affine rank eight, not a Lean verification or a solution of the original problem.

The sum of squares of all 256 Walsh coefficients of the point indicator is 256·33. If every nonconstant affine cut has smaller side at least fourteen, all 255 nonzero-direction coefficients have magnitude at most five. But 33²+255·25<256·33. Thus it suffices to rule out minimum cut thirteen.

Choose such a cut and identify the two tangent halves with the seven-dimensional space. Call their unsigned Walsh values U(y) and V(y) for the 13- and 20-point sides. For each nonzero y the two ambient lifts imply `|U(y)|+|V(y)|≤7`. In particular |U|≤7 gives full short affine rank seven and minimum distance at least three for its binary [13,8] affine evaluation code. Its [13,5] dual relation code has even weights and no weight two because the short points are distinct. The minimum distance at least three also requires its generator columns to be nonzero and distinct. The exact [13-site relation catalogue](RANK-EIGHT-D158-THIRTY-SEVEN-POINTS-ONLY-FOURTEEN.md) has 241 unsigned classes, of which exactly ten meet these two column restrictions.

Let t be the XOR of the 20 opposite points. The evaluation weight at y has parity y·t. Since V(y)=20−2 times that weight, a direction with |U|=7 forces V=0 and then y·t=0. When t=0, all nonzero V values have magnitude at most four by their residue modulo four, inconsistent with 128·20>20²+127·16.

For nonzero t, among nonzero directions on the even side y·t=0 let e count those with |V|=4. Among the 64 odd directions let o count those with |V|=6; all the others have |V|=2. Orthogonality of Walsh characters gives
`20²+16e+36o+4(64−o)=128·20`, hence `e+2o=119`.

For every one of the ten short shapes, test each nonzero t annihilating all directions with |U|=7. The bound on e is the number of even directions with 7−|U|≥4; the bound on o is the number of odd directions with 7−|U|≥6. Six shapes allow no nonzero t in the first place. For the other four shapes, the maxima of the combined bound e+2o are 101, 89, 101 and 89, respectively, strictly below 119. Thus no shape has an opposite completion even before signs or local corrections are considered.

The [exact source](w136-d158-m33-top13-parity-0455.tar.gz.b64) regenerates the unsigned relation catalogue and computes the [ten checks](w136-d158-m33-top13-parity-0455.log). Decode and extract, then run `bash replay.sh` using Bash, Python 3 and C++20. Together with the [smaller-cut exclusions](RANK-EIGHT-D158-THIRTY-THREE-POINTS-MINIMUM-AT-LEAST-NINE.md), the branch at size 33 still needs cuts nine through twelve. No priority or sharpness claim is made for this unsigned bound.
