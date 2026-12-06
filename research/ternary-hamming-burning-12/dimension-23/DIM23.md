# The burning number of H(23,3) is 17

This exact finite calculation extends the dimension range beyond the values tabulated through 22 in [HB13](https://ideosphere.ai/papers/hamming-burn). It is not a Lean lower-bound proof or a general solution. The dimension-18 note gives the normal form and the exact one-centre intersection algorithm; here the fourth ball alone suffices after the same normalization.

Three constant words cover at round 17: the radii 16,15,14 would leave a missed word with at most 6,7,8 occurrences of the three symbols, totaling at most 21 rather than 23.

For the lower bound, the first three balls of a proposed length-16 cover have radii 15,14,13, so the missed-word match caps are 7,8,9. Run the exact match-count DP for every one of 17,550 triples, one for each profile of the five coordinate types. All but 724 have more than the remaining volume 17,135,548,241 (radii 12 through 0). For each of these 724, exact fourth-centre histogram enumeration computes the maximum possible number of previously missed words covered by a radius-12 ball. Every remainder after four balls is at least **7,281,350,648**, strictly greater than the combined volume **7,073,861,382** of radii 11 through 0. This rules out a length-16 cover.

The C++ enumerates 362,987 histogram shapes; it also evaluates a fifth-ball bound, which is unnecessary for the argument. The independent Python dictionary DP agrees on the complete set of 724 surviving first-three residues. Independently formulated contingency sums agree on both one-centre maxima for the full-distinct profile, which attains the minimum four-ball lower bound.

```sh
sha256sum -c DIM23-SHA256SUMS
g++ -std=c++17 -O3 -Wall -Wextra -DDIM=23 scout.cpp -o prove23
./prove23 > replay.out
diff -u H23-SCOUT.log replay.out
python3 three.py 23 > three.out
diff -u H23-THREE.log three.out
python3 audit.py 23
```
