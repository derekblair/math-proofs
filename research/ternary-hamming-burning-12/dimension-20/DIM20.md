# The burning number of H(20,3) is 15

This exact finite result settles the dimension-20 case in the [HB13 frontier](https://ideosphere.ai/papers/hamming-burn). The all-dimension conjecture is not decided. See the dimension-18 proof for the definition of burning by successively smaller balls and the exact histogram computation reused here.

**Upper bound:** three constant words have radii 14, 13, and 12 at round 15. A word outside all three has at most 5, 6, and 7 occurrences of the three symbols; their total is at most 18 rather than 20.

**Lower bound:** in a proposed length-14 cover the first three radii are 13, 12, 11, so the first-three match caps for uncovered words are 6, 7, 8. Across all 10,626 normalized triple profiles only 52 leave at most 513,619,203 words, the total volume of remaining balls (radii 10 through 0). For each of these 52, exact histogram counting maximizes the intersection with any possible radius-10 ball. After subtracting that maximum, every profile still leaves at least **307,461,693** words, exceeding the combined volume **193,198,450** of radii 9 through 0. No length-14 cover exists. The C++ computes a separate optional radius-9 maximum as well; it is not needed for this lower bound.

## Reproduce

```sh
sha256sum -c DIM20-SHA256SUMS
g++ -std=c++17 -O3 -Wall -Wextra -DDIM=20 prove2021.cpp -o prove20
./prove20 > replay.out
diff -u H20-SCOUT.log replay.out
python3 three.py 20 > three.out
diff -u H20-THREE.log three.out
python3 audit.py 20
python3 independent20.py > independent.out
diff -u H20-INDEPENDENT.log independent.out
```

Python checks all 52 exact radius-10 maxima independently of the C++ prefix-table implementation. NumPy is used only for exact integer vector sums. No Lean proof is claimed for this dimension.
