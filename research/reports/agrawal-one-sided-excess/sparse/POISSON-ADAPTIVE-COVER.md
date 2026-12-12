# Exact adaptive count grouping

Each of the 1,071 intensity intervals in the reduced cover requires bounds at 17 rates, for both signs. The original fixed rule used 845,871 count blocks in total. Allowing a separate radius and divisor for each interval gives 328,875 count blocks, approximately 61.1% fewer, on exactly the same interval endpoints. The exact integer replay accepted all 36,414 guards and its minimum margin was 54,726,966,432 at scale 2^56. An independent Python geometry check agreed on both row counts and verified no gaps.

The fallback tries eight rules in a fixed order. A coarser rule is used only after it passes both directed bounds at every retained rate. In particular, divisors 12 and 16 are not uniformly valid and cannot simply replace the checked fallback.

Build with `g++ -O3 -std=c++17 poisson-adaptive-block-cover.cpp -lgmpxx -lgmp -o cover` and run `./cover 16816 32768 < poisson-reduced-rates.tsv > replay.tsv`. Removing the final summary line gives `poisson-adaptive-block-cover.tsv` (SHA-256 `a54085c951d214f2d8f94ad2cf08ff3d355bbaa0ce539a8742e122020900b1e5`). The two extra fields of each interval are the selected radius multiplier and divisor. The source SHA-256 is `d441bdd3aa549aef168b2adc1ec5a108de2424bda3886a137f34ec2267077b04`.

This documents an external exact check and a row-count reduction, not a whole-census Lean replay or a general execution-time speedup. The tuned row constructor, prepared rows, and all numerical guards remain to be integrated and replayed in Lean.
