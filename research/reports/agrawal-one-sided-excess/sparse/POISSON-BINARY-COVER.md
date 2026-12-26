# Complete external binary-grid Poisson cover

This exact replay changes only the exponential approximation and the implementation of large-count mode envelopes. The kernel-checked binary-grid pilot is documented in POISSON-LEAN-FAST-PILOT.md.

Build `poisson-binary-cover.cpp` with `g++ -std=c++17 -O3 poisson-binary-cover.cpp -lgmpxx -lgmp -o replay`. Generate the existing tilt input using `python3 poisson-binary-rates.py > rates.tsv` (or provide the identical 17-line rates fixture; SHA-256 `dfacf07c0bbabcf734a4b3caad146023109dcbbd64175d47e665f35584130d85`). Run `./replay 32768 65536 < rates.tsv`. All arithmetic relevant to acceptance is exact integer or directed integer arithmetic.

Result: 1,847 accepted adjoining intervals covering every q from 1/64 to 32768, 3,693 interval attempts, and 62,798 final signed checks. Minimum positive integer slack was 193160811768 in scale 2^56. The recorded interval endpoints in `poisson-binary-cover-ends.tsv` use ticks of 1/1024 and have SHA-256 `2bab0f4cc86034875d5742b314b79a8a7fa223e2ba2da4ae9d6959b96986b53a`. The source digest is `e356b55996e2db309679e1d865a291f5da2a471374b18982d4fba34baa88a9ed`. The endpoints were independently checked for strict increase, exact adjacency and the two required boundary ticks.

This confirms the faster grid externally. The complete list of interval guards has not been checked by the Lean kernel.
