# Cold replay of the weighted-support rank extension
 
The proof gives an exact signed K5 counting algorithm for low composite
wedge rank and a low-rank nonnegative carrier on the numerical support
of one edge factor. In particular the entrywise square of the actual
weights may serve as that carrier; it is invariant under sign changes.
This strictly contains the two previously pinned structured models:
the accompanying family defeats their respective rank tests across
all allowed role pairings while every support edge belongs to a K5.
 
The root cold replay reproduced all 180 composite and 360 individual
wedge rank checks and 8,340 edge-liveness checks, as well as signed
weighted counts on the 12 exact fixtures. A separate rational control
checks `M(H-UV)^2` against its expanded sparse/Cartesian norm
formula over 988 masked queries (including 380 exact zero norms)
and checks all 128 selected pivots against literal exact rank.
These are correctness controls, not runtime benchmarks, exact
bit-complexity for arbitrary denominators, or a novelty claim.
 
Replay:
 
    sha256sum -c SOURCE.sha256
    python3 control.py | diff -u REPLAY.log -
    python3 norm-control.py | diff -u norm-control.log -
 
The exponent of 18/13 plus arbitrary epsilon requires polylogarithmic
ranks and the stated matrix multiplication exponent. Nothing settles
unrestricted exact signed K5 or even unrestricted unsigned K5 counting.
