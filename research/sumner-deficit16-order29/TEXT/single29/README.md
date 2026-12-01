# Sumner deficit-16: n=29 single outward order-14 branch

This exact finite certificate covers only the e=0 (zero incoming excess) shape with outward branch orders 1 and 14, at order 29 in a host of order 55. The independent scan replays the same weighted predicate used for the stable size and the adaptive phase checks actual size-29 tree literals. Run `bash replay.sh` with GNU coreutils, GCC C++20, Python 3 and Node.js. The `JOBS` environment variable controls base-phase concurrency (default 8). `PROOF.md` explains the certificate, assumptions and scope.
