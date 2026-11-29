Run from this directory with the sibling mixed-fingerprint checkpoint present:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff - VERIFY.log

The exhaustive membership audit uses direct enumerations of simple cycles,
and the two dependency instances compare exact update predictions with
direct rooted trace DP. These finite checks are not a Lean formalization
or speed benchmark.
