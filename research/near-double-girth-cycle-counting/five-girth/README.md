# Exact simple-cycle counts for 4g ≤ h < 5g

The [proof](PROOF.md) applies a signed four-role contraction to periodic words, nonsimple half paths, and fourth-order temporal overlaps. It gives a simpler specialized sparse-edit factor than the more general fixed-ratio result. The matched true-girth comparison concerns explicit one-root half-listing, not a lower bound on all counters.

Run `sha256sum -c SHA256SUMS`, `python3 -I -B replay.py | diff -u CONTROL.log -`, and `python3 -I -B pasch_replay.py | diff -u PASCH.log -`. These are exact written proof controls, not a Lean proof or performance benchmark.
