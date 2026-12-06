# Shared degree states for all-root rainbow factor enumeration

The [proof and benchmark](PROOF.md) give an exact streamed enumeration
algorithm for a one-factorization of K_(2m). The algorithm can batch all
requested deletions and emits Z literal factors in
`O(m·9^m + m·Z)` time and `O(9^m)` working words. A dense state-space
bound replaces factorial literal setup for the raw per-root meet-in-the-middle
baseline. This is a comparison to that exact baseline, not a problem
lower bound or a best-known/priority claim.

The all-root K12 pilot was about 1.85 times faster. The same implementation
was slower for a single root; the advantage is not a universal end-to-end
speedup. The K14/K16 controls are relabelings of one circular factorization
per order. The exact comparator checked full sorted literal families,
including over 43 million factors in the K16 control.

Run `bash replay.sh` (C++17 compiler, Python 3, GNU coreutils). It verifies
the split archive, checks that the visible proof/source files match the
archive, and runs its exact comparator. The order-16 comparator needs
several hundred MB of local RAM. Its runtime is not a pass/fail condition.
