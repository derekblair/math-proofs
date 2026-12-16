# Erdős #366: exact forward exclusion through 10^28

This dossier covers the next entire band n in (10^27,10^28]: no square-full n there has cube-full n+1. The preceding companion dossier covers n through 10^27. This is a finite exclusion, not a resolution of the [unrestricted problem](https://www.erdosproblems.com/366).

* The canonical enumerator, restricted to noncubes, emits 4,198,929,031 successors over eight disjoint exact bands. Exactly 1,890,046,829 predecessors pass the small-prime wheel and are checked by the batched gcd test; zero pass as square-full.
* The other 1,154,434,690 cube successors are covered by the separate exact pure-cube search. Their bases lie within its checked range.
* A separately implemented prime-power recursion finds exactly 5,353,363,721 cube-full successors in the full interval (10^27+1,10^28+1], matching the sum. Its sieve contains 105,421,104 primes. The full original noncube sweep completed in 1,453.51 wall seconds with other jobs present.

The correctness arguments and source structure are the same as the previous whole-band dossier. The cutoff and representation, wheel and recurrence are checked in Lean; the massive C++ run itself is not a Lean theorem. A portable quick replay recounts the original receipts, checks exact controls in the new range against independent trial filtering, and runs Lean. Run bash replay.sh full to recompute the eight entire shards, independent count and the cube branch (about one-half hour on the original setup). Set MATHLIB_ROOT and optionally LEAN_BIN for the pinned standalone toolchain as explained in the neighboring README.

The included [cold full replay receipt](cold-full-receipt.txt) records a fresh standalone run of the entire band that exited successfully and reproduced the aggregate. It is supplementary to the original SHA256SUMS manifest.
