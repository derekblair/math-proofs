# Consecutive 3-full integers: exhaustive search through 10^24

The [finite proof](finite/PROOF.md) establishes that no pair of consecutive positive 3-full integers has lower endpoint at most 10^24. It covers 460,160,083 distinct 3-full values in four overlapping integer ranges and separately excludes the final crossing. An independent exact count enumerates the coefficient families in the opposite order; a separate complete cold search matched all four sorted digests and found no adjacent pair.

Replay: run `python3 finite/interval-search.py --full` and `python3 finite/raw-count-crosscheck.py`. Both require a 64-bit machine; the search uses NumPy, with a 3 GiB memory budget recommended. Compare values, counts, digests, and crossings rather than timings in the included root logs.

A separate [valuation proof](valuation/PROOF.md) gives unbounded necessary divisibility conditions for the exponent of a power-of-two endpoint. In particular, an even exponent with a 3-full lower neighbor must be divisible by an explicit 3,863-digit integer, and no upper neighbor is 3-full for 3≤e<2^20. Replay with standard Python using `python3 valuation/valuation-tower.py`.

These cover the consecutive 3-full variant, not the broader 2-full/3-full problem. Neither is a resolution of the open conjecture, a priority claim, or an end-to-end Lean proof.
