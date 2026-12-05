# Independent fresh re-run

The complete signed-word and typed-completion records matched in a fresh Node v24.22.3 process for each of the 27 masks, from a directory with no search output or saved caches. All 27 exact mask records, the signed-isomorphism counts, both typed visit counts and both positive Fano reconstructions matched. The independent raw skeleton and roster checks also matched.

The included parallel replay is equivalent to the serial upstream replay for the recorded research masks, and independently re-runs the skeleton, roster and positive-only tests:

    sha256sum -c SOURCE.sha256
    sha256sum -c UPSTREAM.sha256
    python3 cold_parallel.py 5

Thread count is optional to choose but pass it explicitly; the hardest mask 1884 dominates elapsed runtime. Times are diagnostic only and not expected to match byte-for-byte. Its two exact completion modes used 37,444,934 and 38,556,530 visits, width 29, and no search-cap or complete terminal exclusions. There was no surviving graph. Scope remains the single degree roster under the previous support-29 hypotheses, not an order-62 theorem or Lean certificate.
