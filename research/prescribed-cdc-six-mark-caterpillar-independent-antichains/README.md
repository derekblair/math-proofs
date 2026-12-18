# All caterpillars: independently completing both joins by antichains

This supplements Six-Mark-All-Caterpillars.tar.gz SHA256
dece52ae35d88d63b1bb17e0f9e74adba9cb05c751b1d83d8e26046f8f1d11fe.
It does not alter the theorem or main replay.

The primary exact join uses an inverted right-coordinate index. This
independent verifier reads the width-capped state closure and an
independently regenerated overwide-graft table. Within each exact
singleton-cap key it retains only inclusion-minimal actual profiles.
If every left/right pair in these two antichains intersects after its
required relative permutation, every original profile pair does:
each occurred profile contains an antichain representative in the
same cap type. Scalar comparisons and color records use a separate
implementation of the literal six-marker coordinate permutation.
Common group intersections certify whole families at once; remaining
antichain pairs are checked by direct bit lookup. There is no total
width cutoff, unlike the primary checker, and there is no cut filtering
after the twelve singleton caps. Thus any possible shape is covered,
including proper/proper.

Run `bash replay-anti.sh /path/to/extracted/main-package`. The script
regenerates the original closure and independently checks its successors
and regenerates every graft; it then runs both direct modes. Use a
TMPDIR with at least 140 MiB free. On the development machine these
runs take a few minutes overall, and compilers should use O3. The
larger graft closure has 478,508 actual states.

Separator.lean separately proves the entire finite width-separator
principle (balanced edge versus adjacent jump) for arbitrary length,
rather than just the local numerical inequality. It does not encode
the C++ census.
