# Exact simple-cycle counts for 3g ≤ h < 4g

The [proof](PROOF.md) extends the repeat-root exact count beyond triple girth using block intersections of at most three temporal visit slots and a signed three-role contraction. On connected vertex-transitive graphs supplied by adjacency lists, it runs in soft-O(n + D^(h/2−g/(ω+1))) for fixed maximum degree, logarithmic h, and girth lower bound g. The proof separately handles arbitrary graphs and the supplied Cayley-base sparse-edit model. On the explicit true-girth LPS family it beats the stated rooted balanced-half listing implementation, not every possible exact algorithm.

Run `sha256sum -c SHA256SUMS` and `python3 -I -B replay.py | diff -u CONTROL.log -`. The controls cover periodic walks, twice and thrice visited roots, nonsimple halves, exact rational telescopes, and the signed edit ledger. No full asymptotic implementation, measured runtime, global priority claim, or Lean proof.
