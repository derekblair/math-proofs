# One-worker bounded gamma DP validation

Run each line sequentially; no whole-order sweep or tournament model workers.

```sh
sha256sum -c FILES.sha256
export PYTHONDONTWRITEBYTECODE=1
python3 stratify_small.py | diff - STRATIFIED-SMALL.tsv
timeout 30s python3 control_gamma_dp.py | sed 's/wall_s .*/wall_s <time>/'
timeout 30s python3 bounded_checks.py STRATIFIED-SMALL.tsv
timeout 30s python3 bounded_checks.py SHAPES20.tsv
timeout 30s python3 compare_cpp_gamma.py SHAPES20.tsv
```

The two bounded log raw columns are candidate label, order, leaves, host target, grouped labels, number of nonempty histogram bins, rejecting-mask count, SHA-256 of the sorted exact mask integers as newline text, and timings for count / independent brute / output. Timings vary; all other output agrees exactly. The C++ gamma-only harness changes a single argument to disable the direct-arm filter (and nothing else); its vendored source is the pinned batch filter in [#270](https://github.com/derekblair/math-proofs/pull/270). The masks are just the complement of the gamma certificate, not cases known to avoid a tree. These small Python C++ smoke tests are not a measured speedup or an order21 validation.

Production order20 skeleton rows are picked by leaf and global shape index from the complete host38 shape roster. These six rows are literal inputs, with the host38 source archive and original shard receipts separately available. Exact distinct signed isotypes are intentionally not grouped by automorphisms beyond identical sibling leaves at this stage.
