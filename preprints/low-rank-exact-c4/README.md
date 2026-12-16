# Counting and finding four-cycles from finite-field adjacency rank

[Paper](paper.pdf) · [Source](paper.tex) · [Proof map](../../lean/docs/low-rank-exact-c4.md) · [Verification](../../VERIFY-178.md) · [Dossier](../../research/low-rank-exact-c4/PROOF.md)

For a fixed finite field of size $q$, let $d$ be the rank of the binary adjacency matrix over that field. Integer projection histograms recover exact labels and all row participation counts. A final scan returns four vertices when the count is positive. The bound in the indexed evaluation model is $\widetilde O(n+m+q^d)$ bit operations. The paper covers both bipartite inputs and undirected simple graphs. The separate noisy-matrix extension is outside its scope.

The source is self-contained. To reproduce the PDF with Tectonic 0.17.0 and the cached TeX bundle, run the following in this directory.

```sh
SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex
```
