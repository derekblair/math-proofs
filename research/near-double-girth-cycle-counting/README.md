# Counting cycles below triple girth

Status: written proof with externally computed exact controls. No
end-to-end Lean certificate and no literature priority claim.

On a promised connected vertex-transitive simple graph of fixed
degree Δ≥3, given as adjacency lists, the algorithm exactly counts
simple cycles of length h with 2g≤h<3g in
O~(n + (Δ−1)^(h−3g/2)) time, where g is the girth. It requires no
automorphism generators; the girth can be computed from the input.

* [Proof, model and comparisons](PROOF.md)
* [Independent finite replay](replay.py) — run `python3 replay.py`
  with standard-library Python. The final fields are legal split
  pairs, pairs with at least two overlap components, and pairs with
  a positive stem length. See [exact output](CONTROL.log).

The script deliberately runs small quadratic control checks and
visits all roots even on nontransitive fixtures. It is a semantic
replay, not the complexity implementation or a runtime benchmark.
