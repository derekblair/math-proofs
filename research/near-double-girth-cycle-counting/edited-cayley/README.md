# Exact cycle counting after sparse edits to a known Cayley graph

Input supplies the efficiently labelled Cayley base, the edit list, and a common girth lower bound. The edited graph may be nontransitive. This yields near-linear exact counting on an explicit high-girth family where the defined sequential, enumerating edge-update implementation takes `n^(1.383-o(1))` work. It is a separation against that specific same-input implementation, not a lower bound for arbitrary update algorithms or a fastest-known claim in the adjacency-only model.

See [the proof and explicit complexity](PROOF.md). Run `sha256sum -c SHA256SUMS` and `node replay.js | diff -u CONTROL.json -` for exact small controls. The controls test integer counts and signed contraction semantics, not fast matrix multiplication, the full asymptotic emitter, or an end-to-end Lean proof.
