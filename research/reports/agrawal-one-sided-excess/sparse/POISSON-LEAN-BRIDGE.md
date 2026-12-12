# Lean bridge for the large-sample sparse branch

`bash verify-poisson-large.sh lean -j1 --stdin` assembles the verified source (388827 bytes; SHA-256 `42ca20077f3f93aa7de46e5a7447511481b2fa66a7ab0a72edf0aa8c53443456`). It exited 0 on Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

`AgrawalIV1.signed_binomial_large_from_poisson` reduces the signed binomial bound for (n\ge655360) to a truncated Poisson numerical premise. Both the transfer and tail error are checked. Each sign uses the same interface. The rounded left and right deviance interval theorems check the analytic bounds behind the C++ interval guard. The bridge and both deviance lemmas use only `propext`, `Classical.choice`, and `Quot.sound`.

The full finite and Poisson tables were externally replayed; the terminal numerical premise and unrestricted IV.2 are not yet checked end to end by Lean.
