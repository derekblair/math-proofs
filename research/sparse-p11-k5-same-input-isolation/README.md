# Exact subquadratic weighted path–clique difference on the same graph

[Proof](PROOF.md): on a simple undirected graph with signed logarithmic-bit edge weights, the exact ordinary-copy difference $#P_{11}-2640#K_5$ is computable in $O(m^{1.999+\varepsilon})$. Here $P_{11}$ has eleven vertices. Combining the previous same-input cycle–clique formula makes $#P_{11}+20#C_{10}$ subquadratic as well. Individual subquadratic counts for the path, cycle, or clique are not claimed. The proof covers all 132 quotient support types and the replay checks the sign, coefficient, signed kernels and exact exponent bounds. No Lean or practical speed claim.

Run `sh replay.sh` with Python 3.
