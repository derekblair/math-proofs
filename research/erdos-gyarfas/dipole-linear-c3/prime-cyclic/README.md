# Prime cyclic extensions: sharp bounds for C₂, C₅, and C₇ monodromy

**Theorem.** Let a finite simple cubic bipartite graph be properly edge-colored by three matchings. Use one matching to identify the two sides and regard the other two as permutations of the common fiber. If the group they generate is abelian, or is an extension of a finite abelian group by (C_2) or (C_5), there is a simple cycle of length 4, 8 or 16. For abelian-by-\(C_7\) monodromy the sharp bound is 32 instead. The monodromy action need not be regular and the group extension need not split. Sharpness holds separately for each named nonabelian class, as witnessed below.

The [C₃ proof](../NONREGULAR-COVERS.md) gives sharp bound 32 as well. The same two stabilizer cases work for any prime cyclic quotient (C_p), but the existence and size of a successful finite certificate depend on (p). The present replay certifies only (p=2,5,7), not all primes.

Use the wreath-product embedding with (p) translates. The image of the coset stabilizer in (C_p) is either trivial or the whole quotient. In the first case the prefix state retains its exponent and one packed coefficient vector in (mathbb Z^{2p^2}); in the second, coset representatives yield affine maps and one (mathbb Z^{2p}) coefficient vector per output coordinate. The image of (I-R^b) for any nonzero exponent (b\pmod p) equals the vectors with coordinate sum zero, since the permutation (R^b) runs through one (p)-cycle. Thus the conjugation and change-of-origin reductions hold without dividing by an integer. Every repeated lifted vertex imposes the recorded lattice relations, and parallel leaves are checked at an attainable sheet in the embedded component.

| Quotient prime | Exponent assignments | Checked lattice nodes: trivial stabilizer image | Full image | Largest witness length |
| --- | ---: | ---: | ---: | ---: |
| 2 | 4 | 112 | 112 | 16 |
| 5 | 25 | 528 | 720 | 16 |
| 7 | 49 | 4,764 | 3,204 | 32 |

The scripts generate the certificates from C++ source, match their fixed hashes, check them with an independent SymPy column-Hermite verifier, and enforce the upper bound on every literal walk. The connected sharp example is the abelian regular cover with group (Z/7)^2 and labels (0,(1,0),(0,1)). The two labels generate the group. The small direct checker confirms the least dyadic length. The separate nonabelian connected sharp models use (A=(\mathbb Z/p)^2), (T=\operatorname{diag}(1,\omega)), with labels (1,(1,0;1),(1,1;b)). Their ((q,p,\omega,b)) are ((2,5,4,1),(5,11,3,0),(7,43,4,2)), giving orders 100, 1,210 and 25,886. The first nonidentity label to power (q) gives a nonzero fixed translation, and hence generates both that translation line and the pure cyclic quotient. Combining the second label with those yields the other translation line, so these are connected. The exact checks confirm least dyadic lengths 16, 16, and 32 respectively.

```sh
bash replay.sh
```

Requires a C++17 compiler and Python 3 with SymPy 1.14.0. The theorem is computer-assisted, not end-to-end Lean, not a priority claim, and not a solution for unrestricted cubic bipartite graphs. For the bi-Cayley/Haar terminology see [Hladnik, Marušič and Pisanski, Cyclic Haar graphs](https://www.sciencedirect.com/science/article/pii/S0012365X01000644).
