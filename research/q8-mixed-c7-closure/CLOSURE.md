# Every mixed E=41 seven-crossing repair type is excluded
 
**Scoped result.** No 683-edge square-free subgraph of Q8 in the slice with
exactly 41 even squares and mixed signed odd-degree weights (8,16) has an
axis with seven defect crossings. The [exact geometric reduction](https://github.com/derekblair/math-proofs/blob/128903b90a23836de5309a2116724d36685a6352/research/erdos86-q8-mixed-crossing-seven/reduction.md)
associates any such graph to one of 205 immutable ordinary nine-edge repair
types. All 205 types are now excluded by exact finite tests. Combining this
with the [earlier smaller-axis exclusions](https://github.com/derekblair/math-proofs/blob/d87251a468f73138130ad7fb0f4aee9d4aedc9a8/research/erdos86-q8-mixed-crossing-five/README.md)
makes nine the new necessary minimum on every axis in this slice. The
eight crossing counts are odd and sum to 82, so **at least three axes
have exactly nine**. In fact, subtract nine from every entry and halve:
the resulting eight nonnegative integers sum to five. The sorted
crossing profile is completely specified by one of the seven partitions
5, 4+1, 3+2, 3+1+1, 2+2+1, 2+1+1+1 or 1+1+1+1+1, padded by zeros.
These are necessary profiles, not claimed realizable.
 
These are necessary-condition searches: every genuine graph in a repair
type induces a visible-field model and a legal halo extension in the
specified relaxation. An infeasible relaxation refutes the candidate.
No inference from a timeout, limit reached, or feasible relaxation is used.
 
## Pinned coverage and replay
 
* [IDs 0–10](https://github.com/derekblair/math-proofs/blob/65ff5043061cc62660d05206e164705d805215f7/research/erdos86-q8-mixed-c7-first-eleven/SCOPE.md): 1,539 terminal models.
* [IDs 11–57](https://github.com/derekblair/math-proofs/blob/1902de7ce293493647cff6fed455ed89401d34d5/research/erdos86-q8-mixed-c7-11-to-57/SCOPE.md): 19,593.
* [IDs 58–99](https://github.com/derekblair/math-proofs/blob/bbda4327a251b41663af29450c9c80b970b66667/research/erdos86-q8-mixed-c7-58-to-99/SCOPE.md): 15,301.
* [IDs 100–130](https://github.com/derekblair/math-proofs/blob/2fc72ad6d205d839e060251fb23558052920796a/research/erdos86-q8-mixed-c7-100-to-130/SCOPE.md): 20,462.
* [IDs 131–164](https://github.com/derekblair/math-proofs/blob/be2dc8eb11198629568713b69d39f397b85f7784/research/q8-mixed-c7-exact-131-164/ROOT-CHECK.md): 18,658.
* [IDs 165–204](q8-c7-165-204.tar.gz): 11,926; 195,593 visible profiles
  reduced to 11,927 field/halo options, one rejected before the terminal
  solver. SHA-256: 052fb3cfd847ca835b7d44d08bcaffa279f21ab6ef0e5dcd17f08ee763ec0c60.
 
The roster has SHA-256 f479c6ffc33fdee8142e691d3cd1da9e8c5397c6994c58b614c65ccb1986decb
in all six packets. The integrated log audit checks the exact disjoint
coverage 0–204 and reconciles 87,479 terminal models and 27,291,077 visits,
zero feasible. The final packet's source and log manifests pass on cold
extraction. Use replay-tranche.sh in that packet to regenerate all of its
logs rather than just check them. The independent grouped solver and signed
cube controls also pass. Replaying these packets requires Node, Python/NumPy,
and a C++17 compiler. Full replay of every prior tranche can take longer.
 
**Not verified here.** A nine-crossing axis, other square/odd-degree regimes,
unrestricted 682 versus 683, a Lean certificate, and historical priority
remain outside this result. The minimum-nine implication permits downstream
filters that assumed every axis has at least nine, but does not itself
exclude any of those remaining axes.
