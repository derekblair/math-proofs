# Middle BNV small-c correction

In both cofactor-7 and uniform q proofs, the middle condition gives c=k−3r₀>(19/25)k≥(19/25)·255=193.8, hence integer c≥194. The sentence asserting c≥200 and the old control guard (4/5)a−1≥200 are not used. The needed presentation allowance (5/4)c²+1 holds throughout c≥194 by the following exact endpoint checks.

The function log₂(x)/x decreases for x≥194. The integer comparison 2^194≥194^25 therefore proves log₂ c≤c/25. Record bits (2c+2)log₂ c+4c−1 are at most (2/25)c²+(102/25)c<.11c². The generic small-block spare 4c^(2/3)≤c²/250 follows from 194^4≥10^9. Power + commutator excess + records + max(generic, (49/2)c rare spare) are at most [1.11+25/c]c²: the power and commutator terms contribute c²+c/2, and the generic spare relative to c² is ≤1/250. For 194≤c≤6125 the rare term dominates the generic bound, giving exactly this displayed estimate; for c≥6125 the same desired 5/4 conclusion follows directly with 1.114+1/(2c). Thus the required bound follows from 1.11+25/194<5/4, with the separate +1 bit for abelian types.

The small-block cubic coefficient, naive cubic coefficient, fixed centralizer flags, and all normalized middle inequalities are unchanged. The low mesh still has b≥.91a≥232.96>200, so its sharper conditional rare spare coefficients are unchanged.
