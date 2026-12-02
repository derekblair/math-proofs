# indep_st — independent check of PROOF §S and §T (copied into the PR as-is; native, Neon review pending)
Written by a separate fresh agent from the §S/§T text, without our code. This copy excludes the compiled binaries
`ch`, `t34`, `g6filter` (rebuild from the .c files). Verdict (VERDICT.md): PASS. It reproduced the ladder bounds and
closures and CH(9)–CH(13) with a different search order (4,768 nodes at n = 13). It verified the §T counts exactly:
71 graphs, 3 Hub′ graphs, P7-free max 4, and 980 labelled 19-edge copies at 8 vertices.
Erratum it found: §T's "7-vertex path inside S" means the path's endpoints are in S. Fixed in PROOF §T / CRITIQUE E31.5;
pairsearch.c already used the endpoint meaning. It also notes that LADDER3 needs no pancyclicity or Erdős–Gallai, and that
U(13) = 39 needs CH only up to 12 (PROOF §S note).
