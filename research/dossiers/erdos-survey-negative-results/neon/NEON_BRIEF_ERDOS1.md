# Neon brief ERDOS1 (short session: aim for <=15 min; be concise)
Read /workspace/research/HIGHPROFILE/erdos/SHORTLIST.md.
Write a critique to /workspace/research/HIGHPROFILE/neon/ERDOS_CRITIQUE1.md (<=80 lines):
1. Check the structure lemma for #85. Claim: let G be C4-free on 49 vertices with min degree ≥ 7. Then
   - Δ ≤ 8;
   - some vertex v has degree 8;
   - N(v) induces a perfect matching (4 edges);
   - every u in N(v) has degree exactly 7;
   - N2(v) has exactly 40 vertices, split into 8 private blocks B_u of size 5;
   - each vertex in N2 has ≤1 neighbour in each block;
   - blocks of matched (partner) u's are anticomplete;
   - every N2 vertex has N2-degree 6 or 7.
   Find any gap.
2. Is f(49) already known anywhere? Check: ex(n,C4) tables (Clapham et al., Yuansheng–Rowlinson, Afzaly–McKay), "Ramsey numbers R(C4,K_{1,n})" (Parsons; Wu–Sun–Radziszowski 2015 computed R(C4,K_{1,n}) for n ≤ ?). Note f relates to R(C4,K_{1,n}). Search the literature and arXiv 2025–26.
3. Pick the top 2 targets from the shortlist and suggest SAT symmetry breaking for #85.
Do NOT run long computations (≤1 core, ≤5 min of CPU). Write the file incrementally.
