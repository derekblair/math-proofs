# indep_rest — independent audit of the remaining hand/computational items (copied into the PR as-is; native, Neon review pending)
Written by a separate fresh agent from the PROOF text, without our code. This copy excludes the compiled binaries
`g6filter` and `w70` and __pycache__ (rebuild from the .c files). Verdict (VERDICT.md): no soundness gaps.
Confirmed: Lemma K7C, the §D 13-cell list, §M (7,0) (w70.c reproduces 11,522,523 vectors with 13 open, and the 5 hand
classes are sound), K4P/K4P′, and §D (2,5). It also notes that the §U Q-list is all 365 connected 6/7-vertex graphs with
12–17 edges, so its completeness is immediate.
Doc glitches it found, fixed in PROOF §M / CRITIQUE E36: the class-5 SL bound text was garbled, and the class-1 A/B roles
were swapped. The §T endpoint wording (E31.5) and the §P R3 distinctness condition (E28) were already fixed.

Second pass (VERDICT2.md): independently confirms (6,0), (6,1), (5,0), (5,1), (5,2) with e_out ≤ 7, wud, QH (the 1,237 and 78
closures matched exactly), Hub′ and §C (3,4)[2,2]. The only open dependency was Lemma Q at (5,2) e_out 8–10, now restated
in PROOF §V for Δ = 10 and being checked. Doc fixes from VERDICT2 are in CRITIQUE E38.
