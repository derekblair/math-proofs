# [HP] R(6,14) lower bound: what follows from the literature (2026-12-05)

**Verdict: R(6,14) >= 356 is a valid but routine consequence of published bounds, not a new result.
It is very likely already exceeded on paper (Kuznetsov 2016 reports a 356-vertex (6,14)-colouring, i.e. R(6,14) >= 357),
but no witness for either bound is publicly available. Nothing was contacted or posted.**

## 1. The inequality
- Statement (DS1 rev. 18, item 2.3(e), p. 12): "the bound R(k,l) >= R(k,l-1) + 2k - 3, for k, l >= 3, was established by a construction" in
  [BEFS] S.A. Burr, P. Erdos, R.J. Faudree, R.H. Schelp, *On the Difference between Consecutive Ramsey Numbers*, Utilitas Mathematica 35 (1989) 115-118.
- Hypotheses: integers k, l >= 3. No other condition. The fixed parameter k is the one whose 2k-3 is added; the other parameter goes up by one.
  Sanity check against DS1: with k = 3 it gives Delta_{3,l} = R(3,l) - R(3,l-1) >= 3, which DS1 states ("for k = 3 we have 3 <= Delta_{3,l} <= l").
- I have NOT read the BEFS paper itself (Utilitas Math. 1989; not found online). The statement and hypotheses above are taken from DS1, the standard survey.
- Apply with k = 6, l = 14: R(6,14) >= R(6,13) + 9.
  (The other orientation, k = 14, l = 6, gives R(6,14) >= R(5,14) + 25 = 267 + 25 = 292, weaker.)
- Cross-check by another route: DS1 2.3(h) with the k-3 term, R(k,p+q-1) >= R(k,p) + R(k,q) + k - 3 for 2 <= p <= q, k >= 3, at k=6, p=2, q=13:
  6 + 347 + 3 = 356, the same value. (The k-2 variant of [XSR2] for k >= 5 would give 357 at p=2, but I have not checked whether [XSR2] allows p=2, so I don't rely on it.)

## 2. Is R(6,13) >= 347 solid?
- DS1 rev. 18 Table Ia lists R(6,13) >= 347 with reference [Kuz] = E. Kuznetsov, *Computational Lower Limits on Small Ramsey Numbers*, arXiv:1505.07186 (v5, 2016), an **unrefereed preprint**.
- Kuznetsov's Table 3 reports a largest observed cyclic (6,13)-colouring of order 346, and Table 5 relates it to a 108-vertex (6,7)-colouring ("(6,7): 108 -> 346").
- **The 346-vertex colouring is not in the paper.** Table 2 does not list (6,13). The ancillary `review.py` (arXiv source, saved to `refs/kuzsrc/`) only contains **333-vertex** (6,13) circulants
  (one in `maximal_graphs`, two commented out as "extremely slow (2+ hours to verify)"). The paper says "Full lists are available upon request."
- leaps-in-bounds (cloned 2026-12-05) certifies only R(6,13) >= 334 from the 333-vertex circulant, and its literature row keeps 347 on DS1's authority.
- So 347 is accepted by the survey, but it rests on an unrefereed preprint with no public witness. Not independently checkable today.

## 3. Status of R(6,14)
- DS1 Table Ia leaves R(6,14) blank. DS1 item 2.1(m) says explicitly: "In Table Ia, only some of the higher bounds implied by 2.3.* are shown, and more similar bounds could be derived."
  So a blank cell does not mean the bound is unknown, and 356 is a "derivable" bound in DS1's own sense.
- leaps-in-bounds: literature 294 (Xu-Xie-Radziszowski 2004; listed again on 2026-12-03 as a certified 334, "not a new mathematical result").
- Kuznetsov Table 5, row "6,14": "(6,7): 108 -> 356", meaning a 356-vertex (6,14)-colouring was observed. That would give R(6,14) >= 357. No witness was published.
- Best bounds by evidence level:
  - witness public and checkable: R(6,14) >= 334 (Kuznetsov's 333-circulant). It may also be possible to get 334 + 9 = 343 by running the BEFS construction on that public witness, but only if the construction can be recovered.
  - DS1-accepted values plus BEFS: R(6,14) >= 356.
  - claimed in a preprint: R(6,14) >= 357.

## 4. What would be worth doing (low profile)
- Rebuild Kuznetsov's 346-vertex (6,13) and 356-vertex (6,14) circulants with his doubling heuristic from a 108-vertex (6,7) circulant, and publish verified witnesses.
  That would be certificate hygiene, not a new bound, unless something larger turns up.

## 5. CORRECTION (2026-12-05 ~15:20 PST, after reading the source papers)
- Xu-Xie-Radziszowski (J. Graph Theory 47 (2004) 231-239; refs/xxr2004.pdf) restate BEFS precisely. From an (s,t-1;n)-graph **containing K_{s-2}**, BEFS build an (s,t;n+2s-3)-graph,
  so R(s,t) >= R(s,t-1) + 2s - 3 for s >= 2, t >= 3. They note BEFS's stated bound fails for t = 2.
  The K_{s-2} hypothesis holds here: Kuznetsov's 333-vertex (6,13)-graph has red clique number 5.
- **Stronger:** Xu-Shao-Radziszowski, *More constructive lower bounds on classical Ramsey numbers*, SIAM J. Discrete Math. 25 (2011) (refs/xsr2011.pdf), Theorem 3 and Corollary 3:
  for k >= 5, R(k,s+1) >= R(k,s) + 2k - 2. The construction is the special case H = M = K_{k-1}, with M split as W1 = K2, W2 = K_{k-3}, applied to any critical (k,s)-graph that contains K_{k-1}.
  With k = 6: **R(6,14) >= R(6,13) + 10 = 357**, not 356. This equals the bound implied by Kuznetsov's (unpublished) 356-vertex (6,14) colouring.
- Explicit use: the XSR construction applied to Kuznetsov's **public** 333-vertex (6,13) circulant (which contains a red K5) gives a (6,14)-graph on 333 + 5 + 5 = 343 vertices,
  hence a checkable certificate R(6,14) >= 344. Built as runs/xsr614_343_red.txt by src/xsr_build.py; exact checks in progress. This is an application of published constructions to a published graph: certificate hygiene, not a new bound.

## 6. Superseded (2026-12-05 ~15:40 PST)
chrispbsmolen/ramsey-witnesses (cloned to refs/ramsey-witnesses) already publishes Kuznetsov's **346-vertex (6,13)** and **356-vertex (6,14)** circulants.
He sent them on 22 Nov 2026 and they are published with his permission, credited as personal communication. Both are verified there (`phase2/COVERAGE.md`, `intake/checks/2026-11-22_kuznetsov_R6_14_n356/`).
So public, checkable witnesses for R(6,13) >= 347 and R(6,14) >= 357 already exist. Our 343-vertex XSR certificate (R(6,14) >= 344) is dominated and will not be submitted.
Leaps-in-bounds' certified 334 is just behind that repository. Telling them would be outreach, and we are not doing outreach.
