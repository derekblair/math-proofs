# [HP] Ramsey pivot plan (written 2026-12-05 ~13:00 PST)
Sources: DS1 rev18 (refs/ds1.pdf, 24 Apr 2026), leaps-in-bounds ramsey.csv (cloned refs/leaps-in-bounds), Cremer arXiv:2610.12122,
Quantavane repo (refs/quantavane-ramsey-records), Coniglio et al. arXiv:2608.18769 (IP circulant R(3,n)), google-research ramsey_number_bounds (AlphaEvolve R(3,*),R(4,*), R(7,13), R(9,11), R(10,12)).
Field is now CROWDED (AlphaEvolve/Google, Quantavane, Cremer, Jang). Avoid R(3,*), R(4,*), R(5,15), R(6,8), R(7,12/13/16), R(8,10), R(8,12).
Untouched-since-2016 Kuznetsov circulant cells (Cremer/Quantavane-style add-vertex+repair or circulant tabu from scaled Kuznetsov colourings worked on R(5,15)):
  R(5,11)>=183, R(6,9)>=183, R(5,12)>=203, R(6,10)>=204, R(5,13)>=233, R(7,9)>=252, R(5,14)>=267, R(7,10)>=292, R(6,12)>=294, R(8,9)>=329, R(6,13)>=347
Proposed first targets (smallest n, 2-core friendly): R(5,11) and R(6,9) (182-vertex colourings), then R(6,10), R(5,12).
Method: (1) exact independent checker (two programs: bitset Bron-Kerbosch + simple branch&bound), (2) circulant tabu search over distance sets at n+1, n+2 seeded from Kuznetsov's cyclic colourings (arXiv:1505.07186 Table 2) scaled, (3) add-vertex-and-repair local search on the circulant (Cremer).
Hygiene note (not a research result): leaps-in-bounds lists R(6,14)>=294 although R(6,13)>=347 and R(k,l)>=R(k,l-1)+2k-3 give R(6,14)>=356; DS1 leaves the cell blank. Check before mentioning.
