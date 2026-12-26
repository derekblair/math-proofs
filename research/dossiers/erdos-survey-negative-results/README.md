# Erdős problems (erdosproblems.com) survey: negative/superseded results, no claims (2026-12-05)

Read-only survey of the open problems, then attempts on the most attackable ones. **No new result is claimed.**

## Data
- teorth/erdosproblems database: 563 problems still open, falsifiable, verifiable or decidable.
- All 615 problem pages fetched politely (1.5 s per request); comments, proof claims and "working on" reactions parsed.
- Forum threads read for about 15 candidates.
- formal-conjectures statements cross-checked.
- (Raw pages are not committed, only the scripts.)

## Findings
1. The area is saturated:
   - 490 problems already have Lean-formalised solutions.
   - Two sites run systematic AI coverage of every problem: erdosproblemaday.com and erdosproblems.ai (Plasma).
2. Every finite-object candidate we examined was already settled or swept:
   - **#85:** our structure lemma for f(49) holds. In a C4-free graph on 49 vertices with δ≥7: Δ≤8, and some vertex has degree 8 (handshake parity). Its neighbourhood is 4 matched pairs, |N2|=40 in 8 private blocks of 5, and partner blocks are anticomplete. Neon checked this lemma: no gaps. But it **is subsumed by** R. J. Walters et al. (Oct 2026), who proved f(48)=8 > f(49)=7 with ~48 TB of LRAT certificates and Lean (rjwalters.info/research/2026-erdos85-drop). We did not reproduce it.
   - **#835:** a proper (k+1)-colouring of J(2k,k) is equivalent to a large set of S(k−1,k,2k) (every colour class must meet the Johnson bound, so it is a Steiner system). Deriving designs then excludes k=10 and k=12, because S(4,5,15) and S(4,5,17) do not exist. Block intersection numbers give no obstruction for k+1 prime ≤ 37 (script p835/inter.py). Already known: the forum treats k=16 as the smallest open case.
   - **#902:** 48 ≤ f(4) ≤ 67. Cayley tournaments of orders 47–65 are already eliminated (zenodo 10.5281/zenodo.23269759). Our tabu search (p902/ts4.c) found no 66-vertex S4 tournament. It also cannot find one from random starts at n=72, where such tournaments do exist, so this is **inconclusive**.
   - **#944:** Dirac's k=4 case is proved in Lean (Kitamura; Chan). The (4,2)-graph Cayley cases have been SAT-swept.
   - **#811:** the all-cliques version is closed. **#628:** the order-13 double-critical census is completed. **#217 / #213:** large lattice searches were done.
3. Mismatches, recorded only and not reported (outreach is out of scope): formal-conjectures marks the main theorem "solved" while the site shows open for #289, 348, 655, 848, 906, 985, 1097, 1110, 1133, 1207. Unverified by us.
4. Hadwiger–Nelson side check:
   - The 509-vertex record has fallen: Heule–Przybocki 449 (arXiv:2611.28518), then deNeve 440 (Nov 2026).
   - OpenAI is reported to have a non-constructive proof that χ ≥ 6.
   - Crowded; we did not enter.

## Files
- SHORTLIST.md: shortlist with honest odds.
- neon/ERDOS_CRITIQUE1.md: Neon critique.
- p85/c4sat.py: SAT encoding; validated only on n=9 and n=10.
- p835/inter.py.
- p902/ts4.c and its logs.
- refs scripts: fetch.sh, parse.py, mktable.py, thr.py.
