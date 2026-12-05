# Ramsey lower-bound certificates: R(6,13), R(6,14) (work in progress)

**Status: WIP. No record claimed. Nothing here has been reviewed yet.**

Goal: publicly checkable colourings that improve the best **certified** lower bounds in leaps-in-bounds:
R(6,13) >= 334 and R(6,14) >= 334, both from Kuznetsov's public 333-vertex (6,13) circulant.
The survey's literature values are R(6,13) >= 347 and, by Burr-Erdos-Faudree-Schelp, R(6,14) >= 356.
Kuznetsov (arXiv:1505.07186, Tables 3 and 5) reports, but did not publish, a 346-vertex (6,13) colouring and a 356-vertex (6,14) colouring.
Credit for those bounds is his. See `R6_14_INFERENCE.md`.

## Tools (src/)
- `maxclq.c` exact clique checker (colouring branch and bound). `checkB.py` independent checker (networkx Bron-Kerbosch).
- `extseq.py` exact one-vertex extension by CEGAR SAT (pysat/CaDiCaL), resumable.
- `ctabu.c` circulant tabu search. `rls*.c` repair local search. `conf.c` clique counter.

## Earlier negative results (dropped cells)
R(5,11), R(6,9) on 183 vertices from Kuznetsov's 182-circulants: repair search plateaued at hundreds of monochromatic cliques, and the one-vertex SAT extension was inconclusive. See `STATUS.md` and `logs/`.
Kuznetsov reports his cyclic search for R(5,9..12) and R(6,8..10) as nearly complete.

## In progress
- R(6,14): start from the red disjoint union of the 333-vertex (6,13) circulant and a red K5. That is a (6,14)-graph on 338 vertices (no red K6, independence 13; checked by `maxclq`).
  Add vertices by exact SAT extension (`logs/e614.log`). An n-vertex result would certify R(6,14) >= n+1. Even 343 would only reach what the known inequalities already imply.
- R(6,13): exact one-vertex extensions of the 333-vertex circulant (`logs/e613.log`).
