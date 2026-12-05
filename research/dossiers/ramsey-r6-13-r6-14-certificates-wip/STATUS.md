# [HP] Ramsey attack status (2026-12-05 ~14:40 PST)
No record. No candidate colouring yet.

## Tools (ramsey/src)
- `maxclq.c` checker A: exact max clique / k-clique search (greedy-colouring branch and bound, MCQ style).
- `checkB.py` checker B: networkx Bron-Kerbosch (`find_cliques`), written independently; also checks symmetry and the diagonal.
  Both PASS Kuznetsov's (5,11) and (6,9) 182-vertex circulants (red omega 4/5, blue omega 10/8).
- `conf.c` exact counts of monochromatic cliques. `circ.py` writes the circulant files for (5,11), (6,9), (6,10), (5,12) into `data/`.
- `ext1.py` exact one-vertex extension via CEGAR SAT (lazy red K_{s-1} / blue K_{t-1} clauses, CaDiCaL).
- `rls*.c` min-conflicts tabu edge-flip repair, Cremer-style add-a-vertex. rls4/rls5 have an incremental conflict pool and a node budget; rls5 adds a phase where only the new vertex's edges flip.
  Sanity: finds a (4,4) colouring on 17 vertices and none on 18.

## Runs on n = 183 (start: Kuznetsov 182-circulant + copy of vertex 0)
- ext1 (5,11): after 100 CEGAR rounds (3773 red + 4724 blue clauses) one SAT call ran more than 15 min. Killed. Inconclusive.
- rls2/rls3: performance bugs (naive search for a conflict clique; clique counts with no node budget). Killed and fixed.
- rls4 (EB=20000): the best states still had 790 monochromatic cliques for (6,9) and 1088 for (5,11) after about 7 CPU-min each. Plateau.
- rls5 (phase 1, only new-vertex edges): (6,9) at 1575 and (5,11) at 591 after 2 min. Runs are detached with logs in `data/rls5_*.log`.

## Assessment
Kuznetsov reports his cyclic search as "believed nearly complete" for R(5,9..12) and R(6,8..10), and simple repair from the 182-circulants is far from 0 conflicts.
These four cells look saturated for 2-core methods.
Better-odds alternatives:
- (a) circulant tabu on the less-explored Kuznetsov cells R(5,13), R(5,14), R(6,11), R(6,12), R(6,13). That is how Quantavane moved R(5,15) from 275 to 283.
- (b) certificate hygiene: rebuild Kuznetsov's unpublished 346-vertex (6,13) and 356-vertex (6,14) colourings.
