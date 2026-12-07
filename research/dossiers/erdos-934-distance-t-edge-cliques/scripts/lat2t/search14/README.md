# Round-14 capped search, Δ ∈ {6,7,8}, t = 4, for distance-4 edge cliques with ratio > 1

- groups.py, cay_search.py: Cayley graphs Cay(G,S) with |S| = Δ (S symmetric). We hill-climb on S to minimise the number of
  incompatible pairs (edges at distance > t in L(G)), using a 60-iteration climb with a try cap and per-family caps.
  "ratio_if_clique" = |E|/Δ^4 if the whole edge set were a clique.
- sa_search.py: simulated annealing on Δ-regular non-bipartite graphs on N vertices (degree-preserving switches).
  The objective is incompatible edge pairs. It then greedily peels to a true clique H ("peeled_H", "ratio_H" = |H|/Δ^4).
- edgeclique.py: reachability, compatibility matrix, peeling. wq.py: validation on W(q) (ratios 5/9, 5/8, 13/18, incompat = 0).
- Caps: ulimit -v 4 GB; timeout 2400 s (Cayley), 1200 s per SA run.
- Bipartite runs are dropped. By Cambie–Cames van Batenburg–de Joannis de Verclos–Kang (SIDMA 2022, Thm 7), a C_{2t+1}-free graph has ω < Δ^t.
- Logs: cay_s14.log, cay_s15.log (Cayley), sa2.log (SA). Result: no hit. See BEYOND_2T LOG 14.7.
