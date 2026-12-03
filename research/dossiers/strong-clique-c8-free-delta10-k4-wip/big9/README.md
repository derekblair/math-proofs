# Big34_9 certificate (native, Neon review pending)

Goal: `K4D10Y.Big34_9` (cell (3,4), one 9-vertex exterior component Q) for every C8-free G with max degree <= 10.

Route (1): an executable checker with a kernel soundness proof, plus symmetry-broken certificates.

* **Normalisation (K4D10Z.Norm, Mathlib).** Pick v0 of maximum Q-degree in the C-graph g = C[Q], and v1 of maximum degree in
  N(v0). Cells: {v0}, {v1}, N0∩N1, N0\N1\{v1}, N1\N0\{v0}, rest. List Q by (cell, degree descending) using `List.mergeSort`.
  This gives a root pattern (d0, k1, k2): 120 roots with 1 <= d0 <= 8, k1 + 1 <= d0, k2 + d0 <= 8. It also gives the degree
  order `ge`: 0 >= all; within a cell, earlier >= later; 1 >= N0\{1}.
* **Search (gs9e.c).** Edge-by-edge branching on the remaining pairs. At every node, C8 forbids are added with explicit
  8-cycle witnesses. Leaves:
  * `sum`: the propagated degree bounds sum to < 40, so e(g) < 20;
  * `deg`: a ge-pair violates its degree bound;
  * `qh`: up-closed Lemma QH. A(g) <= a, 6a + sum D' <= 92, and no admissible pair (S, T), checked by a class DFS with
    7-/6-path witness masks;
  * `surv`: a complete graph state equal to one of 3 survivors.

  Measured: 34,498 nodes; 17,309 leaves (3,966 qh); 42,724 forbids; 3 survivors, which are the Hub′ graphs (hubs {0,1,8} /
  {0,1,2} / {0,1,2}).
* **Checker (K4D10Z.Sound, K4D10Z.Chk, core Lean).** `chk_sound`: if `chk` accepts a tree from a state (A, F) consistent with
  g, then `Res g survs` holds. `Res` means QH (∃ a, 6a + degsum ≤ 92, P7-free sets have ≤ a vertices, no admissible pair)
  or g equals a survivor.
* **Replay (gen9.py).** A Python mirror of `chk` accepts all 120 roots. trees.pkl is written from trees.txt.
* **Modules (gen9lean.py 400 4).** 395 modules under K4D10Z.P (≤ 100 leaves per module; skeletons ≤ 90 `ext` leaves).
  Each module is split into `decide +kernel` chunks of weight ≤ 12 (qh = 4, other leaf = 1, forbid = 0.1).
  One decide over a 43-leaf module measured 1029 MiB (discarded, see notes/overcap.log); chunked, it measured 435–555 MiB.
  K4D10Z.Roots dispatches over the 120 roots (`res_root`).
* **Survivors (gensurv.py -> K4D10Z.Surv).** Hub 0 has degree 8, the other two hubs ≥ 7, degsum ≤ 42. F1: a P7-free set
  missing a hub has ≤ 3 vertices. F2: every admissible pair covers the hubs.
* **Bridge (K4D10Z.Bridge, Mathlib).** `big34_9_of`.
  * QH branch: no C-edge from U leaves U∪Q, so |C| ≤ 3 + 3a + e(C[Q]) ≤ 49.
  * Survivor branch: n_x ≥ 8. If x misses a hub h, then x has ≤ 3 Q-neighbours, hence ≥ 5 W-neighbours, all adjacent to h,
    so deg h ≥ 12. Otherwise hub 0 has degree ≥ 11.
* **K4D10Z.Big9** `big34_9_holds`. **K4D10Z.Thm**: unconditional `c8free_strongClique_le_d10` (+ maxDegree, Fin N).

Build: `big9/b9all.sh` (Sound, Chk, Root, parts, Roots, Surv; RESUME=1 restartable, stops at the first failure), then
lean/rebuild_asm.sh (K4D10Z section; it also contains the b9all steps). Sources regenerate:
`gcc -O2 -o gs9e gs9e.c && ./gs9e > trees.txt && python3 gen9.py && python3 gen9lean.py 400 4 && python3 gensurv.py`.
By default gen9lean.py/gensurv.py write to big9/genlean/ (src/K4D10Z/{Root,Roots,P/*,Surv}.lean, modules.txt, build_list.txt,
surv.txt), so compare with `diff -r genlean/src/K4D10Z ../lean/src/K4D10Z` and `cmp genlean/build_list.txt build_list.txt`;
`--out DIR` chooses another directory and `--install` writes into ../lean/src and big9/ (the shipped layout).
gs9.c / gs9b.c / gs9c.c / gs9d.c are earlier prototypes, used only for measurements.
