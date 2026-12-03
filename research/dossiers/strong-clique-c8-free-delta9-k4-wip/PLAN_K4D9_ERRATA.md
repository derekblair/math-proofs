Binding errata to PROOF_K4D9.md (coordinator, native, 2026-12-03 ~05:55 PST); source: CRITIQUE_K4D9.md (Neon, GO-WITH-RISKS) + native exp01-exp04
Status of the Δ = 9 plan after errata: GO-WITH-RISKS for Phase 0 only. Lean is BLOCKED until Gates 0A-0C pass.

E1 (BLOCKING-1, (7,0)) The g = 0 downward-closure reduction is unsound whenever the closing lemma uses C_in. The C_in-free filters
   (weight-8/SDR, ext7, K4P) stay valid downward. Any C_in-aware closure must cover every (F, n, g) with g = e(G[U]) − C_in and every
   C[U] ⊆ G[U] with g edges removed. exp03 (native census, exp03/census70.py) gives the open orbits after w70d + ext7 + K4P as:
   g = 0: 114 (305 raw, 50 F), g = 1: 23 (50 raw), g = 2: 4 (5 raw), g ≥ 3: 0. That is 141 (F, m, g) orbits in total, which
   matches the critique. The C_in-demand + 5-path closure handles 32/141. 109 have NO algorithm yet. Gate 0A (below) is the first
   kill criterion.
E2 (BLOCKING-2, (4,3)) R1–R5 leave 1 OPEN vector (Q = K_{2,5} = C7_10_289, G[U] = K_{1,3}, m = (6,8,8,8), all labels 0). FIXED
   computationally (native exp02, exp01/sweep43_r6.py). The new rule R6 runs at each wcheck leaf. For each u, its nW distinct W-neighbours each
   need a minimal admissible cover S ⊆ N_Q(a). A multiset of nW covers must respect the per-Q-vertex spare
   D − |lam(b)| − deg_Q(b), with no conflicting pair. S and T conflict when two distinct W-vertices with N_Q ⊇ S, T close a C8
   through two disjoint C[Q]-paths of 6 vertices in total. The rule is sound because conflicts are monotone under supersets and
   spare is an upper bound. Self-test: 7,753 random conflicts each confirmed as a real C8 by brute force (0 bad).
   Results: full Δ = 9 sweep 4,888/4,888 CLOSED, 699,043 leaves (max 10,142). Δ = 10 calibration 147/147 CLOSED (15,098 leaves). The
   critique's independent R5′ also closes it (5,732 leaves). This is a Python certificate search, NOT Lean; the Lean checker
   (K4D9G.Check) must implement R6 or R5′ with a soundness proof.
E3 (BLOCKING-3, (2,5)/(1,6)) The 21.5k-leaf 9v tree was (3,4)-QH-pruned and is invalid here. Use the NO-QH 9v e ≥ 19 tree
   (critique: 39,080 leaves, about 747 modules, 2,589 labelled survivors) plus the explicit 9v→10v and 10v→11v attachments, and handle
   disconnected intermediates. exp04 (genc8d7, D ≤ 9, dense-free) counts are: 11v e ≥ 25: 882 connected / 885 all; 10v e ≥ 22:
   343 / 344; 9v e ≥ 19: 395 / 397; 8v e ≥ 16: 392 / 424. The disconnected additions are tiny (1–3 graphs at 10v/11v). Gate 0B.
E4 (MAJOR-1) K4D10M.K4P/Classes are NOT reusable verbatim (2-set vs full degree). Write K4D9M.K4PCap (3-set, cap[v]); recount.
E5 (MAJOR-2) Budget. (4,3) needs about 14.7k–17.9k V-modules. The realistic total is 27k–37k modules and 16–36 h sequential.
   Calibration: the Δ = 10 scratch rebuild was 7,882 modules in about 10 h of wall time with stops. Q6 needs degree sorting
   (4,944 → 153 masks), and Cell dispatchers must be split to ≤ 60 arms.
E6 (MAJOR-3) Ctx.adm List.range (2^q) on q = 8..10: replace it with minimal-cover DFS or witnesses; stress-test in Gate 0C.
E7 (MAJOR-4) Drop Lemmas Q3/Q3′. All 26 (5,2) residues close with K4D10M.LQ.lemmaQ verbatim, via SL's common neighbour a of x and z.
E8 (MAJOR-5) Big34_9: 60 disconnected labelled survivors need a .disc leaf. w6d/w70d trees need ≤ 60-leaf splits. The Δ = 10
   precedent T94 sits at 999 MiB.
E9 (MINOR-1..4) Record the extra target-sanity searches: the best is still 42. Fix the 11v idx 9 classification (degree-9
   saturation). Close (1,6) 8+6 abstractly. Swap the (4,2) F/G[U] labels (closed by lemmaQ). Add the (3,4) u = 3 e_out = 22 count.

Revised Phase 0 (in order; any failure is NO-GO for Lean and means going back to the mathematics):
 0A (7,0): a solver-free closure of all 141 (F, m, g) orbits, cross-checked on sampled real graphs; ≤ 200k leaves. OPEN: no algorithm yet.
 0B (2,5)+(1,6): the sound 9v→10v→11v extension verifier closes 100%; ≤ 3,000 modules.
 0C Lean memory stress: 3 synthetic worst-case modules (packed (4,3) Ctx with q = 8 .full leaves; (3,4) q = 10 .full; the worst w6d/w70d
    tree), each ≤ 900 MiB VmHWM under c.sh.

## Errata from REVIEW_K4D9_LEAN.md (Neon review of CertX/R6B/R6: PASS, 0 BLOCKING / 0 MAJOR) — 2026-12-03 10:45 PST
- L-M1 (MINOR-1, World.lean:40-42): `Hyp` bundles static well-formedness (`cqlt`, `Fdeg`, looplessness via `cQ`), so ¬Hyp
  would be vacuous on malformed parameters. **Resolved:** new K4D9P.WF (`wfB`, `wf_static`) checks it by `decide` for X1, X2,
  X3 and K25 (`wfX1..3`, `wfK25`). The build checks it for every certified vector.
- L-M2 (MINOR-2, gen/emitX.py:97, gen/emit6.py:117): a trailing cap-skip could be misclassified. Soundness was never affected
  and there are 0 cap-skips in the current vectors. **Fixed:** only `('skip','cond')` entries are popped.
- L-I5 (INFO, GATE0C.md:46): the K25 module count read "33 + Final". **Fixed:** "32 + Final (33 total)".
- L-I6 (INFO): stale generator header comments. **Fixed** in gen/ctx.py:1, gen/emitX.py:19 and gen/emit6.py:21,181 (docstrings
  only).
- L-I1..I4 (INFO): only ← of cQ is used, exact port, r6all 2^q at q ≥ 9, and X* close without a Final. No action needed.
- G0A-1 (native finding): GATE0A P3W's hypothesis r0+r1+r2 ≥ cap+3 is implied by r0+r2 > cap and r1 ≥ 3. It was dropped from
  K4D9A.p3w; the rule is unchanged.
