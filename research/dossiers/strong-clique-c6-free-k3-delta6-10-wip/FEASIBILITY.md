# STRC6/d6 FEASIBILITY: closing k = 3 for Delta = 6..10 (focus Delta = 6) with the Delta = 5 SAT pipeline
Status: EXPLORATORY PREP NOTE (2026-11-29 ~14:30 PST, written by the coordinator, no agy session). No claims. Not reviewed yet
(a fresh Neon xhigh critique is queued: STRC6/BRIEF_D6CRIT.md). Only light work done: an arithmetic cell estimator and 10 tiny
base-encoding CEGAR probes (pysat CaDiCaL, ulimit -v 1.2 GB, nice 19, timeout 90 s each, all on /tmp). No LRAT, no cake_lpr,
no Lean, no CNF files written, W=29 untouched and still paused.

## 0. Target
k = 3, Delta = 6: show every C6-free G with maxDegree <= 6 has strong clique number <= (2k-1)(Delta-k+1) = 5*4 = 20,
i.e. refute T = 21. Sharp: hairy K5 with 2 pendants per core vertex (15 vertices, 20 edges). Delta >= 11 is the LDBUILD target
(PROOF_1A); Delta = 4 (11, conjecture fails) and Delta = 5 (15) are done (#152 for Delta = 5). Remaining gap: Delta = 6..10.

## 1. How the Delta = 5 pipeline scaled (from RESULT_D5_v2.md, d5_batch/BATCH_REPORT.md, STATUS.md)
| quantity | Delta=4 (T=12) | Delta=5 (T=16) |
|---|---:|---:|
| general ReducedWitness cells (lemma4_bounds) | 34 | 72 |
| after C6-specific lemma (e1) | - | 59 |
| SAT leaves (anchor-profile split (k11,k10,k01), k10>=k01) | 34 | 180 |
| max CNF (vars / clauses) | - | 5,395 / 34,504 |
| raw / core CEGAR cuts (total) | - | 5,618 / 2,623 |
| total LRAT (xz) | ~87 MB | 78.9 MB (32.2 MB) |
| peak cake_lpr RSS (single leaf) | ~400-600 MB est. | 936 MB on (16,9)(0,4,3) |
| total certify wall (cadical+cake) | 24 s | 40.5 s (+69 s independent re-encode) |
| Lean emitter / Soundness module peak RSS | - | 1.90 GB / 1.92 GB (EmitC6_D5, SoundnessC6_D5) |
The single hardest leaf was always in the mid band r0 = 8..9 (n near the general-graph UNSAT phase transition).

## 2. Delta = 6, T = 21 with the same encoding (estimator d6/est.py)
est.py implements the ReducedWitness arithmetic used by lemma4_bounds (r0 range from hT_tight / hT_bound; lemma3_master_budget;
lemma4_b_all_eq; lemma4_O_bound; handshaking; parity at r0 = 2*Delta for odd Delta). Validation: it reproduces exactly the 34
Delta=4 cells and the 72 Delta=5 cells (maxND5 = 13,18,21,22,23,24), and its base-CNF max vars for Delta=5 r0=5,6 (1,677; 3,233)
equal BATCH_REPORT's. Base CNF = cegar_d4.cnf_gen (no profile split, no anchor C6 pre-seeding, no CEGAR cuts), so real leaf
CNFs will be larger (Delta=5: up to ~1.4-2x base after cuts/T2a).

Delta = 6 result: **151 general cells** (matches the independent count in NEXT_STRC6.md section B, also 151; Delta even => no
parity pruning at r0 = 12).
| r0 | n range | cells | base CNF at n_lo (vars/clauses) | base CNF at n_hi | profiles (k10>=k01) |
|---:|---|---:|---|---|---:|
| 6 | 7..22 | 16 | 539 / 987 | 5,552 / 14,026 | 9 |
| 7 | 7..26 | 20 | 539 / 988 | 7,886 / 22,772 | 12 |
| 8 | 8..30 | 23 | 1,004 / 1,927 | 10,701 / 35,263 | 9 |
| 9 | 9..31 | 23 | 1,296 / 2,619 | 11,828 / 43,058 | 6 |
| 10 | 10..32 | 23 | 1,625 / 3,463 | 12,992 / 51,995 | 4 |
| 11 | 11..33 | 23 | 1,991 / 4,483 | 14,193 / 62,164 | 2 |
| 12 | 12..34 | 23 | 2,394 / 5,706 | 15,431 / 73,658 | 1 |
Max base CNF is ~2.4x Delta=5's base max (6,563 / 25,102 at (24,10)). If every cell with r0 >= 8 were profile-split as at
Delta=5: 36 unsplit (r0=6,7) + 23*(9+6+4+2+1) = 506 = 542 leaves (vs 180). NEXT_STRC6.md B projects 151 -> 112 cells with a
generic (e1) and -> 85 cells / ~371 leaves with a new (e2) lemma (|O| <= 2 at r0 = 10,11, |O| <= 1 at r0 = 12): unverified.

## 3. Tiny probes (d6/probe.py, d6/probe.out; base encoding + pure CEGAR, no LRAT)
| cell (n, r0), Delta, T | status | iters | raw cuts | wall |
|---|---|---:|---:|---:|
| (13,5) D5 T16 calibration | UNSAT | 3 | 100 | 0.01 s |
| (18,6) D5 T16 calibration | UNSAT | 1 | 0 | 0.01 s |
| **(15,9) D6 T20 control** | **SAT** (C6-free model found) | 53 | 2,542 | 3.4 s |
| (7,6) D6 T21 | UNSAT | 1 | 0 | 0.00 s |
| (8,6) | UNSAT | 2 | 50 | 0.00 s |
| (10,6) | UNSAT | 6 | 250 | 0.01 s |
| (12,6) | UNSAT | 14 | 638 | 0.12 s |
| (9,9) | UNSAT | 5 | 200 | 0.01 s |
| (12,12) | UNSAT | 14 | 650 | 0.85 s |
| **(16,8)** unsplit | UNSAT | 67 | **3,300** | **10.2 s** |
Reading: small-n cells are trivial; the encoding is non-vacuous (T=20 control SAT, consistent with the hairy K5 at r0 = 9; the
decoded model was not separately checked). The single mid-band cell (16,8) already needs 3,300 raw cuts unsplit, ~3.7x the
raw cuts of the *whole* Delta=5 r0=8 band (900 over 52 leaves): the mid band r0 = 8..9, n ~ 15..22 is the crux, as predicted.
Not measured (deliberately, heavy): LRAT size, cake_lpr RSS, hardest cells (n ~ 18..30 at r0 = 8,9).

## 4. Bottlenecks and resource gates (current box)
1. **cake_lpr RSS:** Delta=5 peaked at 936 MB on one r0=9 leaf. NEXT_STRC6.md projects 2-6 GB unsplit at Delta=6; the box
   currently has ~2.5 GB available with W=29 paused, and only one heavy job may run at a time. => cube-and-conquer with a
   Lean-proved cover (CubeTree) on r0 = 8,9 leaves is likely mandatory.
2. **Lean emitter / Soundness RSS:** already 1.9 GB at Delta=5 (EmitC6_D5, SoundnessC6_D5). With ~2-3x the clauses and cut lists,
   this likely exceeds the Lean-only gate's comfortable range; emitter must be split per band (one module per r0) and cut lists
   kept generative (anchor tuples defined symbolically, as at Delta=5).
3. **Disk:** projected 300-1,500 MB .lrat.xz (NEXT_STRC6 B); must live on /tmp (118 GB free there); /workspace has 21 GB free and
   W=29 needs >= 21 GiB, so nothing large may go to /workspace.
4. **CPU/wall:** projected 10-60+ CPU-hours (NEXT_STRC6 B), longer with W=29 yields.

## 5. Lean work needed for Delta = 6 (reuse estimate from d5_lemmas / d5_batch)
- lemma4_bounds_6_21 (151 cells; arithmetic, same pattern as BoundsD5), profiles6 + ProfileSortD6 (counts 9,12,9,6,4,2,1).
- (e1) generalization (no_P3_in_O_of_c6Free holds for r0 >= Delta+3 per NEXT_STRC6 B.2) and a NEW (e2) lemma for r0 = 10..12.
- CNFC6_D6 / BridgeD6 / CutsD6_r6..r12 / LeavesD6 / EmitC6_D6 / SoundnessC6_D6 (+ optional CubeTree cover).
- Estimated 1,500-2,500 new LOC, 4-6 build/critique/audit sessions (NEXT_STRC6 B.4).

## 6. Delta = 7..10 with the same blind encoding: not feasible
| Delta | T | general cells | max n | max base CNF (vars / clauses) |
|---:|---:|---:|---:|---|
| 7 | 26 | 254 | 46 | 31,859 / 185,263 |
| 8 | 31 | 442 | 60 | 59,735 / 414,655 |
| 9 | 36 | 639 | 76 | 104,027 / 847,148 |
| 10 | 41 | 958 | 94 | 170,903 / 1,608,592 |
(d6/est_cellcounts.out; max-CNF from the r0 = 2*Delta band.) Blind ReducedWitness SAT grows fast; Delta >= 7 needs the analytic
(PROOF_1A / Tutte-Berge) route pushed down. LARGE_DELTA_OUTLINE_v2 records (paper, UNVERIFIED): |U| = 5 eliminated for all
Delta >= 6; R1-R4 lemmas reaching Delta >= 9; Delta = 8 "realistically SAT-free"; Delta = 7 leaves 1,518 surviving tuples at
|U| = 4. A hybrid (Tutte-Berge-restricted SAT on |U| <= 4 only) may be much smaller than ReducedWitness SAT and should be
piloted against it for Delta = 6 and 7.

## 7. Recommendation (for critique)
1. Delta = 6 via the existing pipeline: plausible but expensive; main risk is cake_lpr RSS / LRAT size on r0 = 8,9.
   Rough success estimate (inherited from NEXT_STRC6 B.4, not re-derived): 35-55% as is, 55-70% with (e2) + C&C.
2. Before any batch: run the NEXT_STRC6 B.3 six-leaf pilot (with LRAT + cake_lpr under run_low_d5.sh, one job at a time, /tmp only,
   only while the memory gate is open), with its go/no-go criteria. Not done here (heavy).
3. In parallel (paper, cheap): extend PROOF_1A downward (Delta = 10, 9, 8) once LD3 lands, and design a Tutte-Berge-restricted
   SAT encoding for |U| <= 4 at Delta = 6, 7; compare its cell counts with section 2 before committing to ReducedWitness SAT.
4. Order if pursued: (e2) lemma on paper + Neon check -> pilot -> go/no-go -> Lean lemmas -> batch -> audit.

## Files
d6/est.py, d6/probe.py, d6/runprobe.sh (scratch copies), d6/probe.out, d6/est_D6_T21.out, d6/est_cellcounts.out.
Scripts import STRC6/cegar_d4.py read-only.
