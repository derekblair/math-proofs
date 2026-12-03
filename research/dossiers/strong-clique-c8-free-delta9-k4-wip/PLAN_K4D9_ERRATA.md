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

## Errata from REVIEW_K4D9_LEAN.md (Neon review of CertX/R6B/R6: PASS, 0 BLOCKING / 0 MAJOR) — 2026-12-03 10:37 PST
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

## Errata from REVIEW_K4D9_LEAN2.md (Neon review 2 of K4D9A/K4D9B/K4D9Z/K4D9P.WF: PASS, 0 BLOCKING / 1 MAJOR / 4 MINOR) — 2026-12-03 11:03 PST
- L2-M1 (MAJOR, generator drift, not soundness; gen0b/emitsc.py:17, gen0b/emitd9.py:10): both still emitted `public import
  K4D9B.SCB` (Mathlib, 1069 MiB over cap) while the checked-in S/H10, S/H11, D/All import the core `K4D9B.SCD`. **Fixed:** both
  emit `K4D9B.SCD`; regenerated S/H11, S/H10, D/All are byte-identical to the checked-in modules (emitsc_all.py already used SCD).
- L2-m1 (MINOR, emitsc.py:13): a silent `else` fell back to sc9. **Fixed:** explicit `sc9` branch; an unknown SRC exits with an error.
  The no-op `.replace('), (', '), (')` (emitsc.py:36, INFO) was removed.
- L2-m2 (MINOR, gen0b/emitatt.py:28-40): partial inline checks. **Fixed** in the probe emitter: whole-step `verify_attach_step`
  before emitting, range checks for `.c8` vertices and the `.deg` vertex, `w != v` in the degree count, `elif kind == 'iso'` and an
  error on unknown kinds; regenerated A/H11 is byte-identical. The production emitter emitatt_all.py already ran
  verify_attach_step. Att.lean:37 (`CS.deg` without `w ≠ v`) is sound because `Inv` forces a loopless child. **Deferred:** switching to
  `degA` would rebuild all 528 A-modules for no soundness gain; noted for the (2,5) bridge.
- L2-m3 (MINOR, QH25.lean:16-18, emitqh.py:19-20): `qhOK` checks neither `ecount = 25` nor `2a < need`. Python verified both for all 14
  leaves (e = 25, a ∈ {3,5}). **Deferred to the B3 bridge:** `ecount 11 A = 25` is a concrete `decide` there, and the
  B3 known-gaps list now includes it.
- L2-m4 (MINOR, Ax.lean): the axiom audit prints sample leaves only. **Covered by B6:** the final assembly prints axioms for the
  top theorem, whose closure contains every leaf.
- L2-I1..I4 (INFO): the P3W sum condition is implied (= G0A-1); general vs 0/1/2-SL oracles; `deg9OK_sound` takes an `Inv`
  subgraph, so the bridge must supply exact `g = has A` for `ecount`/`degA` (added to the B3 gaps); dead helpers (emit0a.py:59-60,
  Close.lean:77). No action.
- **Update 11:43 PST: the deferred minors are now closed.**
  - L2-m2: new K4D9B.AttDeg (core; built rc=0, 244 MiB) with `filter_len_mono`, `deg_sound` and `attDeg_sound`. For a loopless
    `g ⊇ child n P Nb`, `attOK … (.deg v)` gives v < n+1 with more than 9 g-neighbours w ≠ v. The 528 A-modules are unchanged.
  - L2-m3: gen0b/emitqh.py also emits `qe<k> : ecount 11 A = e ∧ 2a < 43 − [e > 25] − e` (by decide +kernel) for each of the 14
    QH25 leaves. Q0..Q2 are regenerated (the qh theorems are byte-identical, now importing K4D9B.SCD as well) and rebuild in B0.
  - L2-m4: there is now a full axiom audit. K4D9B.AxL.Cmd adds `#audit_axioms prefix…` (core `collectAxioms` over every imported
    constant under the prefixes; it fails on anything outside propext/Classical.choice/Quot.sound). K4D9B.AxL.SelfTest checks
    that it accepts standard constants and rejects K4D9B.AxL.Bad.usesBad (a deliberate axiom; built rc=0). gen0b/emitax.py emits
    K4D9B.AxL.A (all 528 attachment modules) and K4D9B.AxL.Z (all other B0 modules: Roots → every P part, S/Q/D/T10, Att, AttDeg,
    WF). They are queued as lean_probe/buildB0x_list.txt right after B0.

## Errata from REVIEW_K4D9_LEAN3.md (Neon review 3 of the (4,3) glue + B5 cells: mathematically 0 errors) — 2026-12-03 14:06 PST
- L3-B1 (BLOCKING, compile only): K4D9V.Graph called `w5_` while gen5_9.py emitted `w6_`. **Fixed** before the review finished:
  gen5_9.py has ROOT = "w5_" and the K4D9V tree was regenerated; K4D9V.Graph and K4D9F.B5 compile (rc=0).
- L3-m1 (MINOR): stale Δ = 10 K4P thresholds behind NOK4=1 in s5_9.py / s6_9.py. **Fixed:** NOK4=0 now exits unless
  ALLOW_D10_K4P=1 (only for reproducing the Δ = 10 tree); outputs unchanged (tree6_9.pkl byte-identical, s5_9 156 leaves / 0 open).
- L3-m2 (MINOR, cosmetic): copy-paste names/docstrings. **Fixed:** `K4D9V.w50Closes_of_graph`; header notes in s5_9.py/s6_9.py.
- L3-I (INFO): QT.E10.Root has 730 flat imports; measured 329 MiB, so no restructuring is needed.

## Errata from REVIEW_K4D9_LEAN4.md (Neon review 4 of the (3,3) close: QHV, Q33.*, k6_in_33, C33, B8) — 2026-12-03 15:47 PST
- Verdict PASS: 0 BLOCKING, 0 MAJOR, 0 MINOR, 11 INFO (sha256 65e294f2…baa82). **No errata to fix.**
- INFO notes recorded only: `HQ` keeps just the ← direction of cQ (sufficient); `openCell9_33` leaves its `hb` hypothesis
  unused (re-derives the tighter bound directly); DESIGN_NU §4.3 omits R4 while the Lean (Q33/R.lean, Q33/K17.lean) correctly
  includes it.
