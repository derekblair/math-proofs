# Quagmire independent audit: #262 D=5 grouped-enhanced certificate @73e659c5

Date: 2026-12-07 (PT). JSON sha256 0317cb3f…cada6. Verdict: **PASS** (conditional; see scope).

## Independent implementation (written from CoupledSuffixConeGap.md §1-3, GroupedEnhancedCone.md, format note in c74dcc6c only)
- quag_d5.c: tail-type enumerator (rules (a)-(c) of §1, degree budget, z-stop, D-stop, short complete tails),
  interleaving DP (forward/backward ideal-path counts), exact rows (internal 3C-E, cross 3X-E, tail-lower 3L-E),
  grouped ideal T / induced-order Q enumerator with sum over linear extensions and gcd normalization,
  exact SAT validity on horizon m+8, terminal exact rows. int64 counts with overflow guards, __int128 dots.
- tree.py: own prefix tree. Children = all 9-bit masks (root nonzero). Invalid = exact SAT UNSAT (degree<=5 +
  transitivity clauses). Terminal = no pending edge, exact check. Else record (checked by quag_d5) or own exact
  1-/2-row certificate, else expand.
- Frozen sha256 before any look at Cleveland's code: FROZEN_BEFORE_DIFF.sha256. After the freeze I only added a print-types command (Y) for the diff; enumeration and arithmetic unchanged (FINAL.sha256).

## Results
- All 9,627 records (5,798 O / 3,829 G) nonnegative against my own rosters: 839,757 O + 1,942,763 G = 2,782,520 exact
  column checks, 0 negative, 0 empty rosters, 0 bad indices. 5,407 records are tight (some column dot = 0).
- Tree: 151,039 child masks tested, 135,703 SAT-invalid, 1 terminal (not a counterexample), 294 expanded,
  9,627 records used (unused 0, at invalid nodes 0), 5,414 nodes closed by own exact certificates
  (2,762 single-row, 2,652 two-row), 0 open, max depth 5. Record depths 133/4,317/2,650/2,375/152.
- The 5,414 own-certified nodes are exactly the SAT-valid nodes Cleveland's run removes with its `structural`
  filter. That filter (two neighbourhood-dominance rules in the code) is NOT described in the D5 write-ups and is
  uncertified there; my closure does not use it.
- Roster comparison (diagnostic, after freeze, by evaluating his unmodified functions): ordinary type sets identical
  at all 9,921 nodes (1,611,496 types); grouped candidate count and distinct-column count identical at all 9,921 nodes
  (3,908,725 candidates; 4,123-node totals 2,790,509 / 2,787,464 = his groupOrders/groupCols); column VALUES identical
  at all 9,627 record nodes. Missing types: 0. Extra types: 0.
- stats.tailColumns=1,604,433 is not a roster size: the exporter stops a node's column loop at the first all-negative
  column. Full ordinary roster over the 9,921 nodes is 1,611,496 (typesMax 911 matches).

## Negative controls
- NC1: each record perturbed (drop last weight / shift single row): 7,915 of 9,627 rejected. NC1b: largest weight -1:
  4,168 of 6,442 rejected.
- NC2 (drop a type): at node [1,3,7,25] a unit-perturbed weight vector passes with ordinary type #295 dropped
  (295 columns, 0 negative) and is rejected by the full roster (296 columns, 1 negative).
- NC3 (end-to-end tamper): record [1,3,3,6] with one weight removed -> tree reports 1 open node ("badrecord").

## Scope
D=5 bounded-incomparability is a known case (thin-poset results). This is partial progress on the certificate route,
not a solution. G records (3,829) remain conditional on the #317 shared-weight bridge (no capstone theorem yet).
My check also relies on the written §1-§3 reductions (majority order, exact factorization, tail-lower rows) and on my
SAT validity being correct. No Lean (other lane).
