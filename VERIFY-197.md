# PR 197 verification, updated 1 January 2027

**PARTIAL.** The starting head was `831441d671e54197eec6c94b83e96ee97e0da404`.
It contained two Markdown reports, seven Lean files, six Python programs
and a shell driver. It had no dedicated PDF or verification receipt.
Merge `9e2aaed2ef` incorporated master `0129199622` and its separate
[canonical URM development](lean/docs/urm-treewidth-kotzig.md).
The new proofs use that development. The [paper](preprints/general-urm-treewidth/paper.pdf)
and [source](preprints/general-urm-treewidth/paper.tex) cover the
[forest dossier](research/reports/2026-11-29-general-urm-treewidth/README.md)
and its counting companion, with the canonical reduction in Section 7.

## Bakkie math-formalize101-197

**PARTIAL, 1 January 2027.** The separator packet now has concrete
ordered forest transitions and a graph-level optimum and exact
histogram at every slot count. The measured signed controller
includes addition and comparison. The packed controller retains
multiplicities but still charges arithmetic within calls. The full
elementary bit bound and the remaining Mathlib dossier are open.

I fetched the clean PR head `9b28d3c60eab8601f4ff5e20e5c058872683dbca`.
PR 197 was a mergeable draft with three queued checks. Checkpoints
went to `research/general-urm-treewidth-ethtight` and
`lane/math-formalize101-197` from the existing worktree.

### What the packet proves

* `7804ac37a5`, `56b8c35464` and `b28a3f0fae` identify the
  [graph and its input](research/reports/2026-11-29-general-urm-treewidth/URMForestGraph.lean) on all vertex words
  and the [actual numbered instructions](research/reports/2026-11-29-general-urm-treewidth/URMForestSchedule.lean)
  of the separator script. The promise is looplessness and distinct
  unordered edge keys. The masks may disagree. The [rules](research/reports/2026-11-29-general-urm-treewidth/URMForestOrdered.lean)
  exchange the canonical initial label with the zero query. They
  keep the numbered solver's comparison order. Reachable offers
  never use the fallback or the truncation. The [table proof](research/reports/2026-11-29-general-urm-treewidth/URMForestTables.lean)
  covers both binds at joins, losing scores before collection and
  tied collisions, even when the coefficient vanishes.
* `b28a3f0fae`, `049eb7499f` and `0a97bd995b` feed the actual
  operands to a [split and ripple pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRippleWorker.lean)
  followed by measured insertion. The rival controller still needs
  key room. The [signed forest version](research/reports/2026-11-29-general-urm-treewidth/URMForestRipple.lean)
  works at every width. Its [extra time allowance](research/reports/2026-11-29-general-urm-treewidth/URMForestBudget.lean)
  over the controller with unit arithmetic calls is
  $D2^{2J+H}(10R+11)$ for $D$ nodes and $R$ payload bits. The extra
  peak allowance is at most $6R+11$ bits. The proof includes vacant
  positions and an upper bound in terms of treewidth and input sizes.
* `fd47cae2fe`, `049eb7499f` and `534ebaa6c9` put a signed score
  and a residue modulo $2^{(m+1)^2}$ into the existing field for
  $m$ records. The [list evaluator](research/reports/2026-11-29-general-urm-treewidth/URMForestDirect.lean)
  derives all dimensions from packet bits. The [padded controller](research/reports/2026-11-29-general-urm-treewidth/URMForestExecute.lean)
  takes $m$, the input weight parameter and $R$ as parameters.
  The [digit proof](research/reports/2026-11-29-general-urm-treewidth/URMForestDigits.lean) recovers every integer
  coefficient. `24218dc02c` proves [Residue.end_to_end](research/reports/2026-11-29-general-urm-treewidth/URMForestHistogram.lean).
  Both routes produce the same reply and preserve the input suffix.
  Reading the reply leaves an arbitrary further suffix untouched.
  Absence means infeasibility. A present score is attained and
  maximal over uniquely restricted matchings satisfying both masks.
  Each digit counts optima of the indicated size. The signed controller
  returns the score projection of this same graph answer.
* `534ebaa6c9` and `84378282cf` repair the ring map, filtered
  family and conditioned-count proofs, carry calculation, equality
  assumption for value calls and power bound. The [numbered indices](research/reports/2026-11-29-general-urm-treewidth/URMRadixIndex.lean)
  satisfy both inverse laws under their coverage assumptions.
  [Residue.wired, fields, work and gates](research/reports/2026-11-29-general-urm-treewidth/URMForestWires.lean)
  apply to the emitted program. Its biased value wires decode to
  the packet score and the same residue digits. With $k=(m+1)^2$
  and $s$ score bits, the value gate allowance is
  $D2^{2J+H}(33k^2+7k+35s)$. Local operation counts and value gates
  are separate charges. Neither is a bound on all controller steps.

### Build and audit

Lean 4.35.0 ran directly with `-M49152 -j1 --trust=0` on every
invocation. A single lock serialized compilation, tests and replay.
The output tree started empty. Only missing modules and changed
proofs with their dependents were built. All nine package revisions
in [the manifest](lean/lake-manifest.json) matched the installed
cache under `~/lean-cache/mathlib-56a00585/packages/`. The private
object path came first. No installs or Lake builds were used.

The 476 fresh modules comprised 218 Init modules, 18 canonical
URM modules and 240 other Mathlib-based dossier modules. This
includes the complete import closures of `URMForestHistogram`,
`URMForestWires`, `URMRadixStorage` and `URMPostorderHistogram`.
All 476 source and object hash pairs matched. The source scan
found none of `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`
or `unsafe`. The 19 added and six repaired modules compiled with
warnings fatal. They contributed 591 and 190 declaration occurrences
respectively. There were 392 warnings in 92 unchanged modules,
including 174 deprecation warnings.

| Check | Fresh result |
|---|---|
| Init imports and root logs | 312 ordered imports and 157 passing roots |
| Init replay | 21,002 checked, 124 generated unsafe or partial declarations skipped |
| Axiom queries | 1,139 Init and 1,350 other dossier responses matched source order, plus eight canonical queries |
| Closure log checks | 2,314 queries across 423 modules for the packet histogram, 2,045 across 373 for the wire theorem, 892 across 158 for radix storage and 1,166 across 206 for the postorder histogram |
| Program import check | All 35 required reports and the imported dependency marker |
| All-declaration audit | 21,126 Init, 2,039 canonical and 5,802 other Mathlib dossier occurrences |

The 2,497 query names were distinct. All responses and the audit
used only `propext`, `Classical.choice` and `Quot.sound`.
The first Init replay caught two workers independently generating
an equation for `Uniform.cost`. Importing the earlier worker in the
new one removed the duplication. The strict Init replay passed
without changing the duplicate check.

The integrated kernel replay checked 28,736 declaration occurrences
and skipped 231 generated unsafe or partial occurrences. There were
28,947 distinct names. Twenty extra local occurrences were theorems
with identical universe parameters and statements. Nineteen also
had identical proofs. The two stored proofs of
`URMTreewidth.NiceTD.allVerts.eq_def` differ. I replayed all
twenty extra occurrences on two separate branches over Mathlib
with their local dependencies. Three other generated theorems
already existed in the Mathlib base, the two `Option.isNone`
equations and `Fintype.equivFinOfCardEq.congr_simp`. After checking
their types and levels, the replay checked each original local
body at a fresh name to avoid the kernel replay's duplicate shortcut.
A further audit checked all 40 stored proofs for the 20 affected
names, covering 156 direct references. Only the same three standard
axioms occurred. The replay and audit inventories agreed per module.

For reproduction, the evidence directory lists `init-list` followed
by `math-list`, in dependency order. Use a new private output path
first on `LEAN_PATH`, followed by the pinned package directories in
`math-path`. For each module use its relative path in place of
`name` with dots converted to slashes. Use the absolute dossier
directory for `root`, or the repository's `lean` directory for
canonical modules. Create the matching output subdirectories first.

~~~bash
"$tc/bin/lean" -M49152 -j1 --trust=0 --root="$root" \
  -o "$out/$name.olean" "$root/$name.lean"
~~~

Use `-DwarningAsError=true` on the changed sources. The evidence
includes the exact `Replay.lean`, `Audit.lean`, `MathAudit.lean`,
`Integrated.lean` and `Variants.lean` checks. For the two replays
append `--run`, the script path, the toolchain root and the module
names in order, using just the Init list for the first replay.
For the audit files pass the file path directly. Retain the same
memory and serial settings throughout.

### Runtime and document checks

* The [Init driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh) `FineTest` ran 5,496
  operand pairs, 79,872 adder steps, 234,120 split-and-add steps,
  159,744 measured comparison steps and 700 signed insertions taking
  144,775 steps. Both selected Lean runtime tests used fatal warnings.
* The [Mathlib driver's](research/reports/2026-11-29-general-urm-treewidth/check.sh) `ForestRun` exercised the actual
  list reader and packed reply on nine packets. It tested the empty
  graph, reversed endpoints, forbidden and compulsory edges,
  contradictory masks, negative and tied optima, a two-child score
  of $-8$ and independent input and output suffixes. Two disjoint
  optional zero-weight edges returned residue 81, with base-eight
  digits $1,2,1$. These runs used present rows. The full padded
  schedule is covered by the proof.
* Seven Python checks passed with bytecode disabled. These were
  `urm-kruskal-compression-audit`, `urm-level-audit`, `urm-nice-audit`,
  `urm-packet-histogram-audit`, `urm-program-audit`, `urm-radix-audit`
  and `urm-transition-audit`. The packet comparison covered 394
  packets, 245 infeasible cases, 78 ties and 1,092 joins. The radix
  check covered 493 histograms and 200,305 wrapped values.
* Both shell drivers passed syntax checks. All 123 Python sources
  parsed. The synthetic repair-log test covered 6,925 queries with
  eight acceptances and 110 rejections. The full driver's 1,698
  dossier modules have 2,406 ordered local imports. This was a
  static check of the full driver. Only the named build, replay,
  audit and runtime stages were executed.

**Paper.** `c8991121d9` updates the [source](preprints/general-urm-treewidth/paper.tex),
[PDF](preprints/general-urm-treewidth/paper.pdf), catalogue, READMEs and
[proof map](lean/docs/general-urm-treewidth.md#pending-jobs-and-signed-optimization).
[Pages 64–70](preprints/general-urm-treewidth/paper.pdf#page=64)
cover the pending jobs, signed workers, forest transitions, packed
reply and value bounds. Two cached, untrusted Tectonic renders
with `SOURCE_DATE_EPOCH=1798632000` gave byte-identical 151-page
PDFs, TeX logs and extracted text. Page references checked, including
visual inspection of pages 68–69. The TeX logs had no warnings,
box diagnostics, missing glyphs or unresolved references. The
renderer printed system Fontconfig warnings. PDF SHA-256
`d8847bf2ea87dfaa525a8977f0fed3cc2d784a49dccc6d4b1653808ae25dc61a`.

**Remaining work.** Route the descriptor stack, counted name files
and inherited requests with elementary steps. Produce the actual
ordered forest alternatives, including the scans and canonical
key search, with time and scratch bounds. Connect the packed value
arithmetic to those steps. Establish the simultaneous peak and
overall bit-time theorem from packet bits. Complete the remaining
Mathlib dossier build and audit. This receipt does not certify the
later static-program, register, serialization or incidence drafts.

**Evidence on bakkie.** The private directory
`~/projects/math/scratch/math-formalize101-197.UYLCWlUU/` retains
the call list, logs, scripts and manifests. All 630 entries in
`evidence.sha256` verified. The build cgroup reported
24 GiB, with zero limit hits, OOMs or OOM kills. The requested
Lean flag stayed at `-M49152` throughout. The private object and
render directories were removed. At `c8991121d9` PR 197 was a
mergeable draft with three queued checks. The changed relative
links resolved and the diff from `9b28d3c60eab` passed
`git diff --check`.

| Evidence file | SHA-256 |
|---|---|
| `evidence.sha256` | `559a2a9020fe63f023580c5807a634fe572c9c33a644c3816d755b4420d7f8ef` |
| `sources.sha256` | `831d5d59ab9072f596747a9079a6925505c7142a0dd0dcc97143d13e08a3f4c1` |
| `objects.sha256` | `e0860eef700a1c0668abda8bdb9e1ad0e0103024e63bb8d58563328674e79bab` |
| `extra.sha256` | `2b916493ede2959153d697e81ce1e2eb3d38fbcb23b2e5b62b9880a748362f3e` |
| `extra-objects.sha256` | `c3e1e1b37890b6aa9019e909fb35baba4f50e5122baf7fb20b24e7b40fec0df1` |
| `checked.log` | `06c65af60d8139af0eba2ce4c27dee6f96f3d04d3a0092a7f07d686b1208b32d` |
| `combined.log` | `bc89bb6677a3eb0c4774b0c70aa2bfaadeb98a3a4ec08ce00471cfb92cd85cde` |
| `logs/Replay.log` | `13e27385e1712d7d661d5924849f095d0e42a39cc7cfd491478b1fe14d47b1f2` |
| `logs/Audit.log` | `22af1ed0cb65fd2458b46ca3ba88a5baee41664a9d891b865301cea56fbbf598` |
| `logs/MathAudit.log` | `874d78bd5d1d511edd99474622afa9853bc502ba9cf1e7fc4977c6d7bfa06b77` |
| `logs/Integrated.log` | `7962db2ee845792b7d80a9c34d2fbf5440551b20c84ae4fae85d3c17fff08e36` |
| `logs/Variants.log` | `a93d29144e285c0d041626e5e6cbc34de6a73962b64e79eb06913b65388077f6` |
| `logs/ForestRun.log` | `292e55b313ebec4c4858e1029256dc4f4cc82cc5ee6d0c9f2e7dad3ce1dfcf1f` |
| `logs/FineTest.log` | `f21f507d50aab7b857c7db15439cd98e271eeed074b0a97aadf8ec7d9f2428b3` |

## Bakkie math-formalize100-197

**PARTIAL, 1 January 2027.** The signed packet controller now
measures and compares the actual words on a hit. Compact rival
tables fit its key field through nine slots. Separately, the
numbered forest rows and rank proposals fit at every slot count.
[ForestTrial.run](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestTrial.lean) is a simulation
of supplied lists with modular products. It does not yet supply
the ordered forest rules or a graph optimum for this representation.

I fetched and confirmed the lane was clean at PR 197 head
`94fb13b0ef4bd6e10d8748a77cf070b2c2c3ab88`. The PR was a mergeable
draft with three queued checks. I pushed checkpoints to
`research/general-urm-treewidth-ethtight` and `lane/math-formalize100-197`.
The work used the existing worktree and installed Lean 4.35.0.

### New results

* `1a0b1681cc`, `5c3d41edc2` and `7972cdc8c4` give a
  [batch lookup](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBatchProbe.lean) with dictionary
  restoration. Complementing its flags feeds the
  [edit scanner](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBatchFlags.lean), including on
  zero-bit names. For [rival normalization](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBatchCosts.lean)
  a validity bit prevents overloaded entries from matching. The batches
  agree in order with the actual offers before collection.
* `151b4bad69` and `5c3d41edc2` replace the agreeing half of the
  bitmap by the candidate's own load. [Compact.recover](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCompact.lean)
  still preserves a different choice with this load. For $b$ slots
  the directory has length at most $1+2^b$ and the key needs
  $j=b+2^b$ bits. The [table bound](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCompactBounds.lean)
  is $S=2^j$. At nine slots 521 bits fit in 822. At ten, 1,034
  bits exceed 912. The two evaluators of [Bitmap.packet](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSignedPlan.lean)
  work at every width.
* `3c628b5b9f`, `5c3d41edc2` and `7972cdc8c4` prove the two
  payload lengths at each hit and [use the full signed word](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFullScore.lean).
  [Measure.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMeasure.lean) constructs the unary
  clock, competes and restores the winner in $4R+4$ steps with at
  most $4+3R$ bits. [FineInsert.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFineInsert.lean)
  incurs at most $4R+5$ extra transitions per insertion. On simple
  packets when the key fits, [FinePacket.run](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFinePacket.lean)
  gives the optional optimum, retained suffix and bounds to halt.
  It still charges one transition for a proposal.
* `10ea741080` and `7972cdc8c4` give a [ripple adder](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRipple.lean)
  taking $2R+2$ steps and at most $3+2R$ bits. One operand pair
  aligns with each actual offer. [OfferBudget.total](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOfferBudget.lean)
  bounds the sum of normalization, addition and comparison over
  the list evaluator on prepared tapes. See the [cost formulas](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#pending-jobs-and-signed-tables).
* `850b5efe4c`, `48aaf78730` and `54ddd0a39b` prove a left inverse for
  [numbered row fields](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestKey.lean), including
  both dimensions, endpoint order and inactive ranks. The empty
  row maps to zero. [ForestPins.exhaustive](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestPins.lean)
  visits each rank assignment exactly once, including ties and gaps.
  An optional inactive choice and the filtered visits fit
  $1+(7b+2)^{7b+1}\le 2^H$. The controller returns the zero-key
  result of any such bounded supplied lists.
* `337a81e571` connects the [packet representation](research/reports/2026-11-29-general-urm-treewidth/URMForestPacket.lean)
  to [numbered Mathlib rows](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean). The radix scan
  retains exactly the [simultaneous refinements](research/reports/2026-11-29-general-urm-treewidth/URMCells.lean)
  with no repeated codes. Filtering by a supplied partial emission
  rule preserves order. Each emitted pair corresponds to rational
  ranks satisfying both comparison tables, and every such emission
  occurs. This does not supply the emission rule itself.

### Verification

The [Init driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh) includes the new modules,
roots, audit imports and tests. From the repository root, the full
standalone check uses a new private absolute directory for `out`.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

I ran the module, root, replay, audit and selected runtime stages
separately. All Lean calls used a common serial lock and
`-M49152 -j1 --trust=0`. The object directory started empty.
As the proofs changed I rebuilt affected sources and dependents.
Init compilation and the five runtime tests made warnings fatal.
Earlier suites retain their previous results.

* All 215 Init modules compiled from source with 306 ordered
  local imports. The 154 root checks passed. Every one of the
  1,127 distinct `#print axioms` responses matched its query in
  order, 1,048 with dependencies and 79 without. Source scans
  found none of `sorry`, `sorryAx`, `admit`, `native_decide`,
  `axiom` or `unsafe`. All 215 source and object hash pairs checked.
* Kernel replay over Init checked 20,716 declarations and skipped
  124 generated unsafe or partial declarations. The axiom audit
  covered all 20,840 declarations, including 940 in 16 new Init
  modules. Both inventories agreed per module. Only `propext`,
  `Classical.choice` and `Quot.sound` occurred.
* Both shell drivers passed syntax checks. All 123 dossier Python
  files parsed. The synthetic log test covered 6,832 queries with
  eight acceptances and 110 rejections. The Mathlib driver's 1,679
  modules have 2,372 ordered local imports.

### Mathlib coverage

I verified all nine cached package revisions against
`lean/lake-manifest.json`. I used the existing build products in
`~/lean-cache/mathlib-56a00585/packages/`, with the private object
directory first on `LEAN_PATH`. Direct Lean calls kept the memory
flag and serialization in force. I did not invoke Lake or install
any dependencies. All 18 canonical URM modules built, including
`Mandatory`, `CountDP`, `Main` and the umbrella. I built the 13 dossier
modules through `URMCells`, followed by
`URMForestPacket` with warnings fatal. Interrupted commands left
no completed objects for `URMExterior` and `URMSlotLift`. I resumed
at each missing object. The existing `URMReduction` and
`URMTraceNames` emitted six linter and deprecation warnings in total.

The 32 modules passed the source scan and hash checks. The audit
covered all 2,606 declaration occurrences, 2,039 canonical and 567
in the dossier. The 93 dossier axiom queries and eight separate
queries on the canonical headlines and recovery theorems used
only standard axioms. The combined log check through
`URMForestPacket` matched 1,115 queries from 207 modules, including
its Init dependencies. The recorded `canon` and `focus` lists give the order. For a
reproduction, set `root` to the absolute Lean or dossier directory
and append the pinned library directories to `LEAN_PATH` after
`out`. Create the target subdirectories before building each source.
The new dossier module also uses `-DwarningAsError=true`.

~~~bash
"$tc/bin/lean" -M49152 -j1 --trust=0 --root="$root" \
  -o "$out/$module.olean" "$root/$module.lean"
~~~

The first combined replay rejected a repeated generated theorem,
`URMTreewidth.maxWeightURM.congr_simp`, in the canonical `DP` and
`Reduction` modules. An inventory found exactly one repeated name.
I replayed the 227 declarations in their common prefix over Mathlib
and the checked `ForestPins` imports. I replayed `Reduction` from
that prefix, then the main branch from the same prefix, including
the other reduction declarations. Both copies of the shared theorem
went through the kernel. I checked equality of their universe
parameters, statements and proofs before joining the inventories.
Of 2,605 distinct names, 2,579 were kernel checked and 26 unsafe
or partial declarations were skipped. This separate replay leaves
the Init driver's duplicate rejection intact.

I did not run the full Mathlib driver. This receipt covers only
the named builds. The earlier receipts for other parts of the
dossier remain historical.

### Runtime checks

| Script | Result |
|---|---|
| `FineTest` | 5,496 score pairs, 79,872 addition steps and 159,744 measured comparison steps. 700 signed insertions took 144,775 steps. |
| `BatchTest` | 360 edit batches took 24,340 steps. 28 normalization batches took 480,358 steps. |
| `ProfilesTest` | 1,024 files agreed with the oracle. 232 were infeasible, 184 had negative optima and 78 exceeded one input word in magnitude. There were 26,542 requests, 26,288 offers, 27,033 products, 10,619 key tests, 962 competitions and 25,326 retained rows. |
| `GridTest` | Three complete padded empty-graph schedules with suffixes, each with 128 events after the key reduction. |
| `ForestTest` | 216 numbered rows, nine empty roots, 8,477 rank functions for zero through five pins and a negative-score join with competition. |

The signed-file tests use present operand tuples. Only the empty
graphs exercise a complete padded grid. The forest example checks
a supplied signed algebra. A separate private `MathTest` recovered
a Mathlib row and tested simultaneous comparisons for zero through
four pins. Without visible constraints the counts were 1, 1, 3, 13
and 75. A full increasing order gave one solution in each case.
Requiring the opposite order as well excluded all cases from two
pins onward. A Python enumeration independently checked these totals
and the numbers of emissions after a parity filter.

**Paper.** `a9724ae738`, `bf9e78bc63` and `3ca25db5a4` update
the paper, catalogue, READMEs and [proof map](lean/docs/general-urm-treewidth.md#pending-jobs-and-signed-optimization).
[Pages 64–68](preprints/general-urm-treewidth/paper.pdf#page=64)
cover the traversal, signed tables, comparison, subroutine charges
and forest interface. Two final [cached Tectonic builds](preprints/general-urm-treewidth/README.md#rebuild)
at `SOURCE_DATE_EPOCH=1798632000` produced byte-identical 150-page
PDFs, TeX logs and extracted text. I inspected pages 1, 64–68 and
149–150. There were no TeX warnings, missing glyphs, box warnings
or undefined references. Tectonic also printed system Fontconfig
warnings. The PDF SHA-256 is
`e70b11752c49f9aaf3a62725444f43ae88b94a986ad86c69a160919d9d577df8`.

**Evidence on bakkie.** The private directory
`~/projects/math/scratch/math-formalize100-197.TfGaySgX/` retains
logs, exact test sources, reproduction scripts and hashes. All
320 manifest entries verified. Across both builds I checked 247
source and object pairs and 1,228 distinct query names. The cgroup
limit was 24 GiB. I kept the requested `-M49152` on every invocation.
There were no memory-limit or OOM events. I removed my private
build and paper render directories. Changed relative links resolved.
The draft was mergeable with three queued checks at `3ca25db5a4`.
The diff from `94fb13b0ef4b` passed `git diff --check`.

| Evidence file | SHA-256 |
|---|---|
| `sources.sha256` | `4bc1c87e4fe5f17d0194f268cc1bf009511938f0e3dc2fc22a33bcfdec2a2098` |
| `objects.sha256` | `572cd246936b408a5da4c28ecf9f91d016648983e1448c3ec464f3515c5e5d47` |
| `extra.sha256` | `3cca48eacd8cb85f033774619c5d1ded6f8509c017a8a44346a8a4a7dac3e4f7` |
| `extra-objects.sha256` | `95a66d6c3bfc1e2dd939a00e21e912e8de09de91e49fdf4f5ae7947d043d7c5f` |
| `checked.log` | `149f3cb8dc68cf44bd48d13413113655b5b4fe4a9ab1ba58d514cc4de385020d` |
| `logs/Replay.log` | `fcf4fb8c50eb3c97e9f3d0ec49deecc6c487da2d1e63dea8bce190dcb23e68c9` |
| `logs/Audit.log` | `677499ab15a7ddebb438cd0bae40abdbf71320d1fcde5ed7caed0cafa80113bd` |
| `logs/MathAudit.log` | `3af7ed4c1b7394a608f5e1c4308c7c1e81831ab2bc94d7083b7378947aaf7c31` |
| `logs/Branches.log` | `5d8c0bae46711a54cc49cec59f4bb0ef38a3c74fd6284fcc96ff75e50e12b53b` |
| `final.log` | `a4b666291e94bef59ea8f276a01a8ef6ffdc5d53cdf29976c29a0789c8f4375d` |
| `SHA256SUMS` | `0de664cb520a97be9e7b4510b2b7e4cd97d6244a3774c9f816b4bc8fb36fdda4` |

**Remaining work.** Construct and route the counted files, inherited
requests and raw proposal stacks. Charge copying and temporary space
inside jobs. Connect normalization and score addition to dispatch,
including the full grid. Prove the ordered forest transitions and
range invariant, connect them to the graph and histogram solvers,
and bound classification, canonicalization, simultaneous storage
and overall bit time. The verified rival tables remain doubly
exponential. Exact-width search still has its factorial cost.

## Nibbles math-formalize99-197

**PARTIAL, 1 January 2027.** The new [signed packet theorem](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSignedPlan.lean)
returns the same optional maximum as the exhaustive record reference
on simple files. Its list and padded evaluators work for every slot
count. The new proof uses sets of possible rivals and has a doubly
exponential table bound in the slot count. The smaller forest
recurrence and the overall bit bound remain open for this controller.
The [proof map](lean/docs/general-urm-treewidth.md#pending-jobs-and-signed-optimization)
and [cost formulas](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#pending-jobs-and-signed-tables)
give the scope of the checked results.

I fetched and confirmed the reused checkout was clean at PR 197 head
`c080648f77443894c8b5a4e36c09620a50c80eda`. The PR was draft and
mergeable with three queued checks at entry and again at `64cfccfde3`.
I pushed checkpoints to `research/general-urm-treewidth-ethtight`
and `lane/math-formalize99-197`. I used the existing toolchain
and private memory-backed build output. There were no installations,
new worktrees, staging checkouts or project build trees.

### What changed

* `ffe1d516ae`, `ffb8418d35`, `d8008b1a53` and `fc678b2019` give
  [witnesses for each rival entry](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWitnesses.lean) and prove
  [Profiles.equivalent](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOptimal.lean). Only the candidate obeys
  the masks. The rival must pass every comparison at a dropped slot.
  Its agreement bit distinguishes the candidate itself from a different
  choice with the same degrees. Every stored score is attained and
  every live candidate has an equal-key representative of at least
  its score. The result includes infeasibility and negative optima.
* `ffb8418d35`, `d8008b1a53` and `1ccf317281` implement both
  [descriptor walks](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPending.lean) with pending jobs. Their
  [writer](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingCost.lean) measures width and passes the
  directory to both children, delaying additions until each child's
  turn. For $m$ records the walks take at most $4m+5$ job transitions.
  Separate bounds cover the [total limits](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingFuel.lean)
  supplied to four kinds of subroutines and [storage](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingSpace.lean)
  at every job boundary, including directory copies and output fields.
* `d8008b1a53` and `2180881f8a` count [first-hit insertion](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTariff.lean)
  and [work on the computed tree](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphExtent.lean). Write
  $L=2^{b+1}$ and $S=2^{b+L}$ for $b$ slots. With $D$ nodes the list
  recurrence uses $Q\le DS^2$ operand requests and $a\le2Q$ offers.
  It uses at most $2a$ additions and $aS$ key comparisons. Competitions
  plus the sum of table lengths equal $a$.
* `2180881f8a`, `be4ea30d36` and `a9c6bb0c20` prove [exact packed
  tables](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphExactRows.lean) and [ordered branch and answer laws](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSignedRows.lean).
  The sign position is independent of padding. Translation maps the
  accepting key to zero. One proposal bit suffices. The list evaluator
  and complete padded schedule both recover the suffix and optimum
  from packet bits. The [physical controller](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSignedPacket.lean)
  uses the new writer and a family parameterized by two score lengths.
  Its key field fits the $b+L$ bits through eight slots. At nine slots
  the bitmap needs 1,033 bits and the controller allows 822.
* `d7556e75cd` supplies a separate [bit-stack competition](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDuel.lean).
  Given a unary clock for the bits below the sign, it compares two
  padded $R$-bit scores and returns the larger in $2R+2$ transitions.

### Verification and reproduction

The [Init driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh) includes these four new
runtime checks and the earlier suites. To reproduce the full driver
use a new absolute private output path for `out` from the repository root.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

I ran the module, root, replay, audit and new runtime stages separately,
starting with an empty object directory. A lock serialized the work.
The runner waited for other Lean processes on the host to clear.
Every Lean invocation used `-M24576 -j1 --trust=0`, with warnings
fatal for module builds and the new runtime scripts. I built the
179 prerequisites fresh, then added 20 modules. Source hashes and
dependency timestamps controlled rebuilds. The first combined replay
detected a duplicate `Typed.pair.eq_1`. A diagnostic identified 18
repeated generated equation declarations. `225ea0b578` shares the
earlier equations through imports. After rebuilding the affected
modules and dependents, replay passed with duplicate rejection intact.

* All 199 Init modules compiled, with 278 ordered local imports.
  All 138 root checks passed. The 1,064 distinct `#print axioms`
  reports matched in order, 987 with dependencies and 77 without.
  The module sources contain none of `sorry`, `sorryAx`, `admit`,
  `native_decide`, `axiom` or `unsafe`.
* Of 19,904 declarations, kernel replay over Init checked 19,786
  and skipped 118 generated unsafe or partial declarations. The
  separate axiom audit covered all 19,904, including 1,034 in the
  20 new modules. Both inventories agreed per module. Only `propext`,
  `Classical.choice` and `Quot.sound` occurred. All 199 source
  hashes and 199 object hashes checked.
* Both drivers passed `bash -n` and all 123 Python files parsed.
  The synthetic log self-test covered 6,762 queries with eight
  acceptances and 110 rejections. The Mathlib driver lists 1,662
  distinct modules with 2,342 ordered local imports. **I did not run
  the Mathlib build.** This checkout lacks the dependency build tree
  and the disk floor precludes creating it.

### Runtime evidence

The four new scripts matched the driver and their outputs agreed
on both runs. I retained the earlier suites at their recorded results.

| Check | Observed result |
|---|---|
| `PendingTest` | 336 descriptors, 4,560 job transitions, 468,234 units of supplied subroutine limits and 412,053 writer transitions. The tests check descriptor order, retained input, deferred edit credit, duration, boundary peak and final script, including zero-bit names and repeated records. |
| `ProfilesTest` | 1,024 files from all 64 simple graphs on four vertices, eight mask settings and two orientations and orders. Of these, 232 were infeasible, 184 had negative optima and 78 had magnitude above $2^{96}$. The oracle counts forbidden rivals among the three possible disjoint pairs. Independent degree-vector enumeration reproduced these totals. |
| `GridTest` | Three fully padded empty-graph runs with 2,048 events each, input score widths of 1, 4 and 97 bits including the sign, and a preserved suffix. |
| `DuelTest` | 10,992 competitions in 214,704 steps with 5,364 right winners. The inputs cover all pairs at widths 1 through 6 and selected 97-bit extremes, with zero or five padding bits. Independent totals agreed. |

`ProfilesTest` compared each list answer with the oracle, checked
the ordered packed rows, and tested the controller's score format
using one proposal bit and present operands. It recorded 26,542
requests, 26,288 offers, 27,033 additions, 10,619 key tests, 962
competitions and 25,326 retained rows across nodes. It did not run
the full physical controller grid on nonempty graphs.

**Paper.** `dd6a1b6521` and `64cfccfde3` update the paper, READMEs,
catalogue and proof map. [Pages 64–66](preprints/general-urm-treewidth/paper.pdf#page=64)
give the bounds, rival invariant and signed encoding. Two final
[cached Tectonic builds](preprints/general-urm-treewidth/README.md#rebuild)
with `SOURCE_DATE_EPOCH=1798632000` produced byte-identical 148-page
PDFs, TeX logs and extracted text. There were no TeX warnings, missing
glyphs, undefined references or overfull or underfull boxes. I inspected
pages 1, 64–66 and 147–148. The PDF SHA-256 is
`7e412e7605e6db36f1ea3bf92686846598921a55b0c1c8d64ac600f24014e8ba`.

**Evidence on nibbles.** The private directory
`~/projects/math/math-formalize99-197.ByZiEXb9/` retains the logs,
scripts and hashes. All 331 manifest entries verified. The 12 GiB
cgroup recorded no memory-limit or OOM events. I removed the
192 MiB private memory-backed build and render directory. Relative
links in seven documents and the catalogue entry resolved. The diff
from `c080648f7744` passed `git diff --check`.

| File | SHA-256 |
|---|---|
| `evidence/sources.sha256` | `449ab9426da4b278a21ac18597c7a7160b3feca4ab7ff1bac9fa2df010cb7dca` |
| `evidence/objects.sha256` | `6a24afed132f6121b28011e86bfd1d9c1be84e7e3802dcb3e5b3326826738eec` |
| `evidence/checked.log` | `8c332aefe34d3fb4aff53ffff542eccedbc8daaa381987189a63b10ac72910b5` |
| `evidence/Replay.log` | `c54e2f579caf983de801ca610935199f12d43a8caf1d08583b81381cb1424994` |
| `evidence/Audit.log` | `73f7d5044381f981efe327c85ee3347a9c5541ce29c37a0061cecde5a21eaf4c` |
| `evidence/DuelTest.log` | `0bdd9ad6f0a020e5a058580a6d375e66941faeeb59aebdf4e6e2c6b475dd8e75` |
| `evidence/GridTest.log` | `d51264944c130c5328201c48f8eefee7357493a4c141f9afaf9cb4cc9a38167a` |
| `evidence/PendingTest.log` | `eb55e935c3759ed88d3bc17bfcee5688814b5dfd48dbf6b7a5b086c0e6ecbbad` |
| `evidence/ProfilesTest.log` | `9b18e8fa1e2378c6c77985b91c39d2c495e7972dbe72528a4425470ce7d71027` |
| `validate.log` | `78c2f225df40dfb024e85f1e5af29458b6540163bdbd123a5154c8c293950bd7` |
| `SHA256SUMS` | `d1d50fba7858864f830ec437b8f83fed492b85ef0b22902d277a4d49941278c9` |

**Remaining work.** Account for elementary tape routing, copies,
lookups, inherited requests, edit flags and temporary space inside
the jobs. Integrate the competition pass with its clock. Implement
proposal generation, normalization and signed addition with bit
costs. The rival sets prove a score for the record criterion. They
do not prove histogram counts or the sharper forest table bound.
Prove the smaller representation and ordered forest rules, connect
them to the graph solver and show simultaneous space and total
bit bounds. The separate exact-width search remains factorial.

## Nibbles math-formalize98-197

**PARTIAL, 1 January 2027.** [Response.typed](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphResponse.lean)
uses the same controller for every width. It depends on two local
rules and their laws. [Decision.run](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDecision.lean)
supplies concrete rules for ordinary matching feasibility.
[Reference.optimum](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReference.lean)
computes the signed optimum for the record definition of unique
restriction by exhaustive search. The efficient signed recurrence
and its overall bit bound remain open in this development.

I fetched and confirmed the reused checkout was clean at
`22917838d46991f9f125a8107971be844bf0e27e` on draft PR 197.
GitHub reported three queued checks. Checkpoints went to both
`research/general-urm-treewidth-ethtight` and `lane/math-formalize98-197`.
I used the installed toolchain and private memory-backed output
in the existing checkout. No installations, new worktrees, staging
checkouts or project build trees were needed.

### From local tape operations to matching tests

* `faa3a17049`, `bd1b220593` and `903dd2ea36` generate the three
  clocks from the slot register. [Issue.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphIssue.lean)
  keeps the gate's proposal and zero test through both operand
  reads, disposes of the addresses and clears the clocks.
  [Opcode.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOpcode.lean)
  restores the script while reading the current command without
  width parameters. [Splice.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSplice.lean)
  competes once on the first hit or appends on a miss, then
  restores skipped rows. The time allowance is $6F+J+V+4$.
* `903dd2ea36` and `143e05dee6` connect the [ordered absence flags](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSelector.lean)
  to the actual edit writer and compute a [junction](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphJunction.lean)
  from four counted files. The order agrees with keeping the
  last occurrence of each surviving name. The passes handle
  zero-bit names. The surrounding descriptor walks still use lists.
* `143e05dee6` and `12761c1fe1` use the [physical worker](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOperate.lean)
  in the packet-to-reply proof. [Degree.root](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDegree.lean)
  relates slot counts, masks and signed score to the original
  records. Required edges suffice for ordinary feasibility.
  [Feasible.packet](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFeasible.lean)
  gives a padded answer. The single decision program uses empty
  payloads and observes a saved delimiter at halt.
* `17942a9422` and `766a2f1208` compare two choices' loads at
  drops. [Rival.certificate](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRival.lean)
  includes rivals that violate the masks. The exhaustive reference
  ranges over $2^m$ subfiles for each role. Filtering by a choice
  witnesses completeness, even for repeated records. The proof
  gives infeasibility or an attained maximum, including negative
  scores. It gives no multiplicity result. Two opposite required
  edges of a four-cycle can pass the ordinary test and fail this one.

### Reproduction and verification

From the repository root use a new absolute private output path
for `out`. The [Init driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
also includes the runtime suites of earlier tranches.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

I ran the checks in stages, starting with an empty object directory.
A lock serialized the local checks. The runner waited for other
Lean work on the host to clear. All local Lean invocations used
`-M24576 -j1 --trust=0`, with warnings fatal for module builds and
the five new runtime checks. I retained successful source hashes
and compiled only missing, failed, changed or dependent modules.
`a3c1af1ac0` and `f056d74faf` correct development diagnostics,
including an imported namespace collision in the gate proof.
The first combined replays detected duplicate Lean-generated
equations for `Dispatch.step` and `Dispatch.cost`. One wrapper
exited with status 143 while waiting. I checked that the lock
was free before resuming. `b87157e80e` and `a4373a05c8` use direct
equalities in the worker proofs and fix a deprecated rewrite in
the reference solver. I rebuilt the affected modules and their
dependents. The final replay retained the duplicate check.

* All 179 Init modules compiled fresh, with 250 ordered local
  imports. All 118 root checks passed. The 962 distinct axiom
  reports matched in order, 889 with dependencies and 73
  without. There were no occurrences of `sorry`, `sorryAx`, `admit`,
  `native_decide`, `axiom` or `unsafe` in these sources.
* Kernel replay on Init checked 18,762 declarations and skipped
  108 generated unsafe or partial declarations. The separate axiom audit
  covered all 18,870 declarations, including 1,491 in the 14 new
  modules. Both inventories agreed per module. The only dependencies
  were `propext`, `Classical.choice` and `Quot.sound`. All source and
  object hashes checked.
* Both drivers passed `bash -n`. All 123 Python files parsed.
  The log self-test covered 6,660 queries with eight acceptances
  and 110 rejections. The Mathlib driver lists 1,642 distinct
  modules and 2,314 ordered local imports. It was **not run**.
  This checkout lacks a Mathlib build tree and the disk constraint
  rules out creating one.

### Runtime evidence

These are the five new checks. Earlier signed-table experiments
were left at their recorded results. I checked the executed scripts
against the driver text and recomputed the case totals independently.

| Check | Observed result |
|---|---|
| `Banks` | 1,902 selectors in 160,032 steps, 3,804 linked edits in 397,708 steps and 4,189 junctions in 1,032,077 steps. The final tapes, restored counts, ordering, exact times and peak allowances agreed. |
| `SpliceTest` | 5,819 insertions in 210,104 steps, including 1,533 with repeated keys and 2,702 hits. The tests check competition order, call count, frame contents, first hit, storage growth and duration. |
| `OffersTest` | 1,260 offers in 3,693,060 steps with 126 zero flags, 189 competitions, 279 new rows and 792 misses. The physical worker preserved the word and script and returned the expected bank at slot counts 1, 2 and 4 and score widths 0, 3 and 67 before the sign. |
| `Guards` | 140 files and replies, 271 joins, 1,141 record choices and 12,857 profile comparisons. Direct endpoint and integer checks found 87 legal ordinary matchings, 43 with negative scores, and five distinct rivals to legal candidates. There were 90 infeasible files and ten files with tied ordinary optima. |
| `Optimum` | All 64 simple four-vertex graphs with six mask settings each. Among 384 comparisons, 109 were infeasible and 92 had negative optima. In seven cases ordinary feasibility held but unique restriction failed. The oracle uses the three possible disjoint pairs, including forbidden competitors. |

The offer harness uses synthetic rules and selected indices.
The ordinary probe uses one branch and a three-bit payload on
files with at least two edges. These checks do not run a complete
$2^{2J+H}$ trial grid on a signed graph packet.

**Paper.** `1b57b20380` and `8e7d08cf01` update the [proof map](lean/docs/general-urm-treewidth.md#the-controller-and-the-matching-tests),
[resource account](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#the-width-independent-controller)
and [pages 62–64](preprints/general-urm-treewidth/paper.pdf#page=62).
Two final [cached Tectonic builds](preprints/general-urm-treewidth/README.md#rebuild)
with `SOURCE_DATE_EPOCH=1798632000` produced identical 146-page
PDFs, TeX logs and extracted text. No TeX warnings, missing
glyphs, undefined references or overfull or underfull boxes
appeared. I inspected pages 1, 62–64 and 145–146. The PDF SHA-256 is
`5101579513f5521ff0a92b7057e80fa3b1c1190f35b139dae68ea3117208cd65`.

**Evidence on nibbles.** The private directory
`~/projects/math/math-formalize98-197.iiYhw9iU/` retains the
logs, scripts, source and object hashes. All 287 manifest entries
verified. The 12 GiB cgroup recorded no memory-limit or OOM
events. I removed the 183 MiB private memory-backed build and
render directory. Relative links in seven documents and the catalogue
entry resolved. The diff from `22917838d469` passed `git diff --check`.

| File | SHA-256 |
|---|---|
| `evidence/sources.sha256` | `4ede36507d5fbcda83c281f98b865ba61e589cc54c70d2bc3e9f4c5a6f118aab` |
| `evidence/objects.sha256` | `eafa49ed7d8571995f20c6463dcea832a0a8d63c4af1d4d050eaf5622741a407` |
| `evidence/checked.log` | `1ada5320ac3aee34039c4bb990f46992e01009281afe33d1f9c1e9bfbc8e6cd7` |
| `evidence/Replay.log` | `16978b5a1daf7b66e27b54cef36c89777b30bf71d10909078045f14aba90b4cd` |
| `evidence/Audit.log` | `61512ac76d123701bc6c074fe27e7ae7c67f60d1e0867a74a56dd4c63c376d73` |
| `evidence/Banks.log` | `7706b20363fff67cb58a33f40ebfd942973fdd763966db466f2217361a1293eb` |
| `evidence/SpliceTest.log` | `3b36741732ffb7438600367b3db9b629d675f7674c615bfd1f61b6d8567da15f` |
| `evidence/Guards.log` | `3d154acc194f8dede9e3c864fc4de6ef773748e2c0b1c8a441a9da38e38e3c94` |
| `evidence/OffersTest.log` | `52505f51a17583faf513fec97420f61ab33a9df95497d6f8963dc8d152daf339` |
| `evidence/Optimum.log` | `cfafa6cf4f2e839ea144ccfc409b1819cdf8a2266ea62146bcedaeebb3c33172` |
| `validate.log` | `fb5d07b3253df20eb303ae1832f90a0521da17ec301b57cf3c4e4b4654b20a2e` |
| `SHA256SUMS` | `32981cec98040ac51ce10fe99bb9d66cdbfdbfce319816d3d34d87912bed6fd9` |

**Remaining work.** Implement both descriptor walks with measured
width, pending stack, routing of counted name files, inherited
requests and per-child slot maps. Supply bounded signed matching
formats and prove ordered enumeration, competition and readout for
the efficient typed rules on this tree. Charge the internal costs
of proposal generation and competition, including classification,
forest and canonical tests, arithmetic and their working stacks.
Relate the result to the matching solver and the simultaneous
space bound. The record reference is exponential in file length.
The separate exact-width search retains its factorial cost.

## Nibbles math-formalize97-197

**PARTIAL, 1 January 2027.** [PacketReply.run](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPacketReply.lean)
runs from a valid packet and suffix to a presence bit and a payload
or zero padding. It is a program family for given fixed-width row
rules. Two descriptor sweeps, gate setup and keyed update are macro
transitions. Their internal list costs are excluded. The signed
matching interpretation and the uniform bit bound remain open.

After fetching I confirmed the reused checkout was clean at the
draft PR head `ce2f9012fff0`. GitHub reported three queued builds.
Checkpoints went together to `research/general-urm-treewidth-ethtight`
and `lane/math-formalize97-197`. I used the existing worktree and
a private memory-backed output directory. No dependency installations,
new worktrees, staging checkouts or project build caches were needed.

### From the address file to the reply

* `8acbfa0b5d`, `ab8381a169` and `f9714f6d18` split the trimmed
  preorder by a pending-root count. On each child support the parent
  junction agrees with that child's exterior. This gives the
  [ordered descriptor traversal](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFringeWalk.lean)
  with a finite directory and reversed unary slots. The [payload pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGathered.lean)
  copies both masks and the signed word by record position.
  `d53cc216b9` adds the endpoint reader and
  [Routed.produces](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRouted.lean).
  No tree or writer fields need be supplied.
* `f9714f6d18` and `d53cc216b9` bound each frame and the waiting
  stack, use [both operand readers](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAttended.lean)
  on every offer and identify the [saved root](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSession.lean).
  The cursor advances only on the last offer of a command, even on
  a miss. The reversed frame scan returns the first table hit. A
  present zero payload retains its flag. `8b22aa35bc` connects all
  phases for a supplied query and adds the [slot audit](research/reports/2026-11-29-general-urm-treewidth/urm-routed-audit.py).
* `292cc793ff` counts the score width and spent node marks during
  execution. The [terminal counters](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRuler.lean)
  write the zero query and $u+1+(D+1)(2J+H+2+DH)$ padding marks.
  `206fe7a0ba` lifts local ordered enumeration and competition laws
  to [typed tables and answers](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRefine.lean).
  `7ee088c016` constructs the local functions by
  [indexing bounded alternatives](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOrdinal.lean)
  for decodable fixed-width formats. It preserves order and
  multiplicity without requiring commutative competition.

### Reproduction and verification

From the repository root, choose a fresh absolute private output
path for `out`. The [Init driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
includes the following checks and the earlier runtime cases.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

I ran the driver in stages with an exclusive lock, an empty private
object directory and one invocation at a time in this checkout.
Lean 4.35.0 used `-M24576 -j1 --trust=0`, with warnings fatal for
the module builds. The host was busy. I observed short overlaps
when another worktree launched independently during a local check.
I added an idle interval after detecting other Lean jobs and waited
for capacity. No other session was changed. Several shell wrappers
exited with status 143, including while waiting. I confirmed the
lock was free before resuming. No complete timing is available for
the interrupted runs. Successful source hashes were retained and
only missing, failed, changed or dependent modules were built.

* All 165 modules compiled fresh, with 227 ordered local imports.
  `7bc5b124ed` and `969d96f75b` correct development diagnostics
  including pending-root induction, counter arithmetic, projection
  reductions, event folds and competition rewrites. The first
  combined replay rejected five duplicate Lean-generated equation
  names for `Trim.fetch` and `Script.dummy`. `461f7f948e` uses explicit
  equalities in the affected proofs. I rebuilt the affected modules
  and dependents. No replay check was relaxed.
* The final log matches all 897 distinct axiom queries in order,
  827 with dependencies and 70 without. All 104 root checks
  passed. The 165 sources contain no `sorry`, `sorryAx`, `admit`,
  `native_decide`, `axiom` or `unsafe`.
* Replay over Init checked 17,275 declarations and skipped 104
  generated unsafe or partial declarations. The independent audit
  included all 17,379, including 2,498 in the 28 additions. Both
  inventories agreed per module. The only dependencies were
  `propext`, `Classical.choice` and `Quot.sound`. All 165 final
  source and object hashes checked.
* The two shell drivers passed `bash -n`. All 123 Python programs
  parsed. Synthetic log tests covered 6,595 queries, eight accepted
  examples and 110 rejected examples. The Mathlib driver lists
  1,628 distinct modules and 2,291 ordered local imports. It was
  **not run**. This checkout lacks a Mathlib build tree and the
  disk constraint rules out creating one.

### Runtime evidence

I ran the exports and checks from `Columns` onward. The driver used
the fresh columns for the comparisons. The other older runtime
harnesses were outside this run. The checks exercise individual
phases and small trial widths. They do not exhaust the large
$2^{2J+H}$ trial space of the signed algorithm on a graph packet.

| Check | Observed result |
|---|---|
| Regression data | The columns, grouping, ownership and address exports and three input files matched tranche 96 byte for byte. The independent consumers checked 1,041 packets, 1,029 ownership files, 3,385 trimmed trees and 3,776 slot assignments. |
| `Events` | The width generator took 415,585 transitions over slot counts 0 through 64. For 144 scripts with trial fields of zero to two bits, 18,228 offers took 891,514 transitions. Both lookups ran inside the worker. The decoded script and physical banks agreed at every return, including misses and nested joins. The branch and competition functions here are synthetic. |
| `Replies` | 16,196 readouts took 483,844 steps. Tests cover all lists through three rows on zero-, one- and two-bit keys with three payloads, before and after directional collection. First-hit order, the presence flag and the deeper stack agreed. Two terminal handoffs distinguish absence from a present zero. |
| `Routed` and [slot script audit](research/reports/2026-11-29-general-urm-treewidth/urm-routed-audit.py) | Parse 1,041 packets and use the list ownership output to start physical trimming. The descriptor sweeps, mask and score transfers and disposal took 534,994 routing transitions. The serial pass took 530,485 steps. Every symbol, slot count and time agreed with the independently reweighted named scripts, covering 35,758 commands. |
| Signed interpretation of the slot scripts | On all 1,024 simple five-vertex graphs and five sparse cases with wide signed scores, the Python table operations used just the live slots, including 4,133 joins. Scores and size histograms matched direct enumeration on the original names in all 1,029 comparisons, with 17 infeasible and 379 tied cases. This is runtime evidence for the missing matching interpretation. |
| `RulerTest` | 44 meter traces and 54 zero-key probes, including hits and misses for slot counts 1 to 3, node counts 0 to 2 and score widths 0 to 2 before the sign. The probes took 392,385 steps. |
| `OrdinalTest` | For each list through three rows on two-bit keys and Boolean payloads, compare a leaf, two unary trees and a join under order-sensitive competition. All 2,340 tables with 7,864 rows and 9,360 probes agreed. |
| `Labels` | 2,495 endpoint passes took 274,660 steps, including repeated addresses and zero-width names. The 2,470 nonempty files split in 59,250 steps. All final stacks, times and storage checks agreed. |

The verification wrapper exited while waiting after the signed audit.
I ran the three remaining harnesses in a separate serial call, which
exited successfully. All six additions, four regression harnesses and the two
declaration checks matched the source driver text. An independent
calculation reproduced the endpoint and typed-table totals and all
1,041 routed records.

**Paper.** `e8c24e9c7d` updates the [proof map](lean/docs/general-urm-treewidth.md#from-the-packet-to-a-fixed-width-answer)
and [resource account](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#from-addresses-to-all-five-fields)
to cover [pages 58–62](preprints/general-urm-treewidth/paper.pdf#page=58).
`c5a806ea68` corrects the slot notation.
The final [serial bound](preprints/general-urm-treewidth/paper.pdf#page=56)
uses $b=w+1$ for the actual measured width. The launch estimate in
the map uses one script count. Two [cached Tectonic renders](preprints/general-urm-treewidth/README.md#rebuild)
using `SOURCE_DATE_EPOCH=1798632000` produced identical 144-page
PDFs, TeX logs and extracted text. No TeX warnings, missing glyphs,
undefined references or overfull or underfull boxes appeared.
I inspected pages 1, 56, 58–62 and 143–144. The PDF SHA-256 is
`dbbbd0c071ccfc326757b4c6fcf8e07a68f0a3add244da25309cf33c34e6673a`.

**Evidence on nibbles.** The private directory
`~/projects/math/math-formalize97-197.h2fkmrEp/` retains source hashes,
logs, harnesses, reference exports and checks. All 280 manifest entries
verified. The 12 GiB cgroup recorded no memory-limit or OOM events.
I removed the 175 MiB private memory-backed build and render directory.
Relative links resolved in seven documents and the catalogue entry.
The diff from `ce2f9012fff0` passed `git diff --check`.

| File | SHA-256 |
|---|---|
| `evidence/sources.sha256` | `12ad666d3a05233ed513faa01671f1429d106a733085bd2dd2465ce9624bacec` |
| `evidence/checked.log` | `565406dbd465e292d59010ff9bf035b10953fd271815031fb551fb12cd038c51` |
| `evidence/Replay.log` | `0c8e3ecb5c8ace058e6355802896bfe0fc98e38a779f78a1629b6fb739999e90` |
| `evidence/Audit.log` | `2f78f0e070425f50105fa01df8fbda54cc98671b8cea74a7029ab493755d830c` |
| `evidence/Events.log` | `d17a8de1529dee44c54e87cb8a924f40cc25a47c3e63ca49e23477ec422ba9d4` |
| `evidence/routed.jsonl` | `89370f0c979b6142c12d9214085ca725f83fe3bc72cccdbd365b396d96918a0b` |
| `evidence/routed-audit.log` | `32290b798de9773dee4e6d38d01cc7a7b6ace01b93cecfe8e1be21bb5bde4b56` |
| `validate.log` | `2b217d6e54d6aba02be64492061d74db0906f514f7d855f6147c95c30cc5e0de` |
| `SHA256SUMS` | `fb3c6294871cf91796160403dad8234a3b0d780363fc27285ef6f1faf253c012` |

**Remaining work.** Charge the descriptor sweeps including their
stack, directory operations and selectors. Replace gate setup and
the update call by elementary implementations of command decoding,
proposal extraction, classification, branch generation, forest and
canonical tests, arithmetic, insertion and zero detection. Make the
program uniform in the score and slot widths. Supply a bounded
matching representation, establish the necessary order and width
laws and connect the typed answer on this numbered tree to the
matching solver. The exhaustive solver retains its factorial bound.

## Nibbles math-formalize96-197

**PARTIAL, 1 January 2027.** [Trimmed.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTrimmed.lean)
runs from a packet and arbitrary suffix through separator search,
grouping and physical trimming. It halts with the restored reader
stacks and a preorder of forks and unary record addresses. Its
leaves permute the original positions, even for identical rows.
The local slot allocator, numbered preorder writer, setup handoff
and post-update return have separate proofs. A traversal producing
the writer inputs and a worker producing the updates are still
needed. The general bit complexity theorem remains a written result.

After fetching, the reused checkout was clean at `3c198f0e59fb`,
the head of draft PR 197. GitHub reported three queued builds.
Checkpoints went to `research/general-urm-treewidth-ethtight`
and `lane/math-formalize96-197`. No new worktree, staging checkout
or project build cache was created.

### What the new passes establish

* `165d0cd784`, `a03d613226` and `5d532739dc` develop the
  [trimmer](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTrim.lean).
  One pending bit per subtree suffices to prune empty children.
  Defer the parent fork until the entire local chain is written.
  [Trim.addresses and exactTree](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAddresses.lean)
  justify counting each address once and fetching its original row.
  For $k$ bags, $f$ binary headers and $m$ records the pass uses
  exactly $k(3m+4)+f+m(m+1)+1$ steps. The [resource account](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#from-masks-to-the-trial-desk)
  gives the full run and every prefix bound.
* `dad7e33904` introduces [Occupy.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOccupy.lean).
  Reserve all inherited slots before the first new name, even
  when the corresponding requests arrive later. Given the unary
  requests for a fitting junction of distinct names, the result is
  the exact reversed list of slot words for `Slots.assign`.
  [Dress.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDress.lean)
  wraps a supplied preorder body. [Edits.assignSweep](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphEdits.lean)
  emits selected fields and restores the assignment for reuse.
  [Write.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWrite.lean)
  takes the five field stacks and two widths through to the exact
  numbered preorder with scratch released.
* `fcc374365c` and `cebc650fe2` complete the proofs and composition.
  [Resume.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphResume.lean)
  cancels the shared dictionary prefix by determinism. The least
  admissible storage reserve is a proof quantity. No transition
  computes it. [Pipeline.produces](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPipeline.lean)
  isolates `Routes` between trimming and writing. Its target is
  specified by the endpoint-dependent fields and the three payload
  columns in leaf order. [Handoff.planning](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphHandoff.lean)
  connects grouping and such a writer to the serial setup.
  [Handoff.execute](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphService.lean)
  needs a bounded handler on the script, slot count and optional
  local storage, with the event equation at actual offers. The
  suffix remains parked throughout.
* `76e43b5588` and `fcc374365c` give [Commit.event](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCommit.lean).
  Start with a safe, live, exactly decoded script, the restored
  word, its zero flag, reset operands and the updated accumulator.
  For a positive index return immediately. At zero use the physical
  close even after a miss, with the next operands or root saved
  in the required order. The proof includes an empty saved table.

### Reproduction and checks

From the repository root, choose a fresh absolute private path for `out`.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-column-corrupt.py" "$out/columns.jsonl"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl" "$out/addresses.jsonl"
for check in separator-audit packet-histogram-audit signed-count-replay signed-join-tiny; do
    python3 -B "$d/urm-$check.py"
done
python3 -B "$d/urm-repair-log.py" --self-test
~~~

I used the [Init driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
in stages with installed Lean 4.35.0, `-M24576 -j1 --trust=0` on
every invocation and `-DwarningAsError=true` for the module builds.
A serial wrapper retained successful objects in one fresh private
memory-backed directory. The 122 existing modules took 16 min 46.73 s
including waits, peak RSS 823,088 KiB. The 15 additions followed in
dependency order. Development diagnostics included unary counter
arithmetic, an idle clock restoration, ambiguous field names and
simplification steps that made no progress. I corrected them and
rebuilt affected modules. All 137 final source hashes and object
hashes matched. The final build logs are clean.

* The 137 modules have 183 ordered local imports and contain no
  `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom` or `unsafe`.
  The combined log matches all 767 distinct axiom queries in order,
  701 reporting dependencies and 66 reporting none.
* Kernel replay on Init checked 14,788 declarations, skipping 93
  generated unsafe or partial declarations. The separate audit
  covered all 14,881 declarations including 2,144 in the additions.
  Both inventories agreed per module. Only `propext`,
  `Classical.choice` and `Quot.sound` occurred.
* Both drivers passed `bash -n`. The full Mathlib driver lists 1,600
  modules with 2,247 ordered local imports. It was **not run**.
  This checkout lacks a Mathlib build tree and the disk constraint
  rules out creating one. All 122 Python files parsed. Synthetic
  log tests covered 6,464 queries, eight accepted examples and
  110 rejected examples.

Kernel replay, the declaration audit and all driver runtime cases
completed in 12 min 22.09 s including waits, peak RSS 1,665,268 KiB.
All eleven generated Lean harnesses matched the driver text.
The ownership export completed on its first run in this tranche.

| Runtime check | Observed result |
|---|---|
| Eight packet fixtures | After 4,784,418 planner steps and 18,142 grouping steps, the new trimming phase took 1,053 steps and emitted 374 symbols. All files, run lengths, scratch checks and parked fields matched, including empty input, repeated records, retries and a waiting sibling after failure. Phase changes are counted separately. |
| [Raw address files](research/reports/2026-11-29-general-urm-treewidth/urm-address-audit.py) | 1,029 physical ownership files plus 2,356 allocations of zero to three rows on ordered full bag trees through four leaves. The 3,385 cases took 302,545 trimming steps. All 11,799 addresses and 8,424 forks matched. The parser and shape comparison rejected all 38,182 single-symbol changes, one per output position. |
| Unary slot assignments and selectors | 3,776 cases covering every partial injection through four slots. Both add and drop modes were tested with all selectors through three names and four selectors at four names. The forward sweep used 282,368 steps and the reversed sweep used 264,236 steps, each including assignment. Slot words, selected fields, tags, bodies and exact times agreed. |
| Numbered preorder writer | For the 1,041 packets, start from `Write.start` on the list plan and check each transition, the bound, the final file and empty scratch. Summing the costs of the 35,758 exported commands, including 4,141 joins, and the headers and clock cleanup gives 299,341 steps against 871,808 allowed. The serial pass, clocks and local closes are separate tests. |
| [Signed tables on decoded addresses](research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py) | `40871f27d7` adds a second input mode. Parse the raw physical preorder for each of 1,024 five-vertex graphs and five sparse cases, check against the list shape and use the decoded tree in Python signed tables. The replies matched direct enumeration on every case, including 17 infeasible and 379 tied. Seven additional malformed or reordered files were rejected. This comparison does not prove solver equivalence. |
| Regression checks | The packet, grouping, ownership and cut exports and their three input files matched tranche 95 byte for byte. The ownership audit covered 3,052,128 steps and rejected 18,845 alterations. The packet audit rejected 33,994 corruptions. All 346 directed multigraphs matched enumerated cuts in 809,016 steps. The main, preparation and child writer logs matched the previous run, as did the planner log after excluding the new trim lines. |
| Additional independent checks | 32,768 six-vertex graphs, 512 nine-vertex samples, 32 sparse inputs, three malformed lists, 394 signed packets, 137 signed histograms, 113 unrank queries, 32 optimum histograms, 62 optimum unrank queries and 120 joins with 3,913 order merges passed. |

**Paper.** `fb21c12d59` updates the [proof map](lean/docs/general-urm-treewidth.md),
[paper](preprints/general-urm-treewidth/paper.pdf) and READMEs.
The overview and catalogue were updated in `40871f27d7`. After
shortening the closing summary, two final [cached Tectonic builds](preprints/general-urm-treewidth/README.md#rebuild)
with `SOURCE_DATE_EPOCH=1798632000` gave byte-identical 140-page
PDFs, extracted text and TeX logs. No TeX warnings, missing glyphs,
undefined references or overfull or underfull boxes appeared.
I inspected pages 1, [52–53](preprints/general-urm-treewidth/paper.pdf#page=52),
[55](preprints/general-urm-treewidth/paper.pdf#page=55),
[57–58](preprints/general-urm-treewidth/paper.pdf#page=57) and 140.
PDF SHA-256 is
`5309ec9b6a7c0fcc4d7b5fd569c40521d67a0739f6912419969361fb29d93bbe`.

**Evidence on nibbles.** The private directory
`~/projects/math/math-formalize96-197.rNQkaCO3/` retains the serial
wrappers, build and render logs, development diagnostics, test
harnesses and receipts. All 231 manifest entries checked. The
12 GiB cgroup recorded zero memory limit or OOM events.
The 153 MiB memory-backed scratch directory containing the build
objects and paper renders was removed. Relative links resolved
in the six documents and catalogue entry. The diff from
`3c198f0e59fb` passed `git diff --check`.

| File | SHA-256 |
|---|---|
| `evidence/sources.sha256` | `698b4c1cf246e792b578eccef39355f0b2b4597d62e08906661e2f02b67360a8` |
| `evidence/checked.log` | `f59b9c3ab09db024d25f3f5acca335a19542c386dc5c8921d1996673cde60e09` |
| `evidence/Replay.log` | `0fe280ff16fe795de5dd2dc07a9128f60cd83c629a3434147673314b1774a7cf` |
| `evidence/Audit.log` | `c14f1147966568c816d7e8fbab350df0428617ee49f64510d4b0dc1b188802c4` |
| `evidence/PlannerTest.log` | `25395411a216e2ceca0bf9186dafb18debcc7e7dee918d2c703d8a6edb2d230f` |
| `evidence/addresses.jsonl` | `d81b2f0bb1ea00a08338e383c238a449c37478fce164ec665c965601fd68a37d` |
| `evidence/address-audit.log` | `05569c99a1fd3a6bdd6ef3b26e6ba5ad2f08e58838f7b40badb310c5a8eb3d01` |
| `physical.log` | `7cb1bfd7d425cd090262ce5e2d6fa6277d711e54e416c1a03ff37ec01300f494` |
| `SHA256SUMS` | `40521772b28b03702bffa3aff6d2cfe34e1d42120e74e362cd7a9c375d615994` |

**Remaining work.** Implement `Pipeline.Routes` on the physical
address file. Compute junctions and width, derive inherited
requests and selectors and route the payload and descriptor
fields with scratch cleared. Implement the worker through row
layout, classification, branch generation, forest tests,
canonicalization, signed arithmetic and insertion. Prove the
service invariant across calls including the return handler,
generate the reply and identify the keyed rules with the
matching solver. The earlier exact-width search retains its
factorial bound.

## Nibbles math-formalize95-197

**PARTIAL, 1 January 2027.** Starting from a valid packet with any suffix,
[Allocate.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAllocate.lean)
now produces a file of occurrence masks, one per bag. Each record
goes to the first covering bag in preorder. The final state contains
the exact `Release.start` fields and this file. The saved root, accepted guess,
bag frames, temporary queries and live bits are gone. The proof
bounds the number of steps and storage at every prefix. It recovers
the trimmed grouping and the numbered plan by list interpretation.
A physical producer of the numbered preorder remains open.

After fetching, the reused checkout was clean at `d2daad9accc1`,
the head of draft PR 197. All three checks were queued. The same
checkpoints went to `research/general-urm-treewidth-ethtight`
and `lane/math-formalize95-197`. No other worktree or build cache
was created in the checkout.

### From frames to the first covering bag

* `5917f8235b` adds the [restore pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRestore.lean).
  A physical turn splits the paired endpoints on the way back.
  The two mask columns and signed column never move.
* `4020c963b1` reads both endpoints against one counted dictionary.
  [Mask.one](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMask.lean)
  restores the query clock even for zero-bit names.
  [Mask.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCensus.lean)
  restores both columns and puts the oldest row on top.
* `7a39bd113e` [consumes reverse preorder](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCoverage.lean)
  and [writes the claims](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphClaim.lean).
  Each bag has one header and one bit per original occurrence.
  Only the first hit spends a row's live bit.
* `23cea63dd5` and `8953c222f9` prove that [reading by position](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOwners.lean)
  gives exactly `Shape.assign` and hence `Graph.plan`. The induction
  admits arbitrary live predicates at subtree entry. [Volume.boundFile](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphVolume.lean)
  bounds the successful file by $(2d+1)(1+(4j+1)(1+p))$ symbols
  for $d$ incident names of width $p$ and accepted guess $j$.
  [Groups.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGroups.lean)
  composes the transitions. The [cost formulas](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#from-bags-to-record-positions)
  give $T+A+1$ steps and $4B+A+12$ three-bit units for search
  bounds $T,B$ and post-search allowance $A$. The reserve covers
  data and stated controls, excluding Lean closures and compilation
  of finite control.

### Reproduction and checks

From the repository root, set `out` to a new absolute private path.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-column-corrupt.py" "$out/columns.jsonl"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
for check in separator-audit packet-histogram-audit signed-count-replay signed-join-tiny; do
    python3 -B "$d/urm-$check.py"
done
python3 -B "$d/urm-repair-log.py" --self-test
~~~

I used installed Lean 4.35.0, `-M24576 -j1 --trust=0` and
`-DwarningAsError=true` for the module builds. The local serial
wrapper used the [driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
in stages with one fresh memory-backed output directory. It retained
each successful module and its source hash. All 113 existing Init
modules built in 10 min 12.63 s including waits, peak RSS 823,348 KiB.
The nine new modules followed on the same path. Earlier development
errors included record update syntax, empty scans, a missing type
annotation and unused simplification lemmas. The final module logs
are clean. Replay and the original driver through the grouping
export took 6 min 24.18 s, peak RSS 1,668,068 KiB. A later
comment correction in `0c8d22d410` changed the compiled Mask object.
I recompiled that source and reran kernel replay and the axiom
audit on the final objects. The first appended ownership
export ended with status 143 after 955 complete lines and a partial
line. Its cause is unknown. All 955 complete lines passed the
independent check. I preserved the fragment separately. On the
retry, the outer command session also reported 143, but the timed script recorded exit 0 and all 1,029 records were
present. Rerunning the independent Python audit on those records
reproduced its PASS log byte for byte.

The final export uses the same transitions and checks
every answer symbol and exact run length. The observer checks storage
growth at each transition for the small names and samples every
1,024 transitions for the 257-bit names. The Lean storage theorem
still covers every prefix.

* All 122 source hashes matched. The sources contain no `sorry`,
  `sorryAx`, `admit`, `native_decide`, `axiom` or `unsafe`.
  All 689 distinct axiom queries matched the log in order, with
  626 reporting dependencies and 63 reporting none.
* Kernel replay over Init checked 12,658 declarations and skipped
  79 generated unsafe or partial declarations. The separate audit
  covered all 12,737 declarations, including 797 from the nine
  additions. Module counts agreed and the only dependencies were
  `propext`, `Classical.choice` and `Quot.sound`.
* Both drivers passed `bash -n`. The Init inventory has 159 ordered
  local imports. The full Mathlib driver has 1,585 modules and
  2,223 ordered local imports. I did not run that driver because
  there is no local Mathlib build tree. All 121 Python files parsed.
  Synthetic log tests covered 6,387 queries, with eight accepted
  and 110 rejected examples.

| Runtime check | Observed result |
|---|---|
| Eight packet fixtures | 4,784,418 planner steps, 19 calls and four reloads. After one handoff per run, grouping took 18,142 steps on 14 bags and 56 records. The fixtures cover width zero, repeated rows, reversed endpoints, depth two, retries and a waiting sibling after failure. All restored states, masks, step counts, growth checks and numbered preorders matched. |
| Physical grouping replay | `785eb26159` runs the [new audit](research/reports/2026-11-29-general-urm-treewidth/urm-owner-audit.py) from frames encoded from the list search on all 1,024 five-vertex graphs and five sparse-label cases. Across 3,052,128 steps it checked 1,951 bags, 5,161 rows, 1,421 rows covered in multiple bags and 526 groups receiving no rows. All 11,642 output symbols, trimmed shapes and step counts matched. It rejected all 18,845 altered receipts, including one flip per symbol. |
| Previous packet and cut cases | The 1,041 packets, 1,029 list groupings, 346 cut receipts and the three corresponding input files matched tranche 94 byte for byte. The audits covered 35,758 instructions, 4,141 joins, 278 successful cuts and 809,016 residual steps. All 33,994 packet corruptions and eight altered cut receipts were rejected. Replaying signed tables on the 1,029 list groupings gave 17 infeasible cases and 379 ties, all matching the independent buckets. |
| Regression tests | The controller, separator and writer logs and all seven previous planner results matched tranche 94. These include 10,536 round trips, 259 integrated preparations and 867 synthetic writers. |
| Independent comparisons | All 32,768 six-vertex graphs, 512 nine-vertex samples, 32 sparse inputs, three malformed lists, 394 signed packets, 137 signed histograms, 113 unrank queries, 32 optimum histograms, 62 optimum unrank queries and 120 joins with 3,913 order merges passed. |

**Paper.** `0c8d22d410` updates the [proof map](lean/docs/general-urm-treewidth.md),
READMEs, catalogue, separator report, TeX and PDF. Two [cached Tectonic builds](preprints/general-urm-treewidth/README.md#rebuild)
with `SOURCE_DATE_EPOCH=1798632000` produced identical 138-page PDFs,
extracted text and TeX logs. There were no TeX warnings, unresolved
references or overfull or underfull boxes. I inspected pages 1,
[51–52](preprints/general-urm-treewidth/paper.pdf#page=51),
[56](preprints/general-urm-treewidth/paper.pdf#page=56) and 138.
PDF SHA-256 is
`a8a096769e3f7abb7282a0d0097f2498f82e9d45c7e009210370b540873c214b`.

**Evidence on nibbles.** The private directory
`~/projects/math/math-formalize95-197.fdFoCzuE/` retains the serial
wrappers, build and render logs, diagnostics and the final
`evidence/` receipts. The 12 GiB cgroup reported zero memory limit
or OOM events. All relative paths in the six documents and catalogue
entry resolved. The diff from `d2daad9accc1` passed `git diff --check`.
The scratch objects and render directories were removed.

| File | SHA-256 |
|---|---|
| `evidence/sources.sha256` | `6275d1b50c98aa02abb1f850ace23d0f31bdf3c84dbc0586ffa59dac4db450e4` |
| `evidence/checked.log` | `983f89f2f240e36ee58e65bef205744e75fbd3be0590ddd51c785d66735dff87` |
| `evidence/Replay.log` | `b4ff794d43301295436997d17a2e4b240b6f5ca4787b4ec25b4c396443da719b` |
| `evidence/Audit.log` | `251d801b07645912fe2d7cf64392973b222755a943021d5ca15062e1183b566f` |
| `evidence/PlannerTest.log` | `4c7d2f0a2710f4b805ec14e39c143d42a62dd09af32efd3b97fc1142c0ed7a18` |
| `evidence/ownership.jsonl` | `f9e2ba2bbf51d3360b001ee25e130e7bb79111f6e0c1496285d1e3ed0ce8df3b` |
| `evidence/ownership-audit.log` | `74b1c5cab8fa46c07ac41196940db3dd938809ed4c7ff7d6892af6ff79788302` |
| `SHA256SUMS` | `269b2d385ecdf8706165f34e6633346d45fef30f08f410b4c6717805d483bfa8` |

**Remaining work.** Consume the occurrence masks, suppress empty
branches, form trimmed junctions, assign slots and write the
numbered preorder. Establish the setup client handoff to
[Index.execute](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRun.lean)
with only the required stacks live. Derive the row layout, integrate
classification, branch execution, forest and canonical tests, signed
arithmetic, insertion and table switching into the keyed service.
Emit the reply and prove equivalence to the matching solver. The
older exact-width search remains factorial.

## Nibbles math-formalize94-197

**PARTIAL, 31 December 2026.** [Planner.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPlanner.lean)
now runs every separator call and width guess from a packet and an
arbitrary suffix. It halts with a stack of bags at the same guess
$j$ as the list search. For incident treewidth $t$ the result includes
$1\le j\le t+1$ and an ordinary witness with bags of size at most
$4j+1$. The measured transitions stop here.
[Unpack.fromPacket](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphUnpack.lean)
recovers the exact numbered plan by a list interpretation of the final
state. It needs no new search. The end-to-end bit theorem remains open.

After fetching, the reused checkout was clean at PR head
`f0ae9ed9e217`. Draft PR 197 was mergeable with three queued checks.
The same checkpoints went to `research/general-urm-treewidth-ethtight`
and `lane/math-formalize94-197`.

### What runs on the tapes

* `79b12c71f7` and `2ddb1468aa` locate the terminal boundary on the
  [survivor file](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSeparate.lean).
  Subtract the count of initial deletions from the terminal count.
  Extra deletions still have positions in that file.
  [Scatter](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphScatter.lean)
  charges the writes to three counted dictionaries even at name
  width zero.
* `e0a632ffd3` and `a7e4277615` [turn the files](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSpool.lean)
  and [run both passes](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFan.lean).
  With $d$ input names, $v$ survivors, width $p$ and guess $k$,
  this takes exactly $3k+d+dp+9+(v+d)(2p+3)$ steps.
  [Children.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphChildren.lean)
  identifies the parent bag, two boundaries, two interiors and
  their counts with the ordered split in `Build.grow`.
* `e387462277`, `9ff631376d` and `50c501671d` compose [local expansion](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphExpand.lean),
  [frames](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFrame.lean)
  and [pending calls](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAgenda.lean).
  [Descent.grow](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGrow.lean)
  uses at most $2i+1$ visits for $i$ interior names. Each subtree
  preserves earlier frames, output and any failure already recorded.
  A failed left subtree still returns control to its waiting sibling.
* `f8f10f0aa5` and `7f4dfbc426` [save the root](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphGuess.lean),
  erase failed outputs and [advance the guess](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRepeat.lean).
  The packet front end transfers to this loop as the first local
  call starts. The [resource bounds](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#from-the-separator-to-the-bag-stack)
  use the accepted guess and cover every prefix in three-bit units.
  They charge the reserved data and stated controls, excluding Lean
  closure representation and compilation of finite control.
* `d347a9d6e0` decodes the reverse preorder, right subtree first.
  [Unpack.assign](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphUnpack.lean)
  shows that erasing trial counts preserves grouping. Unpairing
  endpoints and restoring the parked fields gives the original rows.
  The equality with `Graph.plan` includes the suffix, widths and
  numbered tree.

### Reproduction and evidence

Use a fresh absolute output path in `out` from the repository root.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-column-corrupt.py" "$out/columns.jsonl"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
for check in separator-audit packet-histogram-audit signed-count-replay signed-join-tiny; do
    python3 -B "$d/urm-$check.py"
done
python3 -B "$d/urm-repair-log.py" --self-test
~~~

I used the installed Lean 4.35.0 with `-M24576 -j1 --trust=0` throughout.
The fresh Init build ran in stages in a single private memory-backed
directory to conserve disk. The local wrapper used the module order
and Lean command from the [driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh),
adding `-DwarningAsError=true` for module compilation. It retained each
successful source hash and rechecked changed files. Development fixes
included the prefix split, frame invariants and rewriting dependent
record widths in the decoder. All 113 final hashes matched. There
were no warnings or errors in the final module logs.

One wait for another Lean process and two kernel replay attempts
ended with exit status 143. Continuing from replay on the same objects
with the driver's replay and test code succeeded in 7 min 57.02 s
with peak RSS 1,662,704 KiB. These figures exclude module compilation.
The 12 GiB cgroup memory event counters stayed at zero. A separate
Python run exited 143 after the corruption checks. Resuming at the
grouping audit passed. The cause of the interruptions is unknown.

* All 652 distinct `#print axioms` queries matched the combined log in
  order, with 590 reporting dependencies and 62 reporting none.
  All 113 sources passed the scan for `sorry`, `sorryAx`, `admit`,
  `native_decide`, `axiom` and `unsafe`.
* Kernel replay on Init checked 11,866 declarations, skipping 74
  generated unsafe or partial declarations. The separate
  `Lean.collectAxioms` audit checked all 11,940 distinct declarations,
  including 1,456 from the 14 new modules. The module counts matched.
  Only `propext`, `Classical.choice` and `Quot.sound` appeared.

| Runtime check | Result |
|---|---|
| Child writers | 867 cases including zero-width names, 159,481 exact steps. Each prefix passed the credit check and all three files and nine counts agreed with the ordered lists. |
| Local expansion | Four cases took 2,438,248 steps including 462 writer steps. They exercise a leaf, exhaustion, a residual deletion and a split at $k=2$ with initial deletion 13 and additional deletion 5. |
| Packet through all guesses | Seven runs took 4,783,863 steps with 18 calls and four reloads. Every frame stack matched the separately encoded bags. Decoding matched the reference numbered preorder, widths and suffix. The empty graph and zero-width loop took 40 and 101 steps. A loopless five-vertex path succeeded at guess one and the complete graph on five vertices at guess two. |
| Recursion and failure | Three fixtures use trailing loops to control incident order. One failed at the root. One reached depth two. One failed below a split, resumed a waiting sibling, cleared 32 symbols and accepted the second guess. |
| Earlier tests | All 29 regression groups and the integrated preparation and first-call tests reproduced the preceding logs. These include 3,739,638 residual steps, 771,727 preparation steps, 1,947,480 nonleaf root steps and 10,536 packet round trips. |
| Independent cuts | All 346 directed multigraph cases matched exhaustive minima and the separate execution model. There were 278 successes, 2,808 reached bits and 809,016 steps. Eight altered receipts were rejected. |
| Packet and grouping audits | All 1,041 packet receipts, 1,029 grouping receipts, 346 cut receipts and corresponding input files matched tranche 93 byte for byte. The packet audit checked 35,758 instructions and 4,141 joins. The grouping audit matched signed replies including 17 infeasible cases and 379 ties. All 33,994 packet corruptions were rejected. |

The independent separator checks covered all 32,768 six-vertex graphs,
512 nine-vertex samples, 32 sparse graphs and three malformed lists.
Histogram checks covered 394 packets, 245 infeasible cases and 78 ties.
Signed comparisons passed on 137 histograms and 113 unrank queries,
32 optimum histograms and 62 optimum queries, and 120 joins with
3,913 admissible order merges.

**Static checks.** The Init driver lists 113 modules with 149 ordered
local imports. The Mathlib driver lists 1,576 modules with 2,213
ordered local imports. There was no local Mathlib build tree, so I
did not run that driver. Both drivers passed `bash -n`. All 120 Python
files parsed. The synthetic log tests covered 6,350 queries with eight
accepted and 110 rejected examples. All 3,259 relative links in the six
documents and the catalogue entry resolved. The diff from
`f0ae9ed9e217` passed `git diff --check`.

The private receipt directory on nibbles is
`~/projects/math/math-formalize94-197.6YkF9q0b/`. It retains the staged build logs,
the serial wrapper, the continuation log `replay2.log`, independent
checks and both TeX logs. The final module logs, test sources and
receipts are in `evidence/`. Earlier diagnostics remain separate.
The scratch objects and render directories were removed. The SHA-256
of the 253-entry `SHA256SUMS` file is
`595b2389e71adc0c9ae02252efab93278be6a13407388d3bf937d4d70413c9e9`.

| Final evidence | SHA-256 |
|---|---|
| `sources.sha256` | `fa1e92987efa9fa6b689aaf54eb1a5bfcecbdf5cfe7b240840b8ac7bea8aaa62` |
| `checked.log` | `83c26c8ea3b73ab033828f73c78b9900ccc846a98c2e7dcb0ec28edb3f9aacac` |
| `Replay.log` | `10cc42442e4cf11cf892c6cbab9805f47bd8494c0526ebbbf915bd7658514e83` |
| `Audit.log` | `7f7f84382cd9e127df17523b8a1d58ceff30ec4f7292aaffd532c8b791d2eccb` |
| `Test.log` | `0335a6d1453c604c13f87beccb5f73d5eb7fbfe941ee57de302d8d483eac04e2` |
| `Separate.log` | `dd2f88b22bfdd52250194c5b679baf5dad24d1fc0f3262725e603b6746188c73` |
| `Writers.log` | `93f89e781c6a2c21d6e20b882d99fbb069ba38fe9cd413b83833fcc3a7eb8bf0` |
| `PlannerTest.log` | `83fbe1524c1b03b2564c84285a485da41b312596463fb0b5a72511fb6c89458e` |
| `cuts` | `74eef8a6940cf25896c7252053fb43bf5f6a6e268e3339d97ff482f177a51796` |

**Paper.** `7c9021848b` updates the [proof map](lean/docs/general-urm-treewidth.md),
[separator report](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md),
catalogue, READMEs, TeX and PDF. Two [cached builds](preprints/general-urm-treewidth/README.md#rebuild)
with Tectonic and `SOURCE_DATE_EPOCH=1798632000` produced byte-identical
137-page PDFs, extracted text and TeX logs. No warnings, undefined
references or overfull or underfull boxes appeared. I inspected pages
1, [49–51](preprints/general-urm-treewidth/paper.pdf#page=49) and
[55](preprints/general-urm-treewidth/paper.pdf#page=55).
The PDF SHA-256 is
`de8bbcf52212873735013cfa215a6b8c40257bfa6dfa4ec305850c01b28c3dae`.

**Remaining work.** Charge for reading the frames, grouping records,
assigning slots and emitting the numbered preorder. Restore the packet
stacks and columns and clear planner data to reach the handoff required
by `Index.execute`. Derive the row layout and integrate classification,
branches, forest and canonical tests, signed arithmetic, insertion and
the physical table switch into the keyed event service. Produce the
reply and prove equivalence to the matching solver. The older exact
width driver still has factorial search cost.

## Nibbles math-formalize93-197

**PARTIAL, 31 December 2026.** [First.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFirst.lean)
runs the first local separator call from a framed packet with an arbitrary
suffix. It creates the incident dictionary, vertex count and first guess
mark, charges every trial from preparation through cleanup, and returns
a leaf, exhaustion or the first successful split. A success determines
the parent bag and both ordered child problems. Writing these lists
and executing the recursion remain open. A local success alone does
not certify the guess.

The reused checkout was clean after fetching at `e68bc5e4a144` on
`lane/math-formalize93-197`. Draft PR 197 was mergeable with three
queued checks. The lane and PR branches received the same checkpoints.
The installed Lean 4.35.0 toolchain sufficed for the Init build. There
is no local Mathlib build tree, so the full Mathlib driver received a
static inventory only.

### From a single launch to the first root call

* `eb3d4730c9` and `9fb7f9c555` add [drainage](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCut.lean)
  of unused unary search marks on success. For $u$ marks, the $u+1$
  transitions fit the existing residual bound. The independent
  [cut model](research/reports/2026-11-29-general-urm-treewidth/urm-residual-audit.py)
  includes these steps. [Weave](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWeave.lean)
  runs the two directed sweeps with explicit column exchanges, builds
  the symmetric table and writes the links. [Capacity](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCapacity.lean)
  consumes the three reversed arc stacks in order, restores the
  borrowed allowance and supplies a separate budget for search.
* `37e24041b6` connects these passes in [Preparation.pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPreparation.lean).
  Its inputs are the graph and a counted dictionary of distinct
  names, a complete choice stack for the terminal prefix and an
  unused deletion allowance. The output includes the exact ordered
  network, clocks, keys and data needed for recovery.
* `474faa181d` composes [one attempt](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAttempt.lean)
  with [scratch release](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphScratch.lean)
  and [resumption](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSchedule.lean).
  Let $d$ count dictionary entries, $L=d+(k+1)(3d+d^2)$ and $T_L$
  bound the residual trace on $L$ arcs. With preparation time and
  space $P,P_*$, one admissible attempt costs at most
  $A=P+T_L+P_*+3$ steps. The $P_*$ term pays for discarded symbols.
  With $q$ terminals, $c$ trials take at most $3c+q-2+c(A+1)$ steps.
  The space bound is independent of $c$. The residual reserve model
  includes saved tapes and excludes Lean closure representation and
  compilation of finite control.
* `21bf9a006b` adds [Separate.leaf and split](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSeparate.lean).
  The local call starts with unary $k$, includes initialization,
  recovery and [final pops](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReset.lean),
  and returns the graph, guess, dictionary and answer. The
  [separator report](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md#from-packet-bits-through-one-separator)
  gives the time $F(c)$ and space $F_*$.
* `09bd714fbf` joins packet reading, dictionary extraction,
  [pairing](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPairing.lean)
  and the first call at $k=1$. For $N$ packet bits, $s$ suffix bits,
  $m$ rows and name width $p$, time is at most
  $6N^2+8N+3+2mp+4+F(c)$ and every prefix fits
  $6N+s+29+2mp+F_*+6$ bits. Here $c=0$ at a leaf and at most 81
  assignments are offered otherwise. The suffix, stride, weight
  width, masks and scores are retained.
* `edbbba46ba` strengthens the success invariant. The survivor file
  is exactly the ordered complement of the initial deletions. Both
  files have counts even at zero name width. [Index.read_file](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphIndex.lean)
  and `First.children` show that decoding both columns gives the
  parent bag and both boundary and interior pairs of `Build.grow`.
  This last result concerns a list observer and has no emission cost
  theorem.

### Reproduction and evidence

Run from the repository root with a new absolute private output path
in `out`. The [driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
creates the directory. Every Lean invocation used `-M24576 -j1`,
with `--trust=0` throughout the fresh serial build.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-column-corrupt.py" "$out/columns.jsonl"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
for check in separator-audit packet-histogram-audit signed-count-replay signed-join-tiny; do
    python3 -B "$d/urm-$check.py"
done
python3 -B "$d/urm-repair-log.py" --self-test
~~~

Development checks exposed proof errors in the drainage bound,
composition of trace segments, tape storage and counter arithmetic.
An unused simplification argument was also removed. After these fixes
an early replay passed on the 85 modules through `First` before the
final coverage strengthening.

The fresh run started with `09bd714fbf`. The strengthening landed before
the driver reached any of the three affected modules (Separate, Index
and First). All 99 final source hashes and the unchanged driver hash
matched afterwards. The run exited zero in 9 min 26.14 s with peak RSS
1,656,236 KiB. The 12 GiB cgroup recorded no changes to its memory event counters.

* All 595 distinct `#print axioms` queries matched the combined log
  in order. Of these, 538 reported dependencies and 57 had none.
  No warnings or errors appeared. All 99 sources passed the check for
  `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom` and `unsafe`.
* The 10,482 declarations had distinct names. Kernel replay over
  Init passed for 10,411 eligible declarations, skipping 71 generated
  unsafe or partial declarations. `Lean.collectAxioms` checked all
  10,482, including 1,367 from the 11 new modules. Only `propext`,
  `Classical.choice` and `Quot.sound` appeared. The module counts
  matched between replay and audit.

| Runtime check | Result |
|---|---|
| Launch preparation | 259 complete assignments with name widths zero through three. All 771,727 steps matched the sum of the individual costs. Every peak, recovery input, network bit and restored tape passed. |
| Packet to root | Two leaves including zero-width cases and nine nonleaf calls. The nonleaves took 1,947,480 steps with 131 offers, 45 launches and clean returns, 1,767 scratch pops and 274 final pops. Eight answers and one exhaustion matched the list search. These fixtures use loops to control incident order. |
| Additional child checks | A separate local test ran seven loopless graphs on five to seven vertices in both file orders, reversing every edge as well. Ten hits and four exhaustions matched, with 6,981,277 steps and 152 launches. The observer agreed at five prefix lengths per packet, including 4 and $d+1$. |
| Residual regression | 259 assignments with 252 cuts, 3,739,638 residual steps, 162 recoveries and 14 extra deletions. Another 15 cases exercise rerouting, loops, antiparallel and repeated arcs. The separate 30 controller runs had 168 offers, 67 launches, 23 successes and 1,395,122 steps. |
| Independent cuts | Exhaustive minima and the separate execution model agreed on 346 directed multigraphs with budgets, 278 successes, 2,808 reached bits and 809,016 steps. The added drain costs 575 steps in this sample. Eight altered receipts were rejected, covering time, decision, order, length and data. |
| Packet and grouping | All 1,041 packet receipts and 1,029 grouping receipts were byte-identical to tranche 92, along with both input files. The packet audit checked 35,758 instructions, 4,141 joins, 9,228 symmetrized entries and 95,156 output bits for 3,413 arcs. All 33,994 corruptions were rejected. Signed replies on the groupings matched enumeration, including 17 infeasible cases, 379 ties and 4,133 joins. |

Independent Python comparisons passed on 32,768 six-vertex graphs,
512 nine-vertex cases, 32 sparse graphs and three malformed lists.
Histogram checks covered 394 packets with 245 infeasible cases and 78
ties. Signed replays checked 137 histograms and 113 unrank queries,
32 optimum histograms and 62 optimum queries, and 120 joins with
3,913 admissible order merges.

The private receipt directory on nibbles is
`~/projects/math/math-formalize93-197.3DtU9Z77/`. It retains
`build.log`, `build.time`, the separate checks, module logs,
the test sources and receipts in `evidence/`, and a SHA-256 inventory.
Scratch objects and render directories were removed.
The SHA-256 of the 150-entry `SHA256SUMS` file is
`461782ecdf4bd6fadd3cb84af8e63876e3dd23968b71032278ac0016d1959bbb`.
The additional child test is in `children-test.lean` at the top of
the receipt directory. After the driver finishes, run it with
`LEAN_PATH="$out" "$tc/bin/lean" -M24576 -j1 --trust=0 -DwarningAsError=true --run "$receipt/children-test.lean"`,
where `receipt` is the absolute directory path.

| Final evidence | SHA-256 |
|---|---|
| `sources.sha256` | `be46b2dc47defb410669c1321067de514b6f561979056a05c24e36e86ef44d2a` |
| `checked.log` | `a7051a3c603d5b7fc629a37eb94e7be17d4a277b000ca7b24362f4ad551ca6e7` |
| `Replay.log` | `385b86f10af347599048583f9057e001deede52f1f70ad6761aab89f86b6e094` |
| `Audit.log` | `3be58c5142d6399714bf89641f463e9a023e0457c7ec78437a31e54114c36440` |
| `Test.log` | `0335a6d1453c604c13f87beccb5f73d5eb7fbfe941ee57de302d8d483eac04e2` |
| `Separate.log` | `dd2f88b22bfdd52250194c5b679baf5dad24d1fc0f3262725e603b6746188c73` |
| `cuts` | `74eef8a6940cf25896c7252053fb43bf5f6a6e268e3339d97ff482f177a51796` |

**Static checks.** The Init driver lists 99 distinct modules with 133
ordered local imports. The Mathlib driver lists 1,562 distinct
modules with 2,197 ordered local imports. Both passed `bash -n`.
All 120 Python files parsed. The synthetic log tests covered 6,293
queries with eight accepted examples and 110 rejected. All 3,192
relative links checked across six documents and the catalogue entry
resolved. The diff from `e68bc5e4a144` passed `git diff --check`.

**Paper.** `cee606d666` updates the [proof map](lean/docs/general-urm-treewidth.md),
[separator report](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md),
READMEs, catalogue, [TeX](preprints/general-urm-treewidth/paper.tex)
and [PDF](preprints/general-urm-treewidth/paper.pdf#page=47).
Two [cached builds](preprints/general-urm-treewidth/README.md#rebuild)
with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1798632000` produced
identical 136-page PDFs and identical TeX logs. There were no warnings,
overfull or underfull boxes or undefined references. Pages 46–49
and 53 were visually inspected. The new bounds are on pages 47–49.
The PDF SHA-256 is
`9bef66d216b4cb9eb830acb79e707fc5cbf8793cde9931def04833f31706e577`.

**Remaining work.** Write and count both child lists, manage pending
calls and failure, generate later guesses and complete separator
recursion. Group the records, assign slots, emit the preorder file
and release planner data. Derive the row layout, integrate
classification, branches, forest and canonical tests, signed
arithmetic, insertion and the physical close into the keyed event
service. Emit the reply and prove equivalence to the matching solver.
The older exact-width driver retains its factorial search cost.
[Page 53](preprints/general-urm-treewidth/paper.pdf#page=53) records
the remaining bit costs.

## Nibbles math-formalize92-197

**PARTIAL, 31 December 2026.** The terminal controller now runs a
[bit-by-bit residual search](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCut.lean)
to compute the success bit. The [nonleaf theorem](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAnswer.lean)
starts from the initialized counters. On success it recovers the same
ordered deletion list and side on the survivors as the first successful
trial of the list algorithm. Each launch still takes a prepared input.
The [paper](preprints/general-urm-treewidth/paper.pdf#page=45) gives the
new bounds on pages 45–47. The overall matching bound remains conditional.

After fetching, the reused worktree was clean at `70b9489b4fa4` on
`lane/math-formalize92-197`. The draft PR had that head and three
queued builds. The changes went to the same PR and to the lane branch.
The checkout has no Mathlib build tree. Only the Init driver was
rebuilt. The Mathlib inventory below is static.

### Checked increment

* The checkpoints `3eadc0f88a`, `cca3f34c56` and `b6abbf391c` were
  unverified. `923f1ca386` and `23b965319c` complete the first ten
  modules. For a distinct dictionary of $d$ names and its prefix of
  $q$ terminals, [Survivors](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSurvivors.lean) turns
  the assignment into both terminal lists, the initial deletions,
  two survivor dictionaries, counts and flags. The input and choice
  stack are restored. [Bridges](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBridges.lean)
  writes both remaining arc stacks with two charged phase changes.
  Its clock pass produces the node and arc widths and both distinguished
  words. [Reply.input_eq](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReply.lean) identifies the
  resulting copy output with the whole ordered split network.
* [Port](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPort.lean) implements transfers and
  comparisons. [Residual](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphResidual.lean) scans the
  visited words. [Frontier](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFrontier.lean) erases the
  first match and restores the other occurrences in order.
  [History](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphHistory.lean) identifies the result of
  tracing discovery arcs backwards and replaying the selected path
  forwards with the functional residual table.
  [Augment](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAugment.lean) prices those operations.
  For $M$ unit arcs with names below $2^p$ and unary budget $r$,
  `Residual.pass` returns the decision and exact reached words of
  `Flow.decideCut` in at most
  $T(p,M,r)=(r+1)(2(p+2)+3)((M+1)(M(12(M+1)+13)+10)+M(22M+11)+20M+40)$
  transitions. [Recover](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRecover.lean) scans $l$
  reached nodes for each of $v$ survivors and restores both word tapes.
  The deletion and side columns take $v(l+1)(3p+6)+3$ steps.
* `f8fbcc75d1` implements [Allowances](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAllowances.lean).
  From unary $d,k$ it tests $d\le 3k+1$, restores both counts and loads
  the terminal positions and allowances in $3k+2\min(d,3k+1)+4$ steps
  with peak $d+9k+4$ bits.
* `b1cec4190e` adds the [data bound](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSpace.lean).
  Every residual prefix fits $(2M+3)(p+2)+r+2T(p,M,r)$ cells of at
  most two bits each, including unary marks. A return site has to
  accommodate every tuple of returned tapes using its reserve plus
  their lengths. This is a bound in the tape model. Finite control,
  closure representation and clearing unused budget marks at a
  successful return are outside this charge.
* `343a3b8847` finishes the [controller](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphClient.lean)
  and `Client.split`. At $d>3k+1$ take $q=3k+1$ and put
  $L=d+(k+1)(3d+d^2)$. For $c$ trials the schedule costs at most
  $3c+q-2+c(T(p,L,k)+1)$ transitions. It includes control, launches
  and all residual steps. Failure restores the positions. On success
  the saved stack and reached tape determine the initial deletions,
  additional deletions and side in survivor order. Setup and recovery
  have separate bounds. The launch is an interface to the individual
  preparation passes, so this is still a conditional planner result.

### Reproduction and evidence

Use a new absolute private `out` directory name from the repository
root. The [driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh) creates the directory and
uses the installed Lean 4.35.0 serially with `-M24576 -j1 --trust=0`.
It now runs the [independent cut comparison](research/reports/2026-11-29-general-urm-treewidth/urm-residual-audit.py)
as well as the original packet comparison.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-column-corrupt.py" "$out/columns.jsonl"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
for check in separator-audit packet-histogram-audit signed-count-replay signed-join-tiny; do
    python3 -B "$d/urm-$check.py"
done
python3 -B "$d/urm-repair-log.py" --self-test
~~~

The development checks exposed errors in the prefix and history
proofs, return cases, controller invariant and arithmetic. After
correction the 14 new modules compiled individually with warnings as
errors. Source hashes and all 116 new axiom reports matched the
individual logs.

The serial build started with an empty output directory. All 88
modules compiled. The first replay stopped on a duplicate generated
equation. Checking every compiled name found 13 duplicates for
`VertexCut.search`, `Limits.pack`, `Residual.dispatch` and
`Residual.step`. In `77df39f3f0` the dependent files share the first
two equations via imports. The storage proof uses case analysis for
the other two. The duplicate rejection in the driver is unchanged.

I rebuilt the five affected modules (Recover, Reply, Client, Space
and Answer) in order with warnings as errors. The other 83 source
hashes still matched the fresh build. I regenerated the combined log
and manifest in driver order, rechecked all roots and resumed the
driver at replay. This was a corrected build in the same directory.
The complete driver was not run a second time. The initial run took
2 min 37.81 s through the replay failure. The correction and resumed
checks exited zero in 2 min 18.60 s. Maximum RSS across the two
runs was 1,647,032 KiB. The 12 GiB cgroup recorded no changes to
its memory event counters.

* The final manifest matched all 88 sources. No warnings or errors
  appeared in the corrected logs. All 553 `#print axioms` queries
  matched in order, 500 with dependencies and 53 without. The sources
  contained no `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom`
  or `unsafe` tokens.
* The corrected inventory had no duplicate names. Replay over Init
  passed for 9,022 eligible declarations, skipping 70 generated
  unsafe or partial declarations. `Lean.collectAxioms` covered all
  9,092 declarations, including 2,008 from the 14 new modules. Only
  `propext`, `Classical.choice` and `Quot.sound` appeared. Module counts
  matched between replay and audit.

The private nibbles receipt directory is
`~/projects/math/math-formalize92-197.nUv6gYiS/`.
It retains the initial `build.log`, corrected `resume.log`, independent
`post.log`, final module logs and receipts in `evidence/`, and a
SHA-256 inventory. Scratch object and render directories were removed.

| Final evidence | SHA-256 |
|---|---|
| `sources.sha256` | `099fac3b1445ba59e7ffe99f53786f330e47c0d6459c89b8a34e4147843682c4` |
| `checked.log` | `e52500bc7aff3a109aee835e28f8d84652c3ff0be278be94d62c9497be16ef91` |
| `Replay.log` | `7df549b3c97dece0f1e37c5d65596f8ceececbefb7da44226961799a6be58660` |
| `Audit.log` | `09b9f04ec187385d13caf9e2068c77a5e06280e3da6e6d0eec9d56a058561b6c` |
| `Test.log` | `3da2bddd7610f6b87fda81bdd341ef1a61f263878e0f1c4905b3ae2c5e5f7951` |
| `cuts` | `633ac037c1f6063b34cf39e3779718c124357a2d0d3ef1dc10aba008fcfd0797` |

| Runtime check | Result |
|---|---|
| Preparation and cuts | 259 assignments including zero-width names, 252 networks, 3,739,402 residual steps, 162 recoveries and 14 extra deletions. Three separate arc passes and the combined pass agree. Another 15 cases cover rerouting, loops, antiparallel and repeated arcs. |
| Independent cuts | 346 networks with budgets, including all directed loopless three-node graphs for budgets zero through two. All cut minima matched exhaustive enumeration. The independent model agreed on 808,441 steps, 278 successes and all 2,808 reached bits. Eight negative tests rejected changed time, decision, order, length and data. |
| Controller | 147 initialization traces, 30 schedules with 168 offers, 67 launches, 23 successes and 1,395,089 steps. Nine nonleaf calls gave eight first answers with five deletions in total and one exhaustion. |
| Packet and grouping | All 1,041 packet receipts and 1,029 groupings were byte-identical to tranche 91, as were both input files. The packet audit checked 35,758 instructions, 4,141 joins, 9,228 symmetrized entries and 95,156 output bits for 3,413 arcs. All 33,994 corruptions were rejected. Signed replies on the groupings agreed with enumeration, including 17 infeasible cases, 379 ties and 4,133 joins. |

Independent Python comparisons also passed on 32,768 six-vertex
graphs, 512 nine-vertex cases, 32 sparse graphs and three malformed
lists. The histogram audit covered 394 packets with 245 infeasible
and 78 tied. Signed replays checked 137 histograms and 113 unrank
queries, 32 optimum histograms and 62 optimum queries, and 120
joins with 3,913 admissible order merges.

**Static checks.** The Init driver lists 88 distinct modules and 119
ordered local imports. The Mathlib driver lists 1,551 distinct modules
and 2,183 ordered local imports. Both passed `bash -n`. All 120 Python
files parsed. The synthetic log tests covered 6,251 queries, with eight
accepted examples and 110 rejected. All 3,133 relative links checked
in the six documents and the catalogue entry resolved. The diff from
`70b9489b4fa4` passed `git diff --check`.

**Paper.** `0a2fdc4a13` updates the [proof map](lean/docs/general-urm-treewidth.md),
catalogues, [separator report](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md), READMEs,
[TeX](preprints/general-urm-treewidth/paper.tex) and PDF. Two
[cached builds](preprints/general-urm-treewidth/README.md#rebuild)
with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1798632000` gave identical
134-page PDFs and identical TeX logs. No overfull or underfull boxes,
warnings or undefined references appeared. Pages 45–47 and 52 were
visually inspected. The PDF SHA-256 is
`7bc214438a74e95ec75aee2b90ee2b24faa4c21ef2d4da820331ddaeb60e87e8`.

**Remaining work.** Connect the preparation passes inside each trial
with charged routing, budget restoration and scratch reuse. Account
for saved data and control across the whole call. Generate the guesses
and vertex counts and finish separator recursion, grouping, slot
assignment, preorder emission and cleanup. In the event service derive
the row layout and integrate classification, branch execution, forest
and canonical tests, signed arithmetic, insertion and the physical
close. Produce the reply and prove equivalence to the matching solver.
The older exact-width driver retains its factorial search cost.
[Page 52](preprints/general-urm-treewidth/paper.pdf#page=52) records
the remaining bit costs.

## Nibbles math-formalize91-197

**PARTIAL, 31 December 2026.** The [paper](preprints/general-urm-treewidth/paper.pdf#page=44)
now gives bit costs for terminal enumeration, online size tests, link
generation and parallel copies on pages 44–45. These are parts of the
separator planner. The [remaining bit costs](preprints/general-urm-treewidth/paper.pdf#page=50)
include the actual cut computation. The full matching bound is still
a written result.

After fetching, the worktree was clean at `419a6ecfcb` on
`lane/math-formalize91-197`. The draft PR was at its parent
`d1d65ce48184` with both checks in progress. The changes below were
pushed to the PR and lane branches. The complete Mathlib driver was
only inventoried because this checkout has no Mathlib build tree. The verification here covers the separate Init
driver and makes no claim about the remaining Mathlib drafts.

### Checked increment

* `361283af58` tightens the [links pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLinks.lean)
  from the checkpoint. Reads preserve the spent counter and storage
  excludes an unused two-mark allowance. With $h$ set entries among
  $dd'$ pairs the pass takes $d(d'(6p+7)+6p+8)+2+(4p+8)h$ transitions.
  It consumes the symmetrized table and restores both dictionaries.
  Initial storage plus $(4p+8)h$ bits covers every prefix. For the
  same dictionary on both sides, `links_unique` identifies the entire
  ordered list of links among encodings with names below $2^p$.
  Arc order reverses on the stack and cell order within each arc is
  preserved.
* `b7a263790e` adds the module to both drivers and extends the
  [packet receipts](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py)
  with the transition count and both bits of every output cell.
  The [corruption tests](research/reports/2026-11-29-general-urm-treewidth/urm-column-corrupt.py)
  also change tags, exchange endpoints or entire arcs, drop an arc,
  add one to an empty output and truncate the receipt.
* `5d7338ba84` was an unverified checkpoint. `ddb4dfe6e1` completes
  the three additional modules and their tests. [Copies](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCopies.lean)
  reads the actual links stack. For $a$ arcs, supplied unary width
  $b=2(p+2)$, $r$ extra copies and $s$ cells already on the output,
  it takes $a(1+(r+1)(2b+2)+r+1)+1$ steps and reaches its peak of
  $b+r+2b(r+1)a+2s+3$ bits at the halt. Two more runs prepend the
  protected terminal arcs and then the free bridges. The resulting
  tape equals the encoding of `VertexCut.network` given those two
  further stacks in reverse arc order.
* [Terminals](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTerminals.lean)
  uses a unary position count and a two-bit choice per assigned
  terminal. For $q$ positions and $c$ trials the controller uses at
  most $3c+q-2$ transitions and $2q+2$ bits. It agrees with
  `TerminalSearch.run` on the number of trials and the first returned
  result. Success retains the assignment. Failure restores all marks
  in exactly $3c-2$ steps with $c=3^q$.
* [Limits](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLimits.lean)
  augments those same steps with six unary stacks. Given allowances
  $k,2k,2k$, storage including the controller is at most $5k+3q+2$
  bits. Both lists must have no repetitions and all terminals must
  belong to the vertex list. Only an admissible leaf requests a cut,
  with the unused deletion marks as the residual budget. Its reply
  is one external bit. The trial payload remains a logical observation.

### Reproduction

Use the repository root, the installed Lean 4.35.0 toolchain and a new
absolute private path for `out`. The [driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
creates that directory and runs Lean serially with `-M24576 -j1 --trust=0`.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$tc" "$out"
python3 -B "$d/urm-column-corrupt.py" "$out/columns.jsonl"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
for check in separator-audit packet-histogram-audit signed-count-replay signed-join-tiny; do
    python3 -B "$d/urm-$check.py"
done
python3 -B "$d/urm-repair-log.py" --self-test
~~~

### Verification evidence

The four modules first compiled separately against the previous run's
70 object files after checking the source hashes against this worktree.
These four individual checks used `-DwarningAsError=true`. The first development
runs of Terminals and Limits exposed proof errors, including a missing
case split on the truncated subtraction in the counter update. The
corrected versions passed all 67 new axiom queries. The following
figures are from the subsequent clean run on the Lean and driver
sources of `ddb4dfe6e1`.
The serial driver ran once from an empty directory and exited zero in
5 min 25.34 s. GNU time reported 1,623,012 KiB maximum RSS. The
12 GiB cgroup recorded no memory events.

* The clean Init build covered 74 modules. Source hashes matched
  after the tests. The logs contained no warnings or errors. The
  sources had zero occurrences of `sorry`, `sorryAx`, `admit`,
  `native_decide`, `axiom` or `unsafe`. All 437 `#print axioms`
  queries matched in order, 395 with dependencies and 42 without.
* Kernel replay over Init passed for the eligible declarations out of
  7,084 total. It skipped 63 generated unsafe or partial declarations.
  `Lean.collectAxioms` covered all 7,084, including those 63. Only
  `propext`, `Classical.choice` and `Quot.sound` appeared. Counts
  matched module by module. Links, Copies, Terminals and Limits
  contributed 674, 168, 137 and 105 declarations respectively.
* The static inventory found 74 modules and 98 ordered local imports
  in the Init driver, 1,537 modules and 2,162 ordered local imports in
  the Mathlib driver. Both lists schedule each module once. Both
  drivers passed `bash -n`, all 119 Python programs parsed and the
  synthetic log tests covered 6,135 queries, with eight accepted and
  110 rejected examples. All 3,060 relative links checked in six
  documents and the catalogue entry resolved. The diff from the
  starting PR head passed `git diff --check`. These are static checks only.

| Runtime check | Result |
|---|---|
| Links | 1,024 rectangular and square cases including empty dictionaries, repeated names and zero-bit names. 1,344 arcs, exact steps, every prefix within the storage bound, both dictionaries restored and 22 stalled short inputs. |
| Network | Three copy passes for each of 960 split networks, 13,136 arcs in the exact list order, steps and final peak checked, 24 truncated arcs stalled. |
| Enumeration | 370 walks and 33,761 offers covering every stopping position through depth five, including exhaustion. Base-three rank checked at each offer. |
| Size checks | 1,456 leaves for budgets zero through three, 712 rejected before flow, every counter restored on failure. On 96 actual separator instances the guarded and unguarded controllers agreed at every step and matched the trial count, deletion and returned colors of the list search. |
| Packets | The first three incident names on 1,041 packets gave 9,228 table entries. The link pass emitted 3,413 arcs in 587,002 steps. The independent audit matched all 95,156 output bits, including both copies of each tag and name bit. All 33,994 corruptions were rejected. |
| Previous outputs | All 15 previous receipt fields and the other outputs, including 35,758 instructions, matched tranche 90 on every packet. All 1,029 serialized groupings were byte-identical to that run. Independent signed tables agreed with enumeration, including 17 infeasible cases, 379 ties and 4,133 joins. |

The other independent comparisons passed. The separator
audit covered all 32,768 six-vertex graphs, 512 nine-vertex cases,
32 sparse inputs and three malformed inputs. The packet histogram
audit covered 394 packets, 245 infeasible and 78 tied. The signed
checks covered 137 histograms and 113 unrank queries, 32 signed
optimum histograms and 62 optimum queries, and 120 joins with 3,913
merged orders.

**Paper.** `934d6a340c` updates the [proof map](lean/docs/general-urm-treewidth.md),
catalogues, separator report, [source](preprints/general-urm-treewidth/paper.tex)
and PDF. Two runs of the [cached build](preprints/general-urm-treewidth/README.md#rebuild)
with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1798632000` gave identical
132-page PDFs and logs. There were no overfull or underfull boxes or
undefined references. Pages 44, 45 and 50 were visually inspected.

**Remaining work.** Supply the terminal positions and unary allowances,
prepare the surviving dictionaries, terminal arcs, free bridges and
clocks, and implement the flow search and cut recovery on the encoded
network. Finish separator recursion, grouping, slot assignment,
preorder emission and cleanup. Derive the row layout and integrate
classification, branch execution, forest and canonical tests, signed
arithmetic, insertion and the physical close in the event service.
Generate the final reply and prove equivalence to the matching solver.
The earlier exhaustive driver retains its factorial search cost.

### Local evidence

The private evidence on nibbles is in
`/home/derekblair/projects/math/math-formalize91-197-codex.bVI2UdNY`.
The run's logs, source manifest, replay inputs and receipts remain
there. This run's scratch build directories and object files were
removed. The last digest below refers to the committed paper.

~~~text
70a4ec8d69891fcceaabc8054af436de77d461ca600b4f9dbfb5700b9d0da122  build.log
44cbd209738539027b1be7c047373cd4685d2b77c626551d1322f8effe6775f7  build.time
cb20d37c8f493470ac98540d142548086e3a0335f1f1af43d5f3693e73124b96  evidence/sources.sha256
4860552e9200061ee68f6cb357a89f26343d98b1668368693f714ff45a36412f  evidence/checked.log
756745df301e5ef42b79b507ca138921047e35ba91da579249e142088d8dc465  evidence/Replay.log
23158e94630bc39565c021b0210973141b7c9cd9cbd5283896f7fb94c9fc2566  evidence/Audit.log
75d52d206245f987bcafeb70600b368f779b3308d3aeb19cc01cf19d07aa49fb  evidence/Test.log
1def42a9d23f120d689051ecf3372e0eb7d2e888a076ee584e3cd8a00e2b0246  evidence/column-audit.log
54c59c0ef75010301535d17d28fb51aedeffeda4ebd0a098fe57145c85b80b30  evidence/columns.jsonl
42614f92f31ca9bb95ee67b737a7b146308956973f3c8b110c55862d433b7769  evidence/groups.jsonl
9a69c0ad51acf04c6b96931b579c8d04e2a791b13cbbc0aadd6dbf00bcd9cc35  checks/column-corrupt.log
995ace517631372e0de95626acf653fde686a2322da584b921704eb1e56e15d3  checks/group.log
2f6ece5a3461316030b6c07afd68ec21e2461d3048d9e3f7e345abd33fb4ce43  checks/separator-audit.log
f3e8cdb9ebb916e03b5cd4486301dea7349ec32f7f7f42aaa5cdd9ba72646ca4  checks/packet-histogram-audit.log
e514b95e9403e7c1250f2890bb767e280d46f7071e32619af3578aa4382bbdad  checks/signed-count-replay.log
9ec45b5b56f08ee3aa09828f888678d49a1c4e2e2e94b2c3a97d534a999509cd  checks/signed-join-tiny.log
4b085b57210d52647871766ee7aa21b6afccbce12aa4eae29f5499afed1a64ec  checks/repair-selftest.log
6925a24e1d6cd1b7a85020a0bc25bb5e76267ff134ba7157b12fb7856c04ac80  tex/two/paper.log
6925a24e1d6cd1b7a85020a0bc25bb5e76267ff134ba7157b12fb7856c04ac80  tex/three/paper.log
64e7b181c40272e0e276b94689e969ada4aa6c99edc7b1106088952d1472ffe3  preprints/general-urm-treewidth/paper.pdf
~~~

## Nibbles math-formalize90-197

**PARTIAL, 31 December 2026.** The [matrix pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMatrix.lean)
reads the enumerated pairs in the order the separator search reads
them. `VertexCut.links` keeps an arc from $x$ to $y$ when either
orientation of the pair is an edge, so the search reads the directed
table only through its symmetric closure, and
`Build.search_congr` proves that two oracles with the same closure give
the same trial count, guess and tree. The aligned transpose of the
directed table is the sweep of the packet with the two names of every
record exchanged, which is the same two endpoint columns paired the
other way, so a second sweep of the restored dictionaries produces it
at the sweep's own cost. The pass pops both answer stacks in lockstep
and keeps the disjunction in exactly $dd'+1$ steps with the start as
the peak at $2dd'+1$ bits; its output is the symmetrized table in
row-major order, the order in which `links` visits the pairs, and each
entry is the membership question that `links` asks. This closes the
named gap of the search's traversal of the enumerated pairs. The
[full bit bound](preprints/general-urm-treewidth/paper.pdf#page=48)
for matching remains a written result: the terminal enumeration, the
vertex cuts and the rest of the separator search on the symmetrized
table, grouping, slot assignment and the preorder file are still
uncharged, and the matching-solver equivalence was not approached.
nibbles has no Mathlib checkout, so the Mathlib-importing driver could
not be run; its list was only extended. The new module is checked in
the Init build.

The starting head was `1bce5bf8fc8d17a3f1bb437d7747b0c6ab4af703`, clean
on `lane/math-formalize90-197` after the fetch, with both GitHub checks
queued and none failed. The pushed checkpoints are `b8b09b5797` and
`2d9880107a`. The following evidence is local to nibbles.

### What the new proofs cover

* `b8b09b5797` adds [Matrix](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMatrix.lean).
  The pass has two modes. In the read mode one transition pops one
  answer from each stack and pushes their disjunction; when both
  stacks are empty one transition halts. Every step moves one bit on
  each input and one bit to the output, so storage falls by one bit per
  step and the start is the peak. `Matrix.run` proves the exact run on
  two equally long stacks; `Matrix.pass` applies it to the two sweep
  outputs, `Matrix.sym_eq` identifies the output with the row-major
  symmetrized table and `Matrix.stall` records that unequal stacks
  stall. `Matrix.swap` exchanges the two names of a record;
  `Matrix.answer_swap` proves that the exchanged packet answers the
  transposed question, `Matrix.columns_swap` and `Matrix.tape_swap`
  identify its pair probe with the same two endpoint columns paired the
  other way, and `Matrix.sweep_transpose` is the second sweep on the
  restored dictionaries at the sweep's own cost. `Matrix.sym_getElem`
  identifies each entry with the symmetric closure of the two names and
  `Matrix.links_mem`, `Matrix.sym_mem` identify it with the membership
  question of `VertexCut.links`. In [URMSeparator](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMatrix.lean),
  `VertexCut.links_congr`, `network_congr` and `search_congr`,
  `TerminalSearch.trial_congr` and `run_congr`, and `Build.grow_congr`,
  `scan_congr`, `search_congr` and `search_symmetric` prove that the
  search depends on the adjacency only through its symmetric closure.
  `TerminalSearch.trial` is now public so that the congruence can be
  stated through `run`.
* `2d9880107a` schedules the module in both drivers, extends the
  [packet audit](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py)
  with the second sweep and the matrix pass on the first three
  dictionary names, adds the
  [corruption check](research/reports/2026-11-29-general-urm-treewidth/urm-column-corrupt.py)
  for the two new receipt fields, and updates the proof map,
  catalogues, separator report, paper and PDF. `check.sh` schedules the
  module in the Mathlib list, which was not run.

**Remaining work.** Run the terminal enumeration, the vertex cuts and
the rest of the separator search on the symmetrized table, group the
records, assign slots and write the preorder file at bit cost,
clearing the dictionary and the planner's own data. Derive the row
layout and integrate classification, branch execution, forest and
canonical tests, signed arithmetic, insertion and the physical close in
one bounded service. Generate the final reply. Connect the local
validity predicates, tree and keyed rules to the Mathlib matching
solver. The earlier exhaustive driver retains its factorial search
cost.

### Fresh build and checks

Run from the repository root with `out` set to a new absolute private
directory name. The driver creates it.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$toolchain" "$out"
python3 -B "$d/urm-column-corrupt.py" "$out/columns.jsonl"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
python3 -B "$d/urm-separator-audit.py"
python3 -B "$d/urm-packet-histogram-audit.py"
python3 -B "$d/urm-signed-count-replay.py"
python3 -B "$d/urm-signed-join-tiny.py"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

All invocations used installed Lean 4.35.0 with
`-M24576 -j1 --trust=0`. The module was first iterated alone against
the predecessor's 69 object files, whose source hashes were verified
equal to the committed sources; a clean single-module compile of the
final source took 1.5 s and 518 MB. The driver then ran once from an
empty output directory on the committed sources and exited zero in
4 min 32.05 s. GNU time reported 1,620,728 KiB maximum RSS. The 12 GiB
cgroup recorded no memory events during the run. Every other figure
below is from that run unless stated.

* All 70 modules built on `Init`. All source hashes matched after replay.
  There were no warnings or errors and no `sorry`, `sorryAx`,
  `admit`, `native_decide`, `axiom` or `unsafe` tokens in these
  sources. All 370 `#print axioms` results matched, 336 with axioms and
  34 without; the new module contributes 32 queries and 146
  declarations.
* Kernel replay passed over 6,000 declarations, skipping 60 generated
  unsafe or partial declarations. `Lean.collectAxioms` checked all
  6,000 including those 60. Only `propext`, `Classical.choice` and
  `Quot.sound` appeared. Counts agree module by module.
* Static inventory checked 1,533 modules scheduled once and 2,157
  ordered local imports in the Mathlib driver list, and 70 modules
  with 93 ordered local imports in the Init driver. Parsed 119 Python
  files and ran `bash -n` on both shell drivers. Synthetic parser
  tests covered 6,068 queries with eight accepted and 110 rejected
  examples. All 3,014 relative links in six touched documents resolved.
  These checks do not certify the Mathlib build, which was not run.
  The diff from the starting head passed `git diff --check`.

| Replay | Local result |
|---|---|
| Matrix passes | 20 passes on the probe fixtures, $p\le3$ and $m\le4$, on a left dictionary of $p+2$ names and a right dictionary of $p+1$ names: the transposed view, both sweeps with restoration, the peak at every prefix and 200 entries checked against the membership question of `links` and against the symmetric closure; two stalled unequal stacks. |
| Congruence | 512 four-vertex oracles searched with their symmetric closure give the same trial count, guess and tree. |
| [Packet receipt](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py) | 9,228 symmetrized entries with 3,413 hits among the first three dictionary names of 1,041 packets in 10,269 matrix steps, each priced from the name count alone and matched with the Python oracle on every packet, with the second sweep at the sweep's own cost. The thirteen earlier receipt fields, the groupings and the 35,758 instructions were unchanged on every packet. |
| Corrupted receipts | On each of the 1,038 packets with a dictionary name: one extra matrix step, a flipped, dropped or swapped matrix entry, and the earlier corruptions; and on every packet a receipt truncated to the thirteen earlier fields. All 27,972 were rejected. |
| Separate physical passes | 1,189,420 query steps, 79,172 cursor steps and 1,672,038 sweep steps, as before. |
| [Independent histogram check](research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py) | All 1,029 serialized groupings matched tranche 89 byte for byte; `groups.jsonl` is byte-identical. Python signed tables agreed with direct enumeration, including 17 infeasible cases, 379 ties and 4,133 joins. |
| Other Lean tests | 425 probes, 20 probe-backed searches, 54 keyed jobs, 4,100 cuts, 320 splits, 96 separators, 256 tagged subsets, 147 address splits, 8,064 masked classifications, 1,323 lookups, 81 double passes with 2,646 calls, 10,536 packet cases, 55 clocks, 50 restoration clients, 476 grids, 54 synthetic job sequences, 5 serial passes with 6,670 steps, 425 formed queries, 80 name moves and 20 sweeps with 200 ordered pairs. |
| Python regressions | All 32,768 six-vertex graphs, 512 nine-vertex checks, 32 sparse graphs and three malformed inputs. 394 signed packets including 245 infeasible and 78 ties. 137 histograms with 113 unrank queries, 32 weighted histograms with 62 weighted unrank queries and 120 joins with 3,913 merges. |

### Paper and local evidence

Two cached builds with the installed Tectonic 0.17.0 and
`SOURCE_DATE_EPOCH=1798632000` gave byte-identical 130-page
PDFs. The TeX log had no overfull or underfull boxes and no undefined
references. The new paragraph is on page 44 and the open bit costs
close on page 48; pages 38–48 detail the scope of the machine proofs.

Private evidence on nibbles is in
`/home/derekblair/projects/math/math-formalize90-197.AN4Ijj2K`.
`run1` is the driver run. The following SHA-256 digests use paths there
except the last eight repository paths.

~~~text
d044bb2491a7a6a637761dea80cff4d03b5dd4f06d5be0969fc53bf263745f95  run1/out/sources.sha256
4055f9d97636a2e2ef74eada8bc0763fb171806103acf8147f4f7684a8b4ddf0  run1/out/checked.log
58e635e5858464155d1af6814bfd58582ed06a4fdab80bc5a9d7044e8b5dde48  run1/out/Replay.log
f449b054e67e7cf16f9359cee16f3a63a842a1bba54f31ff8e6a462c45a7d356  run1/out/Audit.log
6fa1c77d07736af6ee1442dc51442e9f50908827d865eaffdd94db78dfdf869c  run1/out/Test.log
9307e9fc857b6e71da44ab8ca5d5def888b6d145db6c99ac5af6a3c5ccbd14ec  run1/out/columns.jsonl
42614f92f31ca9bb95ee67b737a7b146308956973f3c8b110c55862d433b7769  run1/out/groups.jsonl
94ee7c5cde58e1e02f611b481591fd40f6801ff9b3e72700401f7d0188811d88  run1/out/column-audit.log
66eab8e53d63562e295b9b4cd4127c353792c26c6b83851eada925a09b182f86  regress1/column-corrupt.log
995ace517631372e0de95626acf653fde686a2322da584b921704eb1e56e15d3  regress1/group.log
2f6ece5a3461316030b6c07afd68ec21e2461d3048d9e3f7e345abd33fb4ce43  regress1/separator.log
f3e8cdb9ebb916e03b5cd4486301dea7349ec32f7f7f42aaa5cdd9ba72646ca4  regress1/histogram.log
e514b95e9403e7c1250f2890bb767e280d46f7071e32619af3578aa4382bbdad  regress1/signed-replay.log
9ec45b5b56f08ee3aa09828f888678d49a1c4e2e2e94b2c3a97d534a999509cd  regress1/signed-tiny.log
2ccfd3e17497afb1df37bdbb0f4e4724f648c7ed1a9352f33ba50102c95c7500  regress1/repair-selftest.log
5b18213d8a6008f783c6f8b5c7c910d5222610ec98cd7aa94ecfeb054a485852  static/inventory-run1.log
a84b8fa9c381505c6482ff6a34ab9408ee40a1ecb7ecce492e1e71248f66129d  static/inventory-run2.log
70a1650613956e2351965aba0a908d3351a3e22681e3b9bcc8aaabd67fdc4a94  tex/one/paper.pdf
decd76643b9209fc084a0789673da81c68e62ade9848ab8f1eb3303470ef3ac8  tex/one/paper.log
61e8fd302764eeaa3c336f244f8dcc9b1bd1d43765bf4bd9262dd346c752ff27  run1/run.log
4bd82f77deb1ceada650fd7effcc87acfd1204fb4548b78d237305cce8803c44  run1/run.resources
1da104a884345aec5ba60d76afbd6afba140f8e9a7e44480beb6429ef394b1a1  run1/memory.events.after
c37158f166f30cf13515cb8397cece69cf9e50ebc53bafa95442b0c15c86f5e4  preprints/general-urm-treewidth/paper.tex
70a1650613956e2351965aba0a908d3351a3e22681e3b9bcc8aaabd67fdc4a94  preprints/general-urm-treewidth/paper.pdf
7bae8ecb4224482cb69a17a37c044f1a1b320b8c570f3faf82466d27d712cd08  research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMatrix.lean
f6fac28661d6bffc46ce26531e4fefb2600eed10c4cd3d916cd64b4247adf212  research/reports/2026-11-29-general-urm-treewidth/URMPostorderTerminalSearch.lean
8465c385dbff8d1be573097276d28b5d2de1b5c7b1b3aab24018ff4e80d0337a  research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh
73acf1da8f98ee737f98b9dbba51f515d137398ce09f8f36a9cc8ce3890773a2  research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py
ea507c3529e9e7c3cfe171214b1d8d0c8fc7077e8cea7436f9629a7251d20e27  research/reports/2026-11-29-general-urm-treewidth/urm-column-corrupt.py
~~~

## Nibbles math-formalize89-197

**PARTIAL, 31 December 2026.** The [sweep](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSweep.lean)
enumerates two dictionary-format name tapes pair by pair and answers
the directed query for every ordered pair. The left dictionary is
consumed once, each name being loaded into the left register and
parked; for every left name the right dictionary is consumed onto a
parked tape, each name being taken into the right register, asked by
the query pass and parked, and the right names are returned before the
next row; finally the left dictionary is recalled. A clock of $p$ marks
is never consumed and name counts are carried by the name in flight, so
zero-bit names are enumerated too. For $d$ and $d'$ names and $m$
records the sweep takes exactly $d(d'(8p+m(3p+4)+12)+6p+8)+2$ steps
and at most $m+2mp+5+p+(d+d')(2p+1)+4+dd'$ bits at every prefix, the
halt being the peak, and restores both dictionaries. This closes the
named gap of enumerating the dictionary into registers and name tapes
and hands the search a materialized adjacency table at bit cost. The
[full bit bound](preprints/general-urm-treewidth/paper.pdf#page=48)
for matching remains a written result: the search's own traversal of
the enumerated pairs, the rest of the separator search, grouping, slot
assignment and the preorder file are still uncharged, and the
matching-solver equivalence was not approached. nibbles has no Mathlib
checkout, so the Mathlib-importing driver could not be run; its list was
only extended. The new module is checked in the Init build.

The starting head was `5ceef9a220d77a1fd76aa47287a1e98af0a4f931`, clean
on `lane/math-formalize89-197` after the fetch, with both GitHub checks
queued and none failed. The pushed checkpoints are `cbb0365531` and
`e334f5af13`. The following evidence is local to nibbles.

### What the new proofs cover

* `cbb0365531` adds [Sweep](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSweep.lean).
  Six cursor roles move one name each: load from the left dictionary
  into the left register, take from the right dictionary into the right
  register, park the right register, park the left register on an
  exhausted tape, return a parked right name and recall an exhausted
  left name. A popped symbol parks one clock mark on a spent stack and a
  pushed symbol returns it, so the clock is rearmed at every handover;
  the earlier cursor left that rearming to the controller. The count of
  a source tape drops at the handover and the mark is carried by the
  name in flight until the target count rises, so five unary count
  stacks hold $d+d'$ marks throughout and a zero-bit name is enumerated
  by its mark alone. Every move conserves storage and takes exactly
  $2p+2$ transitions. Inside a pair the two registers are popped in
  lockstep onto the query, the probe is launched, the restored query is
  popped back onto both registers and one transition records the answer
  and hands the right register to the park move; a pair therefore costs
  $6p+m(3p+4)+10$ steps. A row loads its left name, consumes the right
  dictionary onto the parked tape, exits, parks the left name, returns
  the right names and exits again. `Sweep.sweep` proves the exact run
  for $d$ and $d'$ names on a packet with $m$ records, the peak at the
  halt, and the restoration of both dictionaries; `Sweep.call` is the
  exact run; `Sweep.table_eq` identifies the answer stack with the
  reversed row-major table and `Sweep.answer_eq` identifies each answer
  with the adapter of the checked search. `Sweep.stall` and
  `Sweep.form_stall` record that a source shorter than its count stalls
  in the move and that unequal registers stall in the formation.
* `e334f5af13` schedules the module in both drivers, extends the
  [packet audit](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py)
  with the sweep's step count and row-major answers, adds the
  [corruption check](research/reports/2026-11-29-general-urm-treewidth/urm-column-corrupt.py),
  and updates the proof map, catalogues, separator report, paper and
  PDF. `check.sh` schedules the module in the Mathlib list, which was
  not run.

**Remaining work.** Traverse the enumerated pairs as the search
requires, run the rest of the separator search, group the records,
assign slots and write the preorder file at bit cost, clearing the
dictionary and the planner's own data. Derive the row layout and
integrate classification, branch execution, forest and canonical
tests, signed arithmetic, insertion and the physical close in one
bounded service. Generate the final reply. Connect the local validity
predicates, tree and keyed rules to the Mathlib matching solver. The
earlier exhaustive driver retains its factorial search cost.

### Fresh build and checks

Run from the repository root with `out` set to a new absolute private
directory name. The driver creates it.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$toolchain" "$out"
python3 -B "$d/urm-column-corrupt.py" "$out/columns.jsonl"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
python3 -B "$d/urm-separator-audit.py"
python3 -B "$d/urm-packet-histogram-audit.py"
python3 -B "$d/urm-signed-count-replay.py"
python3 -B "$d/urm-signed-join-tiny.py"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

All invocations used installed Lean 4.35.0 with
`-M24576 -j1 --trust=0`. The module was first iterated alone against
the predecessor's 68 object files, whose source hashes were verified
equal to the committed sources; a clean single-module compile of the
final source took 48 s and 820 MB. The driver then ran twice from empty output
directories. The first run built all 69 modules but stopped at the log
audit: thirteen `#print axioms` lines named private lemmas, which Lean
reports under mangled names. Those lines were removed and the driver
was rerun on the committed sources; the kernel replay and the
declaration audit cover private declarations regardless. The final run
exited zero in 6 min 15.68 s while the Python regressions were active
on the machine. GNU time reported 1,462,412 KiB maximum RSS. The 12 GiB
cgroup recorded no OOM events. Every other figure below is from the
final run unless stated.

* All 69 modules built on `Init`. All source hashes matched after replay.
  There were no warnings or errors and no `sorry`, `sorryAx`,
  `admit`, `native_decide`, `axiom` or `unsafe` tokens in these
  sources. All 338 distinct `#print axioms` results matched. The
  new module contributes 14 queries and 411 declarations.
* Kernel replay passed over 5,854 declarations, skipping 59 generated
  unsafe or partial declarations, one of them the `Sweep.eval`
  recursion helper. `Lean.collectAxioms` checked all 5,854 including
  those 59. Only `propext`, `Classical.choice` and `Quot.sound`
  appeared. Counts agree module by module.
* Static inventory checked 1,532 modules scheduled once and 2,156
  ordered local imports in the Mathlib driver list, and 69 modules
  with 92 ordered local imports in the Init driver. Parsed 119 Python
  files and ran `bash -n` on both shell drivers. Synthetic parser
  tests covered 6,036 queries with eight accepted and 110 rejected
  examples. All 2,992 local links in five touched documents resolved.
  These checks do not certify the Mathlib build, which was not run.
  The diff from the starting head passed `git diff --check`.

| Replay | Local result |
|---|---|
| Sweeps | 20 sweeps at every prefix, $p\le3$ and $m\le4$, on a left dictionary of $p+1$ names and a right dictionary of $p+2$ names, each checked for peak, row-major answers against the records and both dictionaries returning to their start; 6 sources shorter than their count stalled. |
| [Packet receipt](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py) | 9,228 enumerated ordered pairs among the first three dictionary names of 1,041 packets in 1,672,038 sweep steps with 1,711 hits, all priced from the record count and name width alone and matched with the Python oracle on every packet. The eleven earlier receipt fields, the groupings and the 35,758 instructions were unchanged on every packet. |
| Corrupted receipts | On each of the 1,038 packets with a dictionary name: one extra sweep step, a flipped, dropped or swapped sweep answer, one extra query step, a flipped query answer, one move added and one move removed; and on every packet a receipt truncated to the eleven earlier fields. All 19,425 were rejected. |
| Separate physical passes | 1,189,420 query steps and 79,172 cursor steps as before; 1,148,775 dictionary steps, 233,017 script symbols, 1,057,556 cleanup and clock steps, 647,482 trial bits, 1,277,716 close steps and 522,243 serial steps, as before. |
| [Independent histogram check](research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py) | All 1,029 serialized groupings matched tranche 88 byte for byte; `groups.jsonl` is byte-identical. Python signed tables agreed with direct enumeration, including 17 infeasible cases, 379 ties and 4,133 joins. |
| Other Lean tests | 425 probes, 20 probe-backed searches, 54 keyed jobs, 4,100 cuts, 320 splits, 96 separators, 256 tagged subsets, 147 address splits, 8,064 masked classifications, 1,323 lookups, 81 double passes with 2,646 calls, 10,536 packet cases, 55 clocks, 50 restoration clients, 476 grids, 54 synthetic job sequences, 5 serial passes with 6,670 steps, 425 formed queries and 80 name moves. |
| Python regressions | All 32,768 six-vertex graphs, 512 nine-vertex checks, 32 sparse graphs and three malformed inputs. 394 signed packets including 245 infeasible and 78 ties. 137 histograms with 113 unrank queries, 32 weighted histograms with 62 weighted unrank queries and 120 joins with 3,913 merges. |

### Paper and local evidence

Two cached builds with the installed Tectonic 0.17.0 and
`SOURCE_DATE_EPOCH=1798632000` gave byte-identical 130-page
PDFs. The TeX log had no overfull or underfull boxes and no undefined
references. A strict parse checked the cross-reference stream at its
declared offset, 164 top-level objects, 164 streams of declared length,
all 164 inflated and five object streams holding 847 objects. Inspected
rendered page 43, which carries the cursor and sweep paragraphs. The
open bit costs now close on page 48; pages 38–41 still give the written
algorithm and pages 41–48 detail the scope of the machine proofs.

Private evidence on nibbles is in
`/home/derekblair/projects/math/math-formalize89-197.p0imnr`.
`run1` is the stopped first driver run and `run2` the final run. The
following SHA-256 digests use paths there except the last six
repository paths.

~~~text
ee046fdc1b2abd1da38f8a7d4f609a6f0984f28504a9026378fbfe65a1ea23e1  run2/out/sources.sha256
34b9b6a407d6e02c3d1c5eb85d5b01a2ebc3eab4f9130a8dfa91cc95c33e7eef  run2/out/checked.log
1c2e1e16c859c00ddc73ed05be826f7741fbca30fa5e9bfcfffc1279b4fd2a9e  run2/out/Replay.log
8d350f64e585684cdba5fa1b273b9c9663f717ca0fda360e56bba323470517a5  run2/out/Audit.log
b72b8c0ddcdb1cf0ec5f149d740d2dfb9c65764019bec2d50b2b4fc833a0bab3  run2/out/Test.log
7f372fae660fad61b672b42e41e4f829d184585aa0c9f1a3db6ca81e42aa5881  run2/out/columns.jsonl
42614f92f31ca9bb95ee67b737a7b146308956973f3c8b110c55862d433b7769  run2/out/groups.jsonl
6d404251e431ef9bf5e7805b101a3df4d5da5742311b0489309a27984e3e7698  static/column-audit-run2.log
5fcaa2456d80f9e44f72df705b61ded480e808d809a2ba485a592f1080f72623  static/column-corrupt-run2.log
995ace517631372e0de95626acf653fde686a2322da584b921704eb1e56e15d3  regress2/group.log
2f6ece5a3461316030b6c07afd68ec21e2461d3048d9e3f7e345abd33fb4ce43  regress2/separator.log
f3e8cdb9ebb916e03b5cd4486301dea7349ec32f7f7f42aaa5cdd9ba72646ca4  regress2/histogram.log
e514b95e9403e7c1250f2890bb767e280d46f7071e32619af3578aa4382bbdad  regress2/signed-replay.log
9ec45b5b56f08ee3aa09828f888678d49a1c4e2e2e94b2c3a97d534a999509cd  regress2/signed-tiny.log
6db6876a15fabe9065ccd81faf74bc0bf2a0d921a50646b368cb032329b89089  regress2/repair-selftest.log
a2a9dd3dce38e8b0133fcf0a5afb18f46089947b7db66d6462a40d51c9e6972e  static/inventory-run1.log
d903d0c280354f6aa8bb305d3a662c624d1275906a3273f8a61ba22fd99e5163  tex/one/paper.pdf
581f64036d1716a16a3a6ca0a157e32481bdcf0c506fbdb4d67f41c1e769646c  tex/one/paper.log
173056beb796c81da1fee26acd8ac250681d67bedbc214e9396736b3ee3ca6fd  tex/parse.log
44ae9abe6cdc11b3d778adc9d74d6bbdf30dea122f043592203c68f1cc71b535  run2/run.log
3a1bb301fde5ce3b4425fa161ce2f52e9a746222719ae6f4533c0e4176835b5e  run2/run.resources
98993bc4c9ca381625544698f2aa884056a347f8bce0148047f650677b74713d  run2/memory.events.after
5cc124d8fedea5481596bbe13d312c4346903c2ba2bf5fecaf79d9049d433ffb  preprints/general-urm-treewidth/paper.tex
d903d0c280354f6aa8bb305d3a662c624d1275906a3273f8a61ba22fd99e5163  preprints/general-urm-treewidth/paper.pdf
4ef629a7b7c597e460296b4ed2150449c529b09f87e968f690538ecfbdc0218d  research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSweep.lean
6c5665afc107fb39fb855a84e11e706ce7d86ce6adb293403c1452779d870aba  research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh
1325b6ecd6ab5105a9a4b6abb1c30b1d00e1bedb76b4ae7ea288ea6aa007ea3f  research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py
fca071b23403e3635531ac2e0c00022e4bfae97732259ddeefd8f65b583b6fa0  research/reports/2026-11-29-general-urm-treewidth/urm-column-corrupt.py
~~~

## Nibbles math-formalize88-197

**PARTIAL, 30 December 2026.** The [query pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphQuery.lean)
produces the directed query word from two names held in dictionary
format, answers it on the endpoint columns and restores both
registers at bit cost. The [cursor](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCursor.lean)
moves the top name of a dictionary-format tape onto another in
$2p+2$ steps, which loads a register from the dictionary and stores
it back. This closes the named gap of producing query words and
charges the loading of one name. The [full bit bound](preprints/general-urm-treewidth/paper.pdf#page=42)
for matching remains a written result: enumerating the dictionary
into registers as the search requires, the separator search,
grouping, slot assignment and the preorder file are still uncharged,
and the matching-solver equivalence was not approached. nibbles has no
Mathlib checkout, so the Mathlib-importing driver could not be run or
extended with proof work here. Its edited modules are checked in the
Init build.

The clean linked checkout matched the fetched draft head
`bfcc5534f592d2f007a2bc7316324389bccd7786`. Both GitHub checks were
queued there and at the pushed checkpoints `3f86023a00`,
`50c32aa163`, `d2f123d6da`, `e416f79a7b` and `a58938a986`; none has
failed. The following evidence is local to nibbles.

### What the new proofs cover

* `3f86023a00` adds [Query](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphQuery.lean).
  A register stores a name as the dictionary does: every bit doubled,
  low bit on top. The formation pops the left and right registers in
  lockstep and pushes the pair of first components onto the query.
  After $p$ steps the high bit of each name is on top, which is the
  column order, and the query is `Probe.key`. One transition notices
  the empty registers. The probe runs unchanged inside the ask mode;
  on its halt the query is the restored word and the scratch stack is
  empty. The restoration pops that word in lockstep, pushing each
  component twice onto its register, and one transition halts.
  `Query.directed` proves exactly $2p+m(3p+4)+6$ steps and at most
  $m+6p+2mp+7$ bits at every prefix, the probe's own allowance plus
  both registers and two mode bits. The proof composes three spans:
  the formation loses two bits per step, the lifted probe span covers
  the ask mode, and the restoration regains two bits per step toward
  the halt. `Query.call` is the exact run and `Query.adj_eq` identifies
  the answer with `Probe.adj`, the adapter of `Index.search_eq`.
  Registers of unequal length stall in the formation mode.
* `e416f79a7b` adds [Cursor](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCursor.lean).
  A unary clock of $p$ marks delimits one name on a source tape that
  may hold many. The pop phase moves the top $p$ doubled bits onto a
  turn stack, so the name arrives high bit on top. One transition
  closes the clock and the push phase moves the turned name onto the
  target, each symbol keeping only its first component, so the low bit
  is on top again; one further transition halts. `Cursor.run` gives
  exactly $2p+2$ steps, `Cursor.conserve` shows that the clock drains
  while the name is in flight, so the start is the peak at
  $p+2(|a|+|b|)+2$ bits, and `Cursor.span` charges it. `Cursor.take`
  loads the top dictionary name into a register, `Cursor.give` stores
  a register back on top of a dictionary tape, and `Cursor.stall`
  records that a source shorter than the clock halts after moving the
  symbols it has. Rearming the pass between two moves and exchanging
  the tape roles is left to the controller.
* The [replay driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
  builds 68 modules and tests 425 formed queries and 80 name moves on
  the probe fixtures, with 12 stalled unequal registers and 6 stalled
  short sources. Its packet audit asks every ordered pair among the
  first three dictionary names through the physical pass and takes
  those names onto a register stack and gives them back, reporting
  the step totals and answer bits. The [independent audit](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py)
  derives all three from the records and the dictionary order.
* `50c32aa163` and `a58938a986` update the proof map, catalogues,
  separator report, paper and PDF. `check.sh` schedules both modules
  in the Mathlib list, which was not run.

**Remaining work.** Enumerate the dictionary into registers and name
tapes as the search requires, run separator search, group the records,
assign slots and write the preorder file at bit cost, clearing the
dictionary and the planner's own data. Derive the row layout and
integrate classification, branch execution, forest and canonical
tests, signed arithmetic, insertion and the physical close in one
bounded service. Generate the final reply. Connect the local validity
predicates, tree and keyed rules to the Mathlib matching solver. The
earlier exhaustive driver retains its factorial search cost.

### Fresh build and checks

Run from the repository root with `out` set to a new absolute private
directory name. The driver creates it.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$toolchain" "$out"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
python3 -B "$d/urm-separator-audit.py"
python3 -B "$d/urm-packet-histogram-audit.py"
python3 -B "$d/urm-signed-count-replay.py"
python3 -B "$d/urm-signed-join-tiny.py"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

All invocations used installed Lean 4.35.0 with
`-M24576 -j1 --trust=0`. Both modules were first iterated against a
private build of the 66 earlier modules. The driver then ran twice
from an empty output directory on committed sources: after the query
checkpoint, and after the cursor checkpoint on the final sources.
The final run exited zero in 5 min 23.74 s while other Lean lanes were
active on the machine. GNU time reported 1,594,408 KiB maximum RSS.
The 12 GiB cgroup recorded no OOM events in either run. Every other
figure below is from the final run unless stated.

* All 68 modules built on `Init`. All source hashes matched after replay.
  There were no warnings or errors and no `sorry`, `sorryAx`,
  `admit`, `native_decide`, `axiom` or `unsafe` tokens in these
  sources. All 324 distinct `#print axioms` results matched. The
  new modules contribute 16 queries and 213 declarations.
* Kernel replay passed over 5,443 declarations, skipping 58 generated
  unsafe or partial declarations, one of them the `Query.eval`
  recursion helper. `Lean.collectAxioms` checked all 5,443 including
  those 58. Only `propext`, `Classical.choice` and `Quot.sound`
  appeared. Counts agree module by module.
* Static inventory checked 1,531 modules scheduled once and 2,154
  ordered local imports in the Mathlib driver list, and 68 modules
  with 90 ordered local imports in the Init driver. Parsed 118 Python
  files and ran `bash -n` on both shell drivers. Synthetic parser
  tests covered 6,022 queries with eight accepted and 110 rejected
  examples. These checks do not certify the Mathlib build, which was
  not run. All added local links resolved. The diff from the starting
  head passed `git diff --check`.

| Replay | Local result |
|---|---|
| Formed queries | 425 calls at every prefix, $p\le3$ and $m\le4$, each checked for peak, answer against the adapter and register restoration; 12 stalled unequal registers. |
| Name moves | 80 moves at every prefix, $p\le3$ and up to four names taken and given back, each checked for peak and both tapes returning to their start; 6 stalled short sources. |
| [Packet receipt](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py) | 9,228 physical queries on all ordered pairs among the first three dictionary names of 1,041 packets, 1,189,420 steps and 1,711 hits, and 79,172 cursor steps taking those names onto a register stack and giving them back, all matched by the Python oracle on every packet. The eight tranche-87 receipt fields, the groupings and the 35,758 instructions were unchanged on every packet. |
| Corrupted receipts | On each of the 1,038 packets with a dictionary name: one extra query step, a flipped answer bit, a dropped answer, one move added and one move removed; and on every packet a receipt truncated to the ten earlier fields. All 6,231 were rejected. The 8,328 earlier single-field corruptions of tranche 87 were not repeated. |
| Separate physical passes | 1,148,775 dictionary steps, 233,017 script symbols, 1,057,556 cleanup and clock steps, 647,482 trial bits, 1,277,716 close steps and 522,243 serial steps, as before. |
| [Independent histogram check](research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py) | All 1,029 serialized groupings matched tranche 87 byte for byte. Python signed tables agreed with direct enumeration, including 17 infeasible cases, 379 ties and 4,133 joins. |
| Other Lean tests | 425 probes, 20 probe-backed searches, 54 keyed jobs, 4,100 cuts, 320 splits, 96 separators, 256 tagged subsets, 147 address splits, 8,064 masked classifications, 1,323 lookups, 81 double passes with 2,646 calls, 10,536 packet cases, 55 clocks, 50 restoration clients, 476 grids, 54 synthetic job sequences and 5 serial passes with 6,670 steps. |
| Python regressions | All 32,768 six-vertex graphs, 512 nine-vertex checks, 32 sparse graphs and three malformed inputs. 394 signed packets including 245 infeasible and 78 ties. 137 histograms with 113 unrank queries, 32 weighted histograms with 62 weighted unrank queries and 120 joins with 3,913 merges. |

### Paper and local evidence

Two cached builds with the installed Tectonic 0.17.0 and
`SOURCE_DATE_EPOCH=1798632000` gave byte-identical 129-page
PDFs, before and after the cursor paragraph. The TeX log had no
overfull or underfull boxes and no undefined references. A strict
parse checked the cross-reference stream at its declared offset, 163
top-level objects, 163 streams of declared length, all 163 inflated
and five object streams holding 841 objects. Inspected rendered pages
42 and 43, which carry the two new paragraphs. Pages 38–41 give the
written algorithm and pages 41–47 detail the scope of the machine
proofs.

Private evidence on nibbles is in
`/home/derekblair/projects/math/math-formalize88-197.iJojPB`.
`run1` is the query-checkpoint driver run; `run2` is the final run.
The following SHA-256 digests use paths there except for the last
four repository paths.

~~~text
2a53372c289eb94c3032ebee68c1504eb0ea0029a41cd45178b9da460849ac21  run2/out/sources.sha256
9fcbdf5f7b1983ff7dbfb06ac2e82772f37c25835cb54db22bc5243617303fa1  run2/out/checked.log
275b5f8a37987c92eb132ecf268baab56b827e76ba39390bcd6524dcc9fd2b55  run2/out/Replay.log
6afb6f183fe8813fa572ad984ad251c18941a580e62bd2c7a217a3ba9b4b6925  run2/out/Audit.log
f594518281544f03e34cf2adb57a9db883b10a86d9a0b39b4dd5daa12212cc1a  run2/out/Test.log
cc934e674e2ad724edc91c2746aa10f93d621d581d7d804e5119997d53480ca9  run2/out/columns.jsonl
42614f92f31ca9bb95ee67b737a7b146308956973f3c8b110c55862d433b7769  run2/out/groups.jsonl
10f30326879388fc1cdb1f5dc11dd97c2346585620fba58437e6c1670ea35a60  run2/out/column-audit.log
995ace517631372e0de95626acf653fde686a2322da584b921704eb1e56e15d3  regress2/group.log
2f6ece5a3461316030b6c07afd68ec21e2461d3048d9e3f7e345abd33fb4ce43  regress2/separator.log
f3e8cdb9ebb916e03b5cd4486301dea7349ec32f7f7f42aaa5cdd9ba72646ca4  regress2/histogram.log
e514b95e9403e7c1250f2890bb767e280d46f7071e32619af3578aa4382bbdad  regress2/signed-replay.log
9ec45b5b56f08ee3aa09828f888678d49a1c4e2e2e94b2c3a97d534a999509cd  regress2/signed-tiny.log
e9384b7fe1e8a237401923b1a6c8111bc3ddbcdd4d2f92e5785d7bb5b9133a92  regress2/repair-selftest.log
e1006112b2d4a8d44038cb105fb73cfd82ced96aac85c355a484427d634b65e5  static/inventory-run2.log
16999d758523475cd57a8162b8435f4625eb71dd5daa08c7f64ad1ab62f30d12  static/columns-compare-run2.log
8e3d7e3ecfd6235f698d6a863d62214619a3b436c7a1e3494308fb7620f4bda2  static/query-negative-run2.log
944bbdb76a9a3873bab7e784ca5f0d0e1e1dffa2b017fcfa775c4615e727faf5  static/links-run2.log
82771449151dece615b7a80226dece29675c3b239ba4992e236a459706eb3956  tex2/paper-1.pdf
033886ca2a810cd91ad28d03731db6b52ed964759844412ead02d1296b9056bb  tex2/paper-1.log
08b567b26e52058ae994b8762b3b62e41daef3154fc3af557a4bce58c779db56  tex2/parse.log
d452a0170e73cc2458bdbb4c37c88a5b2a8a0fe79e1bb746886f9cd04685d08a  run2/run.log
34b4bee93a6032901b92003005735fa8cafaaf25c1d438e26ad1dae0c6a68e7e  run2/run.resources
7fab50812170c0a04a45d96382589b139a35f4fac2971385eb0f803222cbade8  run2/memory.events.after
87f6cb9e0e6180cec404504935e2b1aada7c27dbf1c607f10a73a2cbe1419c67  preprints/general-urm-treewidth/paper.tex
82771449151dece615b7a80226dece29675c3b239ba4992e236a459706eb3956  preprints/general-urm-treewidth/paper.pdf
f2820862dec8b80c4aa69c2fdb8dee9505bc892fa5eb86ebfb0ca3a98b4145a9  research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphQuery.lean
370c32975d2b18e7bd3bb44d36dac8eb36353a7b069c0b82772bbab21f02169e  research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCursor.lean
~~~

The query-checkpoint run, before the cursor existed, exited zero in
4 min 57.32 s with 67 modules, 317 axiom queries and 5,353 replayed
declarations, and gave the same query figures.

~~~text
e715346280776ea802f91e236fcbcf0d8fe07a6614a315bc9ebe5503f10c1a12  run1/out/sources.sha256
62b19210763aef05a1028e2f64ad6b91933d70873e0b94ec47101e72cd57fe01  run1/out/checked.log
931ea2f44ea6bf715a3014e3258ad3d15fb1ea20bde7a7794ab62aa48709ae3f  run1/out/Replay.log
ab5b6641bd0f882e0c4f82e6ad3a237cd5d2782577f4d92558f4cb7f1379f38c  run1/run.resources
~~~

## Nibbles math-formalize87-197

**PARTIAL, 30 December 2026.** The [serial pass](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSerial.lean)
turns the preorder file of the numbered tree into the reverse script
and the unary slot count. [Clocks.produce](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphClocks.lean)
charges it inside the setup. The planner hypothesis of
[Index.execute](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRun.lean)
now ends at that preorder file instead of the reverse script. The
[full bit bound](preprints/general-urm-treewidth/paper.pdf#page=38)
for matching remains a written result. Matching-solver equivalence
was not approached: nibbles has no Mathlib checkout, so the
Mathlib-importing driver could not be run or extended with proof
work here. Its three edited modules are checked in the Init build.

The clean linked checkout matched the fetched draft head
`73c37d6d549e3efed911edefaba842391f4327cb`. Both GitHub checks were
queued there and remained queued at the pushed checkpoint
`4f5b2560aa`. The following evidence is local to nibbles.

### What the new proofs cover

* `52a8873e4f` adds [Serial](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSerial.lean).
  The preorder file has a unary header of $b=t+1$ marks, then each
  node of the numbered tree with the command word that the postorder
  script emits for it, low bit first, and a terminator. Its body has
  exactly $C$ symbols. A park stack turns preorder into reverse
  postorder. A leaf emits its frame at once, a unary command parks
  its frame and a join parks a three-symbol mark. When a subtree
  completes, parked entries move to the output until a join still
  waiting for its left child is found. The output is the reversed
  script tape and the header fills the slot count. A leaf costs 4
  steps, a unary command $2|c|+4$ and a join 8, so the pass takes
  $(t+2)+6((t+2)+D(2(t+1)+w+6))$ steps and $2((t+2)+C)+6$ bits at
  every prefix. The proof is a continuation-passing induction on the
  tree: reading one tree ends exactly where its emitted commands
  meet the parked continuation.
* `04ccd84ee4` adds the serial mode to the setup and lifts the pass
  to the cleanup handoff in at most `Serial.time` steps and
  $3N+s+2C+2b+X+30$ bits, counting the restored packet stacks, the
  columns and the client. [Clocks.launch](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLaunch.lean)
  and [Index.execute](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRun.lean)
  now take a planner that ends at `Clocks.serial`. Their time and
  peak bounds keep the form $6N^2+8N+U+R+4+\cdots$ and
  $2+\max\{6N+s+27+Z,M,R+X,D+a+2+P\}$; the fixed cubic
  $R=E(N)+s$ now also covers the serial time and storage.
* `8daf09f0ec` extends the [replay driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
  with the module, a deep and wide tree test, and the serial pass on
  every packet fixture. The [independent audit](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py)
  derives the serial step count and the reverse script tape from the
  replayed instructions and compares both with the Lean run.
  `32a1ae508d` updates the proof map, READMEs, separator report,
  paper and PDF.

**Remaining work.** Produce query words, run separator search, group
the records, assign slots and write the preorder file at bit cost,
clearing the dictionary and the planner's own data. Derive the row
layout and integrate classification, branch execution, forest and
canonical tests, signed arithmetic, insertion and the physical close
in one bounded service. Generate the final reply. Connect the local
validity predicates, tree and keyed rules to the Mathlib matching
solver. The earlier exhaustive driver retains its factorial search
cost.

### Fresh build and checks

Run from the repository root with `out` set to a new absolute private
directory name. The driver creates it.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$toolchain" "$out"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
python3 -B "$d/urm-separator-audit.py"
python3 -B "$d/urm-packet-histogram-audit.py"
python3 -B "$d/urm-signed-count-replay.py"
python3 -B "$d/urm-signed-join-tiny.py"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

All invocations used installed Lean 4.35.0 with
`-M24576 -j1 --trust=0`. A first driver run failed on
`URMPostorderGraphRun`, whose planner hypothesis still named the
handoff state. After the fix the driver ran again from an empty
output directory and exited zero in 13 min 04.94 s while two other
Lean lanes were active. A cosmetic blank line in the clock module
then changed, so the driver ran once more from an empty directory
on the final sources. It exited zero in 5 min 47.07 s. GNU time
reported 1,567,108 KiB maximum RSS. The 12 GiB cgroup recorded no
OOM events in either run. Every other digest below was the same in
both runs.

* All 66 modules built on `Init`. All source hashes matched after replay.
  There were no warnings or errors and no `sorry`, `sorryAx`,
  `admit`, `native_decide`, `axiom` or `unsafe` tokens in these
  sources. All 308 distinct `#print axioms` results matched. The
  new module contributes 18 queries and 292 declarations; the four
  changed modules contribute 505.
* Kernel replay passed over 5,230 declarations, skipping 57 generated
  unsafe or partial declarations. `Lean.collectAxioms` checked all
  5,230 including those 57. Only `propext`, `Classical.choice` and
  `Quot.sound` appeared. Counts agree module by module.
* Static inventory checked 1,529 modules scheduled once and 2,152
  ordered local imports in the Mathlib driver list, and 66 modules
  with 88 ordered local imports in the Init driver. Parsed 118 Python
  files and ran `bash -n` on both shell drivers. Synthetic parser
  tests covered 6,006 queries with eight accepted and 110 rejected
  examples. These checks do not certify the Mathlib build, which was
  not run. All added local links resolved. The diff from the starting
  head passed `git diff --check`.

| Replay | Local result |
|---|---|
| Serial pass on packets | 1,041 packets. The reverse script tape and step count matched the Python oracle on every packet, 522,243 serial steps in all. The earlier six fields were unchanged from the previous tranche on every packet. |
| Corrupted receipts | 8,328 single-field corruptions rejected: seven numeric fields on every packet and one tape symbol on every packet. |
| Separate physical passes | 1,148,775 dictionary steps, 233,017 script symbols, 1,057,556 cleanup and clock steps, 647,482 trial bits, 1,277,716 close steps, as before. |
| [Independent histogram check](research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py) | All 1,029 serialized groupings matched the previous stream byte for byte. Python signed tables agreed with direct enumeration, including 17 infeasible cases, 379 ties and 4,133 joins. |
| Other Lean tests | 5 serial passes on a 60-node spine, a 255-node join tree, a 40-level mixed tree and two small trees (6,670 steps). 425 probes, 20 probe-backed searches, 54 keyed jobs, 4,100 cuts, 320 splits, 96 separators, 256 tagged subsets, 147 address splits, 8,064 masked classifications, 1,323 lookups, 81 double passes with 2,646 calls, 10,536 packet cases, 55 clocks, 50 restoration clients, 476 grids and 54 synthetic job sequences. |
| Python regressions | All 32,768 six-vertex graphs, 512 nine-vertex checks, 32 sparse graphs and three malformed inputs. 394 signed packets including 245 infeasible and 78 ties. 137 histograms with 113 unrank queries, 32 weighted histograms with 62 weighted unrank queries and 120 joins with 3,913 merges. |

### Paper and local evidence

Two [cached Tectonic builds](preprints/general-urm-treewidth/README.md#rebuild)
with `SOURCE_DATE_EPOCH=1798632000` gave byte-identical 129-page
PDFs, one page longer than before. The TeX log had no overfull or
underfull boxes and no undefined references. A strict parse checked
the cross-reference stream, 163 objects and 163 streams of declared
length, and every page stream inflated. Inspected rendered pages 44
and 45, which carry the new paragraph. Pages 38–41 give the written
algorithm and pages 41–47 detail the scope of the machine proofs.

Private evidence on nibbles is in
`/home/derekblair/projects/math/math-formalize87-197.Ct0bkmIT5C`.
The following SHA-256 digests use paths there except for the last
two repository paths.

~~~text
df6359d12a5bf90fb827579a26eba662c702cd1e2070beaba0f05195f7351f01  run3/out/sources.sha256
16dd33aa743836cd6916d7b4b17716e62063cb8a905c4ba8e699dad5beea3cd9  run3/out/checked.log
67670b4e1f56d289bcedbfa05233987fec3cd128256d11a62a031e47aaae6027  run3/out/Replay.log
3dc2822df83b07749f03a14fb0d5cb38a68444236ee6128335f691f150790952  run3/out/Audit.log
b019a62b47a9c166c3e6390ec270f8549ad0db8455034aea39d51947943763ec  run3/out/Test.log
87c7e032e0b0f3c55b380382bf1b2af510dce922574f52ac18711d55bae71429  run3/out/columns.jsonl
42614f92f31ca9bb95ee67b737a7b146308956973f3c8b110c55862d433b7769  run3/out/groups.jsonl
ba41ac5d730061ca46540999d3f35ce710be9e5b1ca2822c4bfa9cad9680016b  run3/out/column-audit.log
67ece761dba20edcdcd6aa4af143131d81387c069b16e69b66d11f60f95eab73  run3/group.log
56c73d0e9c1c30566ebc8c14b8edde8486b7ce94c071446235b2a5a2abc321a7  audit/audit.log
075c1310d79d3c80199079f1ce77d34487553ebb9c7795b0a48fe8a81af57629  audit/negative.log
e15c36d1d8db8b45f1d1197d35357efeb3b2eca1ccfab0cee19988b6dc786df2  audit/compare.log
32006d9e30f46c4ce174b8363d20784cff2128bf2cfbfb4c666afa02ebd1cd8e  audit/static.log
d85e523959ea35c3a68db95fecf604f9fbcc14a411c1efbca7ec09ef2b589405  audit/parser.log
3eb574132bade3817404f6b3ac1ed0337457558d70e7efe47bb3d1c66f00a175  run3/run.log
eb5c75b64193a7b58ad6f5428d07e431f6de5bd2ccadd9d0848b45fbe55f3754  run3/run.resources
d96cfcaf0e915e9ab516d34f9351a43b4710b03841ac8182a597415fa552d888  preprints/general-urm-treewidth/paper.tex
d9b9b8177cd4d49fc2e789e731944ea87705048267107a7e338223457c1fddd3  preprints/general-urm-treewidth/paper.pdf
~~~

## Nibbles math-formalize86-197

**PARTIAL, 30 December 2026.** The [conditional run](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRun.lean)
now charges the physical construction of the incident dictionary and
both trial clocks. There is also a [local close](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialClose.lean)
that reads the next arity and switches tables after accumulation.
The [full bit bound](preprints/general-urm-treewidth/paper.pdf#page=38)
for matching remains a written result. The earlier 247-module Mathlib
driver still uses exhaustive search. Its Lean files were unchanged
and that build was not repeated.

The clean linked checkout matched the fetched draft head
`636ab10ce5ff90c433da41acb1a412c6fdc7727f`. Both GitHub checks were
queued there and at the paper checkpoint `7963c0b320`. The following
evidence is local to nibbles.

### What the new proofs cover

* `bde1210269`, `ad1f188e5d`, `ecf23f1515` and `7523a5ff5d`
  implement [release and clock generation](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphClocks.lean).
  Given a reversed script with $C$ symbols and $b=w+1$ unary marks,
  clear the old stacks, save the suffix in reverse order, turn the
  script and count $D$ commands. Sweeps and unary halvings write
  $2J+H=118b+17+g(37b+5)$ ones, with $g=\lfloor\log_2(b+1)\rfloor$.
  Put $W=121b+22+g(42b+12)$. For $N$ packet bits, $s$ suffix bits
  and $X$ bits of remaining client data these passes use at most
  $2N+s+C+W+2$ steps and $3N+s+2C+D+b+W+X+22$ bits. Both are
  [bounded by a cubic](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphLaunch.lean)
  in $N$ apart from the suffix and client.
* `4fc6d9d70d`, `1d66724dc6` and `74541f46b7` connect a
  [counted dictionary](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDictionary.lean)
  to the [packet reader](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphIndex.lean).
  Reading rows newest first and each right endpoint before the left
  gives the exact search order, even at name width zero. Through the
  restored columns and completed dictionary, the bounds are
  $6N^2+8N+3$ steps and $6N+s+29+Z$ bits for $Z$ user bits.
  [Index.execute](lean/docs/general-urm-treewidth.md#what-the-conditional-theorem-requires)
  leaves the intervening planner and the keyed event service as
  hypotheses. Its decoded output is the recursive root table for the
  supplied rules.
* `1d66724dc6` and `9c42aab7b8` verify [simple-graph conditions](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSimple.lean)
  for loopless packets with distinct unordered keys, including
  disjoint edge sets at joins and unique payload lookup in either
  orientation. [Reconstructing the slots](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReslot.lean)
  from the empty root with least-vacancy restoration on descent
  reproduces the complete numbered tree.
* `4fc6d9d70d` also checks [ordered edge alternatives](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialBranches.lean).
  For $H>0$ and supplied scan and pass results, each left row
  produces at most two entries, skip before select, retaining
  duplicates. The equality survives keyed collection.
* `b819f4eb97` and `43988370d7` combine the [script cursor](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialCursor.lean)
  and [operand switch](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialSwitch.lean).
  The script never underflows its table stack. With readers reset
  and the accumulator complete, the controller consumes the current
  frame, restores the next one after inspection, saves the result
  and loads the next operands or parks the root. The [proof map](lean/docs/general-urm-treewidth.md#closing-a-node-and-switching-operands)
  gives the local time and peak bounds.
* `2dd02550db` extends the [replay driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
  and [independent audit](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py).
  `7de23a37ef` and `7963c0b320` update the catalogue, reports,
  proof map, paper and PDF.

**Remaining work.** Implement query formation, separator search,
grouping, numbering and reverse script production on bit stacks.
Connect the local validity predicates, tree and keyed rules to the
Mathlib matching solver. Derive row layouts and integrate the close
with branch execution, forest and canonical tests, signed arithmetic
and insertion in one bounded service. Generate the final reply.

### Fresh build and checks

Run from the repository root with `out` set to a new absolute private
directory name. The driver creates it.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$toolchain" "$out"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
python3 -B "$d/urm-separator-audit.py"
python3 -B "$d/urm-packet-histogram-audit.py"
python3 -B "$d/urm-signed-count-replay.py"
python3 -B "$d/urm-signed-join-tiny.py"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

All invocations used installed Lean 4.35.0 with
`-M24576 -j1 --trust=0`. The first combined replay rejected
a duplicate generated `Script.dummy.eq_1`. Commit `9abd7a12f1` uses
a local definitional equality in the switch proof. Replay still
rejects any duplicate. The fresh driver ran again from an empty
output directory. It exited zero in 5 min 55.71 s. GNU time reported
1,595,668 KiB maximum RSS. The 12 GiB cgroup recorded no OOM
events. The subsequent independent histogram check also exited zero.

* All 65 modules built on `Init`. All source hashes matched after replay.
  There were no warnings or errors and no `sorry`, `sorryAx`,
  `admit`, `native_decide`, `axiom` or `unsafe` tokens in these
  sources. All 288 distinct `#print axioms` results matched.
  The 19 new modules contribute 77 queries and 1,486 declarations.
* Kernel replay passed over 4,868 declarations, skipping 54 generated
  unsafe or partial declarations. `Lean.collectAxioms` checked all
  4,868 including those 54. Only `propext`, `Classical.choice` and
  `Quot.sound` appeared. Counts agree module by module.
* Static inventory checked 1,528 modules scheduled once and 2,150
  ordered local imports. Parsed 118 Python files and ran `bash -n`
  on both shell drivers. Synthetic parser tests covered 5,986
  queries with eight accepted and 110 rejected examples. The
  inventory and synthetic tests do not certify the wider dossier.
  All 84 added local links resolved. The proof map links to each new
  module. The diff from the starting head passed `git diff --check`.

| Replay | Local result |
|---|---|
| Raw packets and numbered scripts | 1,041 packets, 5,179 records, 782 nonempty suffixes. Across 35,758 instructions including 4,141 joins, the original eight output fields agreed with the previous tranche on every packet. |
| Separate physical passes | 1,148,775 dictionary steps, 233,017 script symbols, 1,057,556 cleanup and clock steps, 647,482 trial bits, 1,277,716 close steps. Python independently recovered all six fields including name order and rejected 6,246 single-field corruptions. The clock tests start from a supplied script. The close tests use synthetic completed tables. |
| Edge proposals and classification | 1,536 ordered edge lists with repeated rows and failed scans. 6,144 calls including 4,608 padded misses. |
| Other Lean tests | 425 probes, 20 probe-backed searches, 54 keyed jobs, 4,100 cuts, 320 splits, 96 separators, 256 tagged subsets, 147 address splits, 8,064 masked classifications, 1,323 lookups, 81 double passes with 2,646 calls, 10,536 packet cases, 55 clocks, 50 restoration clients, 476 grids and 54 synthetic job sequences. |
| [Independent histogram check](research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py) | All 1,029 serialized groupings matched the previous stream byte for byte. Python signed tables agreed with direct enumeration, including 17 infeasible cases, 379 ties and 4,133 joins. |
| Python regressions | All 32,768 six-vertex graphs, 512 nine-vertex checks, 32 sparse graphs and three malformed inputs. 394 signed packets including 245 infeasible and 78 ties. 137 histograms with 113 unrank queries, 32 weighted histograms with 62 weighted unrank queries and 120 joins with 3,913 merges. |

### Paper and local evidence

The final two [cached Tectonic builds](preprints/general-urm-treewidth/README.md#rebuild)
with `SOURCE_DATE_EPOCH=1798632000` gave byte-identical 128-page
PDFs. Checked the TeX diagnostics, extracted layout text, strict PDF
parse and every page stream. Inspected rendered pages 42–46 and
rechecked page 44 after clarifying how the reader clears its name
marks. Pages 38–41 give the written algorithm and pages 41–46 detail
the scope of the machine proofs.

Private evidence on nibbles is in
`/home/derekblair/projects/math/math-formalize86-197.KGP0ktD3`.
The following SHA-256 digests use paths there except for the last
two repository paths.

~~~text
7c27fcfd2c422807c159eff9704de71350a2c25c145640c94d26931e2e071fbb  run/sources.sha256
a3649e7baa41fe476560ddd7a8db3a4ddf704c53528e470797ed1aa78d896ae6  run/checked.log
17e3a91ab7b417e11bee796743514382c7f8b07ed8758aa12a523afe0cae622b  run/Replay.log
dfd2d488f06e6dd9ac8f9d705def3931763ad976bda0f514ee6ffdaeeae069e5  run/Audit.log
0a1cdcd374a48307f9ebb6bc027d42909af10cd732a993618ea37fe58175a6c4  run/Test.log
daed2e9166a7fbec95a5af703d7bcbd931c6181f75b3da2a201b305e56c0b821  run/columns.jsonl
42614f92f31ca9bb95ee67b737a7b146308956973f3c8b110c55862d433b7769  run/groups.jsonl
bdcf3c0228e5cb7e20e44038c21b47aa75a3c28d95c128e6a651a46b55710252  run/column-audit.log
e53b0bb6bb447530f2df6ba0988c94b6c6b2479f00706fb212fd2213553cd106  audit.log
dfbfb4ff709488dd391c9923979cefc30a0730c727665528d3406936b0eed298  negative.log
7c08d184e467f0b4d060130b4b428576634800b492cda88fb8648db484e0c5b2  compare.log
995ace517631372e0de95626acf653fde686a2322da584b921704eb1e56e15d3  group.log
fe5a137e6b3f2da5e685b8b746125488eeeffaa4ed888b8aa99287102bc47587  run.log
128a122578334375df45ce742cf37fa630d1a4d421608099c430656468c71e21  run.resources
74fde5c587e94545e2ca357898ded1142cdc1653b9d0278a4a0538c832c64552  preprints/general-urm-treewidth/paper.tex
d95cbed3bbce6c9f529cee5bb55286e726ad50165a1dd17b301770902fe12750  preprints/general-urm-treewidth/paper.pdf
~~~

## Nibbles math-formalize85-197

**PARTIAL.** [Graph.planned](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPlan.lean)
now constructs a numbered plan from packet bits. [Graph.machine](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphMachine.lean)
checks a conditional run through the recursive root table for keyed
row rules. The full matching bit theorem on [pages 38–44](preprints/general-urm-treewidth/paper.pdf#page=38)
remains a written result. The earlier 247-module Mathlib graph driver
is unchanged and was not rebuilt.

The clean linked worktree matched the fetched draft head
`9c8c5f25264b804075afda2cab7f05ccd1e47858`. Both GitHub checks were
queued on that head, the last code checkpoint `601c423258` and the
paper checkpoint `9daf5eb119`. All verification below was local.
The PR remains a draft.

### New proofs and limits

* `f0ee7eec7f`, `3a2954d2ca` and `2205eaf363` connect the packet
  stacks to [five columns](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphColumns.lean)
  and the [typed grouping](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphInput.lean).
  For $p$ name bits and $u+1$ score bits, demultiplexing costs exactly
  $m(2p+2u+9)+2$ transitions after framing and the phase change.
  [Setup.front](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSetup.lean)
  bounds the whole prefix by $7N+3$ transitions and $5N+s+10+Z$
  bits, including the $s$-bit suffix and an initial client of $Z$ bits.
  The representation proof recovers every occurrence in order.
* `1359463770` supplies [Probe.directed and substitute](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAdjacency.lean).
  The query restores the two endpoint columns, both supplied words
  and the row count in $m(3p+4)+3$ transitions and $m+2(p+mp)+5$
  local bits. Replacing list adjacency preserves the grouping.
  Building the query words and accounting for all calls in a search
  are separate obligations.
* `5ed0c3db2a` and `2fde7db6eb` verify [stable slots](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphNumber.lean)
  and a [postorder script](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphScript.lean).
  For ordinary incident-name treewidth $t$ the measured width
  satisfies $w\le4(t+1)$. The tree has an empty root bag and at most
  $(2m+1)(3(w+1)+2)$ nodes. Both children use the same slots on their
  junction. The edge list is a permutation of the input with payloads.
  The occurrence judgment permits duplicate records and loops.
  It is independent of the Mathlib simple-graph validity judgment.
* `748b8e26a8` proves [keyed collection](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCollect.lean)
  and the [machine bound](lean/docs/general-urm-treewidth.md#what-the-conditional-theorem-requires).
  A first hit replaces just the payload. Each collected suffix has at
  most $2^J$ rows even if an update cancels to zero. For given $J,H$,
  branch function and payload competition this removes the separate
  operand-length assumption. The remaining setup starts at the five
  tapes. It must deliver both clocks and a state decoding to the
  generated script, empty table stack and empty accumulator. Service
  still has to realize each scheduled event within its local bounds.
* `80427b71b5` and `601c423258` check the [row scan](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialFacts.lean)
  and [reusable classification service](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialAction.lean).
  In a row of $n$ bits use a common layout with unary distances
  $A,B$ before and between the two slots and $R$ bits per rank.
  The scan restores the row and counters in $3A+3B+5R+16$ steps
  and $n+A+B+R+7$ bits. With $H>0$ and two supplied masks,
  $P_0=A+B+R+13$ and $T_0=3A+3B+5R+16+H+1$ suffice for this local
  worker. It retains the action and close bit, including on misses.
  It does not execute the indicated action.
* `9daf5eb119` updates the [proof map](lean/docs/general-urm-treewidth.md),
  catalogue, reports, paper and checked-in PDF.

**Still open.** Prove bit costs for the rest of separator search,
numbering, script and clock construction. Connect this occurrence
tree and the keyed row functions to the Mathlib matching solver.
Implement switching operand tapes, generating row layouts, running
branch, forest and canonical tests, signed arithmetic, insertion,
node close and final output on bit stacks. The list proofs and the
separate action service do not supply these implementations. The
earlier verified histogram driver retains factorial search.

### Local checks

From the repository root, choose a fresh absolute private output
path for `out`. The driver creates that directory. It also runs the
new [column and slot audit](research/reports/2026-11-29-general-urm-treewidth/urm-column-audit.py).

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$toolchain" "$out"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
python3 -B "$d/urm-separator-audit.py"
python3 -B "$d/urm-packet-histogram-audit.py"
python3 -B "$d/urm-signed-count-replay.py"
python3 -B "$d/urm-signed-join-tiny.py"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

All Lean invocations used the installed 4.35.0 toolchain with
`-M24576 -j1 --trust=0`, including tests, serializers, kernel replay
and axiom audit. The 12 GiB cgroup permitted the serial build.

* All 46 modules built fresh on `Init`. Source hashes rechecked before
  and after the remaining replays. No warnings, errors or
  `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom` or `unsafe`
  tokens in the claimed Lean sources. Matched all 211 distinct
  `#print axioms` queries. The 16 additions account for 61 queries
  and 1,191 declarations.
* Kernel replay passed over 3,382 declarations with 44 generated
  unsafe or partial declarations skipped. `Lean.collectAxioms` covered
  all 3,382 including the 44 and reported only `propext`,
  `Classical.choice` and `Quot.sound`. Replay and audit counts agreed
  module by module.
* The first driver process exited **143** during the column serializer,
  after successful compilation, replay, axiom audit and Lean tests.
  The cause was not established. The cgroup recorded no OOM events.
  There is no successful single-process exit or whole-run RSS claim.
  After rechecking all 46 source hashes, resumed the serializer and
  grouping commands on the same fresh objects. Both completed with
  exit zero. The 409,600 bytes in the interrupted column log exactly
  prefix the completed stream. The completed stream also matched
  the development run byte for byte. The receipt uses the resumed
  output, with the partial file retained separately.
* Static inventory checked 1,509 Lean modules scheduled exactly once,
  2,122 ordered local imports, 118 Python files parsed and both shell
  drivers with `bash -n`. The synthetic log tests covered 5,909 queries,
  eight accepted and 110 rejected examples. All predecessor Lean files
  are unchanged.

| Executable replay | Results |
|---|---|
| Raw packet to numbered script | 1,041 packets, 5,179 records, 782 nonempty suffixes. All typed fields and grouping widths checked independently. First successful guesses were 720 at $k=1$ and 321 at $k=2$. |
| Name-annotated slot replay | 35,758 operations including 4,141 joins. Reconstructed ordered trees and checked freshness, slot bounds, live names, child separation and empty roots. Erasing annotations gave the emitted commands. A local negative check rejected 7,287 corrupted outputs. |
| Lean graph and table tests | 425 directed probes checked at every prefix, additional overflow queries, 20 searches with the probe adapter and 54 keyed postorder runs compared with recursive tables. |
| Lean classification | 6,144 reusable calls including 4,608 padded misses. Checked masks, active and covered slots, equal and unequal ranks, high proposals, close, restoration and space. |
| Existing Lean tests | 4,100 cuts, 320 splits, 96 separators, 256 tagged subsets, 147 address splits, 8,064 classifications, 1,323 dual lookups, 81 double passes with 2,646 calls, 10,536 packets, 55 clocks, 50 word-restoring clients, 476 grids and 54 synthetic job sequences. |
| [Independent histogram replay](research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py) | 1,029 Lean groupings from all labelled five-vertex graphs and five sparse-label examples. Python signed tables matched literal buckets, including 17 infeasible cases, 379 ties and 4,133 joins. |
| Python regressions | All 32,768 six-vertex graphs, 512 nine-vertex split checks, 32 sparse graphs, three malformed files, 394 signed packets, 137 histograms with 113 unrank queries, 32 optimal histograms with 62 weighted unrank queries and 120 join histograms with 3,913 merges. |

### Paper and evidence

Two final [cached Tectonic builds](preprints/general-urm-treewidth/README.md#rebuild)
with `SOURCE_DATE_EPOCH=1798632000` produced byte-identical 126-page
PDFs. Checked TeX diagnostics, layout text, strict PDF parsing, every
page stream and rendered pages 41–44. The paper distinguishes the
bounds of the list implementation and the elementary transitions.

Local private evidence on nibbles is in
`/home/derekblair/projects/math/math-formalize85-197.58k5K48l`.
SHA-256 digests follow. The last two paths refer to the repository.

~~~text
b83dc277810fc3651ae29607c14bb1ffe92972ad9a99b8ca10aeccc492020516  proof/sources.sha256
d5143b49c9159b55fa82a7be1bdddfd28647e56d59855724ed0e3f4b39d992b8  proof/checked.log
099740078ff69ad221ecf386c46f657d6a6e92a7fe7de731fa340433113db8f5  proof/Replay.log
22dbc1546f5742dc282127361b7f7ad916b7062c35c5d7fdc5cf90c25614429e  proof/Audit.log
0c203e4a442ed0f1c90e12fd488f0c9994e94bdab63d3a626e50d75603742ca6  proof/Test.log
73a9f35c3178877ba84ca4f54102c31cf6755d42b6022d78f19591f4776990e7  proof/columns-resumed.jsonl
42614f92f31ca9bb95ee67b737a7b146308956973f3c8b110c55862d433b7769  proof/groups.jsonl
19e6c694d0338e47845d9f1fd4a31efcf875473c814e43f9ad4c89c96100940d  proof/column-audit.log
28bfaf4156e07d7a9dd0ca267f4550bdfbd1d757734c335ba2f9e815df3a9ced  combined.log
995ace517631372e0de95626acf653fde686a2322da584b921704eb1e56e15d3  group.log
febb48c25b1ef1b9037fe77ea2e0fee0b62aa8d4d6521faa4335bd03e0112e96  proof.log
a6460be4d445cd32c95bbe8ee507e599d5aa44695b0fca867af5625f5b0d4bee  preprints/general-urm-treewidth/paper.tex
fa2e3f65cee7ff1f3317ee88a7e1604635af2096d1438f2fcd349db0e3cd9c0d  preprints/general-urm-treewidth/paper.pdf
~~~

## Nibbles math-formalize84-197

**PARTIAL.** [Build.grouping](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGrouping.lean)
now proves the record-to-shape result at **ordinary treewidth**.
The separator decision, residual search, recursive construction and
width guarantee are checked. The end-to-end bit theorem on
[pages 38–43](preprints/general-urm-treewidth/paper.pdf#page=38)
remains a written proof. The concrete trial operations below reduce
the remaining local assumptions.

The clean starting tree matched the fetched draft head
`02de1b1cf22fe0e01031694279431c43b485bf99`. Both GitHub checks were
queued at that head and at the documentation checkpoint `151eb5943b`.
This receipt covers local verification on nibbles, with Lean sources
and drivers as of `aaef2dea95`. The old Mathlib graph driver was
unchanged and was not rebuilt.

### What the new proofs establish

* `bb09dc3349`, `fbc2e9bb53` and `027d55b270` check [residual minimum
  cuts](research/reports/2026-11-29-general-urm-treewidth/URMPostorderFlow.lean),
  the exact fixed-split vertex deletion problem, three-way terminal
  enumeration and [component balance](research/reports/2026-11-29-general-urm-treewidth/URMPostorderComponents.lean).
  For $3k+1$ distinct terminals in the current vertex set, the search
  succeeds iff deleting at most $k$ vertices can leave at most $2k$
  terminals in every remaining component. The cut proof accounts for
  cancellation, parallel arcs and arcs in opposite directions.
* `662886f741`, `8beda553a3` and `2cd1fa0fad` check the
  [construction](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md).
  For $m$ records with arbitrary payloads and a projection to pairs of
  natural names, the algorithm returns a guess $1\le k\le t+1$
  and a trimmed tree whose record list is a permutation of the input
  and whose measured width is at most $4(t+1)$. Here $t$ minimizes
  the natural width over ordinary rooted bag trees on the incident
  names. The program takes no decomposition or width as input.
  The total terminal assignment count, including failed guesses, is
  at most $(t+1)2m3^{3(t+1)+1}$. For each fixed split on $n$ vertices
  and budget $r$, [the measured decision](research/reports/2026-11-29-general-urm-treewidth/URMPostorderFlowWork.lean)
  takes at most $r+1$ residual searches and
  $(r+1)(n+(r+1)(3n+n^2))^2$ frontier tests. Each test uses list
  membership. The Lean program uses parallel unit arcs and two
  children by color. The written tape bound uses a dense matrix and
  individual components.
* `fbc2e9bb53`, `662886f741`, `8beda553a3` and `aaef2dea95` check the
  address gate, masked edge classification with six flags supplied,
  physical operand fetches and [Reuse.node](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialReuse.lean).
  For $a=2J+H$, the address gate restores the word and three unary
  widths in $2a+2$ steps. With $H>0$, classification through return
  costs exactly $3a+5$ steps and at most $3a+13$ bits. Independently,
  for one job with prepared operand tapes, let $F_i=(2J+3)n_i+2C_i+2$
  for $n_i$ rows and $C_i$ two-bit symbols and put $V=C_1+C_2$.
  Under the [local worker contract](lean/docs/general-urm-treewidth.md#a-job-with-two-physical-operand-tables)
  with $T_0$ steps and $P_0$ persistent bits, the job through close
  and reset uses at most $5\cdot2^a-2+2^a(3a+6+F_1+F_2+T_0+V)$ steps
  and $3a+16+3V+P_0$ bits at every prefix.
* `151eb5943b` updates the paper, catalogue, proof map and reports.

**Open formal work.** Implement setup from raw bits through record
decoding, grouping, nice-tree conversion, slot script, tables and
clocks. Supply bit-time and space bounds for these operations. Link
the new list representation to the numbered solver. Switch operand
tapes between jobs and implement the worker that decodes rows, derives
the flags, runs the remaining branch, forest and canonical tests,
performs arithmetic, insertion and node close, and writes the reply.
Prove its local event and size contracts. The existing verified graph
histogram driver still pays factorial search cost.

### Fresh verification

Use the installed pinned Lean 4.35.0 toolchain. From the repository
root choose a fresh absolute output path in private scratch. The
[serial driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh)
creates that directory. The second command consumes its serialized
Lean output and runs the independent Python comparison.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$toolchain" "$out"
python3 -B "$d/urm-group-audit.py" "$out/groups.jsonl"
python3 -B "$d/urm-separator-audit.py"
python3 -B "$d/urm-packet-histogram-audit.py"
python3 -B "$d/urm-signed-count-replay.py"
python3 -B "$d/urm-signed-join-tiny.py"
python3 -B "$d/urm-repair-log.py" --self-test
~~~

* The first combined replay detected duplicate generated equations
  for `Tree.link` and `Gate.need` in sibling imports. Generating each
  in its defining module resolved both. The replay guard remains in
  place. A fresh full run in `proof/` exited zero in 157.90 seconds
  with peak RSS 1,577,208 KiB under the 12 GiB lane cgroup.
  Every invocation used `-M24576 -j1 --trust=0`, including tests
  and replay.
* All **30** modules built from source over `Init`, without warnings.
  SHA-256 rechecks passed. No `sorry`, `sorryAx`, `admit`,
  `native_decide`, `axiom` or `unsafe` tokens in those sources.
  The log matched all **150** distinct `#print axioms` requests.
  The 20 new modules account for 100 queries and 1,544 declarations.
* Kernel replay passed for the bundle. Replay skips 32 generated
  unsafe or partial declarations. `Lean.collectAxioms` covered
  **all 2,191** declarations including those 32 and found only
  `propext`, `Classical.choice` and `Quot.sound`. The per-module
  declaration counts in replay and audit agree.
* Static checks found 1,493 dossier modules each scheduled once,
  2,100 local imports in order, 117 Python sources parseable and
  both shell drivers valid under `bash -n`. The synthetic parser
  self-test covered 5,848 queries, eight accepted examples and
  110 rejected examples. No predecessor Lean source changed.

### Executable checks

| Replay | Successful checks |
|---|---|
| Lean network | 4,100 directed cuts including a forced reverse cancellation, 320 fixed splits, 96 balanced searches against exhaustive deletion |
| Lean grouping | 256 subsets of tagged edge occurrences, including an empty shape, repeated endpoints and junctions |
| Lean trial operations | 147 address splits, 8,064 masked classifications, 1,323 dual fetches, 81 double passes with 2,646 reusable calls |
| Lean controller regression | 10,536 packets including truncation, 55 clocks, 50 word restoration clients, 476 grids, 54 synthetic job sequences |
| [Lean outputs in Python](research/reports/2026-11-29-general-urm-treewidth/urm-group-audit.py) | All 1,024 labelled five-vertex graphs and five sparse-label examples. 708 first successes at $k=1$, 321 at $k=2$. All bags validated and widths checked against elimination and independent measurement. All 1,029 signed packet replies matched literal enumeration, with 17 infeasible, 379 tied optima and 4,133 joins. |
| Python reference construction | All 32,768 six-vertex graphs, 512 nine-vertex split checks, 32 sparse graphs on 20 vertices, three malformed inputs and 394 signed packets |
| Other Python regressions | 137 histograms and 113 unrank queries, 32 signed optimum histograms and 62 optimum unrank queries, 120 two-child histograms and 3,913 admissible merges |

The first Python run over the Lean outputs was stopped during expensive
join enumeration. The revised replay indexes rows by their shared weak
order. When all levels are pinned on both sides only the identity merge
is possible. A separate comparison against exhaustive interleavings
passed on 2,360 activity-compatible rank pairs for bag sizes and rank
counts zero through three. The full replay then passed. The final
fresh build's graph inputs and serialized outputs matched the replay
files byte for byte. The histogram evaluation here uses Python.

### Paper and local evidence

Two Tectonic builds with `--only-cached --untrusted --keep-logs`,
`SOURCE_DATE_EPOCH=1798632000` and an empty fontconfig configuration
gave byte-identical 125-page PDFs. Checked for undefined references,
missing characters and box warnings. Verified page count and layout
text, strict `pypdf` parsing and decoding of all page streams, and
inspected the rendered additions on pages 41–43.

Local private evidence is under
`/home/derekblair/projects/math/math-formalize84-197.UMfKGcFB`.
SHA-256 digests follow.

~~~text
ba2769c24616eb9d49974a05b49125a04f331dabe70e637ebc60223c18df0403  proof/sources.sha256
e7ff2c484ea0c2ca7095f25b340598a53c84b74543e0d9751989ac2344fe37af  proof/checked.log
6aa7bc02c82487f844701accf1e1aff488c3a846eb46cd305443a9883146b2f3  proof/Replay.log
40e8ae5ca02d00bf299e7116b8f6b945cede86616757ac447918598fea44e756  proof/Audit.log
42f95dde9add60ed9184d4b2152486d13c0b8d8712d1c4c83dcd95667ed1f7ae  proof/Test.log
42614f92f31ca9bb95ee67b737a7b146308956973f3c8b110c55862d433b7769  proof/groups.jsonl
31e50f3b738365191d7fe3be900351ddd1b40325e059a56d3c02eff6dba5ba8e  proof.log
7ccb520f20d0f179cafe314b11550c7eee330b509b8346316a5e416f4c5164b2  group-opt.log
2f6ece5a3461316030b6c07afd68ec21e2461d3048d9e3f7e345abd33fb4ce43  sep.log
f3e8cdb9ebb916e03b5cd4486301dea7349ec32f7f7f42aaa5cdd9ba72646ca4  hist-opt.log
e514b95e9403e7c1250f2890bb767e280d46f7071e32619af3578aa4382bbdad  signed-opt.log
9ec45b5b56f08ee3aa09828f888678d49a1c4e2e2e94b2c3a97d534a999509cd  joins.log
3d1329c9022892f8bc31f06e6b7b240c1ad8a5fac4796ab3ad27b05bbd7f0a3a  compare.log
46a71f174e5d3f259ee1b6d70e249dbcd70b01a2819b8724c23db5b9b0e4df18  static.log
54ce118da133fc90a9574f94340e46862b18e16a37884b6745cd7a7f444f885a  preprints/general-urm-treewidth/paper.tex
85eba27f473557a109ab0f29061762ca92f8520e0b1e826612f818f72ebf3657  preprints/general-urm-treewidth/paper.pdf
~~~

## Nibbles math-formalize83-197

**PARTIAL.** The [paper, pp. 38–41](preprints/general-urm-treewidth/paper.pdf#page=38)
now gives a written graph-to-histogram algorithm with both bit time
and peak bits bounded by $2^{O((t+1)\log(t+2))}N^{O(1)}$ under the graph
packet promises. The [separator construction](research/reports/2026-11-29-general-urm-treewidth/SEPARATORS.md)
gets width at most $4(t+1)$ without a supplied width. The end-to-end
estimates and separator algorithm still need Lean proofs. The ten
new Lean modules were freshly checked. They cover the reader, trial
order and controller, conditional composition and three separator
lemmas. They build on `Init` independently of the earlier graph solver.

The clean worktree agreed with the fetched draft PR head
`d04f5aebc1a5ed23b730ad0c27c14752c27807cd`. Both builds were queued
there and at the documentation checkpoint `8c0e0368ba`. The PR
remained a mergeable draft. This receipt describes local checks.

### What changed

* `c26f8425d9` and `0184162ff4` prove the [framing bound](research/reports/2026-11-29-general-urm-treewidth/URMPostorderPacketTime.lean).
  For $m$ records of $\ell=2p+u+3$ bits each, the reader takes
  $2p+u+4m+5+3m\ell\le4N$ transitions. It preserves any $s$-bit
  suffix and uses at most $5N+s+7$ bits at every prefix. It leaves
  the payload as raw bits.
* `4dd0caa4e2`, `b7548e02c8` and `3dc77a7050` prove the [clock](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialClock.lean),
  [padded order](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialGrid.lean), [client accounting](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialService.lean)
  and [successive jobs](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTrialPass.lean).
  At $a=2J+H$, the $D2^a$ offers run in descending order per job.
  Direct insertion gives the right fold over the accepted suffix,
  including collisions. A rejected final offer still closes the job.
  The clock alone costs $D(5\cdot2^a-2)$ steps and $D+a+2$ bits.
* `a3cac551b6` restricts the semantic refinement in
  [Process.tables](research/reports/2026-11-29-general-urm-treewidth/URMPostorderPacketPass.lean) to scheduled updates.
  Given fitting operands, the initial decoding and that refinement,
  the result decodes to the abstract job recurrence. With setup
  costing $U$ steps and $M$ bits, at most $T+1$ steps per call
  including return, and client space allowance $P$ as in the
  [proof map](lean/docs/general-urm-treewidth.md), `Process.execute`
  bounds time by $4N+U+2+D(5\cdot2^a-2)+D2^aT$ and all prefixes
  by $2+\max\{5N+s+7,M,D+a+2+P\}$ bits. The bound includes the
  interior of each call.
* `8b09ea3130` gives the grouping algorithm and graph tests.
  `95e4516d8e` checks [centroid loads, whole-component splitting
  and the recursive visit bound](research/reports/2026-11-29-general-urm-treewidth/URMPostorderSeparator.lean).
  `90b3f511b4` adds the direct bit argument and PDF. `8c0e0368ba`
  updates the reports and catalogue.

**Open formal work.** Verify the graph separator search including
the residual flow algorithm. Implement setup from the raw fields
through the slot script and clocks. Implement and cost each offer,
including cut tests, canonicalization, arithmetic, insertion, node
close and reply. Prove that these concrete transitions and sizes
satisfy the contracts and refine the existing numbered solver.
The generic client can perform arbitrary work in a transition.
The earlier exact-width Lean driver still pays factorial search cost.

### Fresh Lean evidence

The lane cgroup limit was 12 GiB. The isolated serial run succeeded
with installed Lean 4.35.0 and `-M24576 -j1 --trust=0` on every
invocation, including the replay and tests. The recorded run exited
zero in 27.15 seconds with peak RSS 1,577,628 KiB. This is the
[check driver](research/reports/2026-11-29-general-urm-treewidth/urm-bit-pass-check.sh) from `a3cac551b6`.
From the worktree, set `out` to a new absolute directory in private
scratch and run the following commands.

~~~bash
d=research/reports/2026-11-29-general-urm-treewidth
toolchain="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
bash "$d/urm-bit-pass-check.sh" "$toolchain" "$out"
python3 -B "$d/urm-separator-audit.py"
python3 -B "$d/urm-packet-histogram-audit.py"
~~~

* All ten object files were built in a fresh directory. All ten
  source digests rechecked. The forbidden-marker scan found no
  `sorry`, `sorryAx`, `admit`, `native_decide`, `axiom` or `unsafe`
  tokens in these sources. The logs matched 46 `#print axioms`
  queries through `URMPostorderPacketPass` and four through
  `URMPostorderSeparator` with no warnings.
* Kernel replay over `Init` passed. Of 647 declarations, replay
  skips eight generated unsafe or partial declarations.
  `Lean.collectAxioms` covered **all 647**, including those eight.
  The union was `propext`, `Classical.choice` and `Quot.sound`.
* Executable Lean checks passed for 10,536 packet cases with prefix
  and truncation checks, 55 clocks, 50 two-step restoration clients,
  476 padded grids and 54 synthetic packet-to-table clients,
  including zero jobs. The clients test the interfaces.
* The full Mathlib dossier was not rebuilt. No predecessor Lean
  source changed. Static checks found all 1,473 dossier modules
  scheduled once with 2,074 local imports in order, parsed 116
  Python sources and checked both shell drivers with `bash -n`.
  The log parser self-test covered 5,748 synthetic queries, eight
  accepted cases and 110 rejected cases.

### Graph checks and paper

The [separator audit](research/reports/2026-11-29-general-urm-treewidth/urm-separator-audit.py) validated bags
and shape widths against exact elimination on all 32,768 labelled
six-vertex graphs. First success was at $k=1$ for 12,486 and $k=2$
for 20,282. For fixed terminals the separator decision agreed with
exhaustive deletion on those graphs at $k=1$ and on 512 seeded
nine-vertex graphs at $k=2$ (15,500 and 249 feasible respectively).
A further 32 sparse-label graphs on 20 vertices exercised guesses
one through four. Three malformed inputs were rejected.

The [packet audit](research/reports/2026-11-29-general-urm-treewidth/urm-packet-histogram-audit.py) compared
the signed forest tables on the constructed shapes with literal
matching enumeration, including the encoded reply and suffix.
All 394 packets passed, with 245 infeasible, 78 tied optima and
1,092 joins. This uses the Python table implementation. It does
not exercise a physical padded table bank or establish bit costs.

Two cached Tectonic runs with `--only-cached --untrusted --keep-logs`,
`SOURCE_DATE_EPOCH=1798632000` and an empty fontconfig configuration
produced byte-identical 123-page PDFs. The TeX log had no unresolved
references, missing characters or box warnings. Checked `pdfinfo`,
layout text, strict `pypdf` parsing and decoding of all page streams,
and rendered pages 38–41 for inspection.

Nibbles evidence directory for this run is
`/home/derekblair/projects/math/math-formalize83-197.c7Yp6duN`. The following SHA-256 values identify the local logs and
the committed paper files.

~~~text
38fa6cf72f01160ffaeea51c3c3358acbd52ddd5e61c9574214de50dffb71a86  final/sources.sha256
31d1628e5c4d8f3ff33ece07d2f7ff2545fa9f2f03d1719746dc5abc4f1c5163  final/checked.log
a31004e9602413fd98b8ce45adf47d9db0ef9dcf92fe01f2a799bef5610dd1da  final/Replay.log
cd457e1888d8c009f3f426273e4181073d0af042c3ad6e8103682e880bc2b14b  final/Audit.log
cb15dbfafaee4507c54bd6c32b51d13e9d0a3dc4ba0d3446d6aacbd79cfca833  final/Test.log
5b546f0a471303b4219462bcb9467aad242a8132ccc75ff4d5e4ca2dec0da9a1  final.log
63c38e90ba87e9f760bd59a20a7932ea4656a1c1c71c4516246fd4b5d1673555  static.log
2f6ece5a3461316030b6c07afd68ec21e2461d3048d9e3f7e345abd33fb4ce43  sep.log
f3e8cdb9ebb916e03b5cd4486301dea7349ec32f7f7f42aaa5cdd9ba72646ca4  hist.log
7a3debd2a8db77f73f68d70999483acc33ced65623a391aa501a4a0a61b4cfb1  paperC.log
d8b9c4653e0fc619f3dc22fbac6fa507b9f64d5aee47c6ffd7016122e4373fe6  paper.tex
c6f46b47bbcaba1c7b0503a0c6837c32200f3a6cd475ad64b1cfc87ed7ab16b0  paper.pdf
~~~

## Bakkie math-formalize82-197

**PARTIAL.** The new [graph-only theorem](research/reports/2026-11-29-general-urm-treewidth/URMPostorderTreewidth.lean)
connects the optimum and histogram to **ordinary treewidth**.
The search obtains that width exactly but takes factorially many
trials in the edge count. Full bit-time, global peak storage and
a decomposition algorithm in the claimed time remain open.

The clean linked worktree and fetched PR head agreed at
`a7178aeb2b560191d50051d218c72fc898a456bc`. Both Lean Action jobs
were queued there and on recheck at `c1b672a81`. The PR stayed in draft. All evidence here is local to
bakkie. The [proof map](lean/docs/general-urm-treewidth.md) and
[signed report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
give the dependency chain and cost units.

### Increment and limits

* `4f9dd0fd0`, `28c3157b3` and `3258073b1` checkpointed the
  binary grouping, join traversal and slot machine while replay
  was pending. `2b38b91ee` completed the bit-stack sweep and job
  simulation at minimum nice width. The leading job contains a
  tree and raw slot bits. For $b$ slots and $p$-bit names, a sweep
  takes $P=b(4p+6)$ instructions. Its stacks, registers and
  unconsumed code use at most $b(1+p)+p+6+3P$ bits at any prefix.
  [combined_space](research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttleJobs.lean)
  retains the serialized boundary state too. The exact peak job
  count is one plus the root rank.
* `5a8be7c6c` added the [ordinary bag model](research/reports/2026-11-29-general-urm-treewidth/URMPostorderBags.lean),
  the [fold](research/reports/2026-11-29-general-urm-treewidth/URMPostorderFold.lean)
  and the combined statement. Requiring coverage of all vertices,
  including isolates, gives the same minimum under the natural
  number convention at zero. At treewidth $t$ the selected nice
  decomposition has at most $1+5m+\max(m-1,0)(t+3)$ nodes for $m$
  edges. The fold preserves the first minimum, including ties.
  `00af35454` added the independent finite width check.
* `887f7dfb9` added the [sweep counter](research/reports/2026-11-29-general-urm-treewidth/URMPostorderShuttleTrace.lean)
  on serialized jobs. The observed count plus the sweeps left
  on the stack is invariant. The [storage estimate](research/reports/2026-11-29-general-urm-treewidth/URMPostorderRetained.lean)
  in `treewidth_peak` allows simultaneous retention of the graph
  and one comparison, the cache and active expander, a boundary
  state and active slot machine, plus the solver peak field.
  These fit $2B_t(I)+9I^3+15I^2+4N+3$ bits, independently of the
  number of comparisons. Temporary storage beyond these components
  remains open.
* The graph file promises and answer are unchanged. On $N$ bits
  the program needs no supplied tree or width. It preserves
  arbitrary suffixes and reports infeasibility or the attained
  maximum signed weight with the exact number of distinct
  uniquely restricted optima of each size.
* Put $I=(t+13)N$, $Q=m!2^m\operatorname{Cat}_{\max(m-1,0)}$
  and use the previous $B_t$. The checked sum is at most
  $22B_t(I)+50I^4+3I^2+3+3NQ+6N$. It includes repeated subtree
  visits, pin scans, boundary transfers, slot instructions, library
  expansion and the lengths of the three files at each comparison.
  The $3N$ simultaneous comparison allowance excludes generation
  frames and width evaluation. The sum mixes visits, trials,
  gates, bit instructions, transfers and selected storage. Further
  work includes parsing, control, program generation, trial
  evaluation, wire access and transient space. No uniform
  parameterized bit-time bound follows from this sum.

### Checks

The private evidence directory is
`~/projects/math/scratch/math-formalize82-197.m34DMSm8`. The build
used Lean 4.35.0 with the revisions in `lean/lake-manifest.json`.
Each Lean invocation used `-M49152`. The serial compiler command
was

```sh
"$T/bin/lean" -M49152 --trust=0 --root="$folder" -o "$dest" "$src"
```

`fresh.log` covers the build from an empty private output directory
through the 221 predecessor modules. Its recursive source digest
agrees with the previous receipt. The continuation checked the
new imports in the same directory with the private objects first
on `LEAN_PATH` and pinned package builds after them. Intermediate
logs include failed drafts. Repairs included structure layout,
Boolean equality, dependent decisions, name disambiguation,
the plan rank induction and the permutation fold. A failed attempt
earned no digest. The final check recomputed the SHA-256 of each
source followed by the ordered import digests, required nonempty
objects, and assembled successful module logs in `checked.log`.

`63bf06f0b` completed the Lean fixes, including the comparison
length induction and the rewrite at fixed vertex width.
`full.log` closes the chain through `URMPostorderTreewidth` with
recursive digest
`36c990688e996bbe7b4333b63bddc3f527ccaed4a3921570f38b882b87e797f9`. The
247 modules comprise 235 dossier and 12 canonical files. The 343
warnings were in the predecessor imports. The 26 new modules
compiled without warnings.

The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
passed both `--through URMPostorderTreewidth` and `--program`.
The source scan found no whole-word occurrences of `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom` in the build.
Kernel replay and the imported `Lean.collectAxioms` audit used
`-M49152 --trust=0`. The audit includes the declarations skipped
by replay. The only axiom dependencies were among `propext`,
`Classical.choice` and `Quot.sound`.

```text
PASS URMPostorderTreewidth Wed Dec 30 10:29:49 2026
PASS 247 Wed Dec 30 10:29:49 2026
Matched 1381 queries from 235 dossier modules through URMPostorderTreewidth. Check build exit and kernel replay separately.
Matched 35 required reports. Check build exit and kernel replay separately.
PASS 247 modules, 7768 declarations, 125 unsafe or partial skipped
PASS 7768 declarations across 247 local modules
```

The dossier's shell driver passed `bash -n`. Its full schedule
contains 1,463 modules and all 2,064 dossier imports occurred in
dependency order. All 114 Python sources parsed. The log checker
self-test covered 5,698 queries, eight accepted synthetic cases
and 110 rejected. These static checks do not extend the scope
of the Lean build.

### Executable checks and paper

The scratch Lean tests used `lean -M49152 --trust=0 --run` with
the same private objects.

* `Sweep.lean` passed 112,431 sweeps over all files and queries for
  zero through three slots and zero through three name bits. It
  checked every instruction prefix, the marks and resulting data
  for the three operations, and short input rejection for a
  nonempty table.
* [urm-shape-audit.py](research/reports/2026-11-29-general-urm-treewidth/urm-shape-audit.py)
  passed all 1,024 simple labelled graphs on five vertices. An
  edge-subset recurrence agreed with all-order vertex elimination
  minima (120 orders per graph) and the Catalan count. The numbers
  of graphs by width from zero through four were 1, 290, 622, 110
  and 1.
* I interrupted my first scratch `Graph.lean` after 18 minutes
  without output. It re-encoded entire socket lists at every
  prefix. Exit 130 supplies no evidence.
* `GraphFast.lean` compared socket fields directly and checked
  serialized pending jobs at every prefix. For all 57 graphs on
  four vertices with up to four edges, it compared the fold
  against the list minimum, checked widths against cycle detection,
  and tested the bounds on node count and source size. The selected
  width improved strictly on the file order in 19 cases. It also
  tried all 1,920 oriented binary groupings of a four-cycle. The
  sweep meter, remaining work, peak jobs, sockets, routing charges
  and routed payloads agreed. Full socket and command encodings
  were compared on all 57 selected trees and on 24 cycle groupings.
* `Traffic.lean` checked the graph and selected source readers with
  a four-bit suffix. It tested six cases, including the empty
  zero-name-bit input, a disconnected graph, a triangle, a path
  and a cycle. For a file of $L$ bits per candidate it found
  $(3Q-1)L$ bits across comparisons, with no initial incumbent.

```text
PASS 112431 sweeps, all tables and queries 0..3 slots and 0..3 name bits, every prefix and short input
PASS 57 graphs on four vertices, m ≤ 4, 19 strict improvements over file width, 31108 slot instructions
PASS 1920 cycle shapes, 2236416 slot instructions, shape suffix, all job prefixes, peak, metering, sockets, route fees and values, full encodings every 80th shape
PASS p=0, width=0, m=0, trials=1, traffic=4, suffixes
PASS p=1, width=1, m=1, trials=2, traffic=20, suffixes
PASS p=3, width=1, m=2, trials=8, traffic=391, suffixes
PASS p=3, width=2, m=3, trials=96, traffic=7462, suffixes
PASS p=3, width=1, m=4, trials=1920, traffic=201565, suffixes
PASS p=3, width=2, m=4, trials=1920, traffic=201565, suffixes
```

These executable checks stop before materializing the fully padded
positive-slot libraries. They remain impractical. The earlier
zero-slot execution is recorded below.

`c1b672a81` updated the paper, proof map, catalogue and READMEs.
Cached Tectonic with `-C --keep-logs` rebuilt [the paper](preprints/general-urm-treewidth/paper.pdf)
from [the TeX](preprints/general-urm-treewidth/paper.tex) in a private
output directory. The tracked PDF matches that output. `pdfinfo`
reported 119 pages and `qpdf --check` passed. The TeX log had no
missing glyphs, undefined references or box warnings. Fontconfig
printed host warnings. Text extraction and page renders were checked
around the new results on pages 35–37.

SHA-256 values for the final evidence follow.

```text
17d43c30579bb28cac0c8805729a666459a1ddfcbeb190eed328cdcdfd498f40  checked.log
40627d36c9b2e708c9629a7b0a7205b1ea1512e5b93656bbfb1debb98180112c  Replay.log
276b07a4ee1d8a858759bf7be4d0cc34363e7ec8c8e2d694782066b13e969412  Audit.log
5f47f4d84acc8b813cdd8e274b41083ff54689381f9784396dbe15b8f6b59067  Sweep.log
3e69a3fce2eab7088e09cfefb553ce69f354672a45cb8193a10f5b97418f7092  GraphFast.log
524f9a95aa0e83aaba202124c3dbd18980bd70494f0d69f7c0e097a6c0cf26b1  Traffic.log
378ef5b0a84a02fa3b2fcd451e0d94f160a7cc30ce01c30b425cbdaa115a914c  shape-audit.log
05db24c2aef62625610bf837a926900dcb1ac6165cdbb730f63b7b93a7cf0ca0  paper.tex
69c833b267172728d46f01296b23c7d3ce92b564bd705701a872c01dfc8f0c5b  paper.pdf
```

## Bakkie math-formalize81-197

**PARTIAL.** The [graph driver](research/reports/2026-11-29-general-urm-treewidth/URMPostorderCarry.lean)
now has a checked theorem about uniquely restricted matchings and
their counts by size. The graph file supplies no decomposition. The
width in its bound is determined by edge order. The full complexity
claim in terms of treewidth remains open.

The linked worktree started clean at the fetched PR head
`16de1173d55102b8c5359b71d9c3fd889521fc82`. Both Lean Action jobs
were queued there and on recheck at `7c28e2d3e`. These are local
bakkie checks. The PR stayed in draft.

### Scope and checkpoints

* `5608813fd` checkpointed the unit templates and support lemmas
  during the fresh build. `a12371269` established the edge-order
  characterization of join-free width, a separate width-one argument
  and the compact file construction.
* `32514b607` added packets, endpoint scans and a two-tape bit
  expander. `f362cf6ff` added the address cache and integrated
  graph driver. The [packet encoder](research/reports/2026-11-29-general-urm-treewidth/URMPostorderPacket.lean)
  accepts any enumeration of the graph edges without repetitions,
  oriented either way. With $p$-bit vertices and $|w_e|\le2^B$ the
  score parameter is $u=\mathrm{Nat.log}\ 2\ m+1+B$.
* `36f269529` completed the terminal-cut comparison in both
  directions. [solve_optimal](research/reports/2026-11-29-general-urm-treewidth/URMCutOptimum.lean)
  applies to any supplied valid nice decomposition, signed integer
  weights and requirements contained in the graph. Absence is
  equivalent to infeasibility. Otherwise a uniquely restricted
  matching satisfying both masks attains the maximum. This argument
  works independently of the signed coefficients.
* `236ce3355` completed the labelled comparison. The
  [root permutation](research/reports/2026-11-29-general-urm-treewidth/URMLevelSolver.lean)
  preserves the number of levels and accounts for repeated profile
  positions. It gives balance at every score. With integer polynomial
  coefficients, [cold_histogram and graph_histogram](research/reports/2026-11-29-general-urm-treewidth/URMPostorderHistogram.lean)
  count **distinct** optimum matchings of each size. Some bin is
  strictly positive whenever the answer is present. Intermediate
  states may still have zero signed mass.
* `b8d09af6d` proved the finite slot table produces the same socket
  tape. `7c28e2d3e7a8f11cc6859881995ade2fed1b2b70` is the checked
  Lean head. Its `Pins.driver_histogram` uses that traversal and
  includes the extra slot and socket reserve. `7a9c25df4` updated
  the [proof map](lean/docs/general-urm-treewidth.md), reports,
  catalogue and paper.

### What the bound covers

Given correct graph records, sufficient signed width and graph-edge
requirements, the driver reads a prefix, constructs a path with
$1+m+2v$ nodes for $m$ edges and $v$ incident vertices, generates
the library and commands and runs the program. The reader and
reply decoder preserve arbitrary suffixes. Validity is a promise.
The theorem makes no claim that the parser validates the graph.

For $N$ input bits, file-order width $t'$ and
$B_t(I)=167\cdot2^{40(2J+H+4)} I^{40}$ at $b=t+1$, the combined
charges are at most $22B_{t'}(40N^2)+338N^3$. They include the earlier
trial, visit, gate, transfer and storage charges, the graph file and
scan gates, $2^J J$ bits of cached addresses, expansion and reversal,
and at most $188N^3$ bits for two slot tables and the accumulated
socket tape. For program length $Y$ the [expander](research/reports/2026-11-29-general-urm-treewidth/URMPostorderWiden.lean)
takes at most $2Y$ instructions and uses at most $16Y+3$ bits after
any prefix, counting the remaining code, both tapes and registers.

**Open.** The file order need not have width controlled by treewidth.
Construction with that guarantee in the target time remains open.
The mixed charges leave out the bit cost of generating and evaluating
individual trials, parsing, slot operations, wiring and control,
and some transient construction space. Full bit-time and global
peak storage from graph input remain unproved. The separate
`URMCutSource`, `URMLevelIndex`, incidence and circuit drafts are
outside this check.

### Build, replay and audit

Lean 4.35.0 (commit `eb6cafb7290e`) ran with `-M49152` on every
invocation. A fresh serial build started in an empty private output
tree. The driver checked cached package revisions against
[the manifest](lean/lake-manifest.json) and placed the private
output first on `LEAN_PATH`, followed by the cached package builds.
It compiled each needed local source with

```sh
"$T/bin/lean" -M49152 --trust=0 --root="$folder" -o "$dest" "$src"
```

`fresh.log` covers the initial chain. The continuation logs and
`probe*.log` record local repairs, including elaboration of rank
transports, equality instances and finite sums in the cut and
labelled-order proofs. The serial probe could continue independent
imports after an error. Only a successful compiler exit with unchanged
source earned a marker. Each marker is the SHA-256 of the source
bytes followed by the recursive hex digests of the local imports in
source order. `full.log` finishes the chain through `URMPostorderCarry`
with digest
`00fee2b704cf9ed4d2846406e07e6db09456733b21bfc4921b2c04f1cfbf0b24`.

A second pass verified all markers, nonempty objects and individual
logs against the checkout. The final blocks in `checked.log` cover
209 dossier and 12 canonical modules, with 343 warnings and no
errors. A whole-word source scan found zero `sorry`, `sorryAx`,
`admit`, `native_decide` and `axiom`. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
passed `--program` and `--through URMPostorderCarry`. Kernel replay
and the imported `Lean.collectAxioms` audit both exited 0 with
`-M49152 --trust=0`. The latter included the 84 declarations skipped
by kernel replay. Every dependency set was contained in
`{propext, Classical.choice, Quot.sound}`.

```text
PASS URMPostorderCarry Wed Dec 30 05:34:39 2026
PASS 221 Wed Dec 30 05:34:39 2026
Matched 1184 queries from 209 dossier modules through URMPostorderCarry. Check build exit and kernel replay separately.
Matched 35 required reports. Check build exit and kernel replay separately.
PASS 221 modules, 6489 declarations, 84 unsafe or partial skipped
PASS 6489 declarations across 221 local modules
```

`bash -n` passed on the dossier driver. Static checks verified all
1,437 scheduled modules, 2,027 local imports in order and syntax
of 113 Python files. The checker self-test found 5,501 queries,
accepted eight synthetic cases and rejected 110. The entire dossier
was not compiled. The claim is limited to the imports above.

### Executable checks and paper

Scratch tests used `lean -M49152 --trust=0 --run` with the same objects.

* `Smoke.lean` passed 90 expander cells, including zero widths,
  padding, both signs and both selection flags. A 76-bit cycle
  packet preserved the suffix, rejected all 76 strict truncations
  and produced width two, 13 nodes and 2,400 endpoint gates.
  Two orders of a four-edge path gave widths one and two.
* `Slots.lean` compared the original plan to the inverse slot
  traversal on all 384 orders and orientations of the four-cycle,
  plus empty and disconnected inputs. The payload lengths, socket
  encodings, routing charges and command bits agreed.
* `Expand.lean` ran all 2,174,988 instructions of the zero-slot
  expansion on a vacant 331,788-bit input. All 2,101,260 output
  bits and the suffix agreed. All 64 cached addresses round-tripped.
  `Stripes.lean` compared the 64 antidiagonal address pairs in
  each of the three banks to the original encoder, including the
  trial counts and expanded bits.
* The first combined scratch check, `Zero.lean`, produced no output.
  I interrupted just that test after 18 minutes once the two separate
  checks below had passed. Its exit 130 supplies no evidence.
  `Header.lean` compared the expanded cache-based header against
  the original factory with a direct list traversal. All 2,101,260
  bits agreed. `Loaded.lean` generated the cache and banks, expanded
  the input, appended a leaf command, loaded the 2,101,266-bit
  program and preserved a two-bit suffix. The first wrapper returned
  143 despite printing the expected result. The rerun exited 0
  (`Loaded2.status`) with the following output.

```text
Start 0 slots
Cache and banks 49281 trials
Input 331788
Header 2101260, program 2101266
PASS 14727270 gates, 924 transfers, 15426783 peak, score 0, bins 1, 0, 0
```

The full-library executable tests were at zero slots, below the
scheduled range $b=t+1$. Positive-slot full libraries remain
impractical to materialize. At one slot there are already $2^{136}$
address pairs per bank. The Lean proofs cover positive slots.

Cached Tectonic rebuilt the [paper](preprints/general-urm-treewidth/paper.pdf)
from [TeX](preprints/general-urm-treewidth/paper.tex) offline.
The 117-page PDF passed `qpdf --check`. The TeX log had no unresolved
references, missing characters or box warnings. The host emitted
Fontconfig warnings. Text extraction located the graph extension
on pages 33–35 and page 35 was rendered and inspected.

The private bakkie evidence directory is
`~/projects/math/scratch/math-formalize81-197.RkMxufBf`. Selected
SHA-256 values follow.

| File | SHA-256 |
|---|---|
| `checked.log` | `8f5aef2dd1ae9b6447cd386202041ef72625c897f1d6a3a3b0ba4efe4f444869` |
| `Replay.log` | `92d184c0450732e63cba57577f9edc2c43b1b0e8fc0b4de294d400ba3a249c35` |
| `Audit.log` | `59f0a4311bc76df2ad3992c2765180ca69b264463ea4169064c2977547470271` |
| `Smoke.log` | `8163c91f06274b03e892d0265b76ad01b4cd038165114f5835422730dcedf567` |
| `Slots.log` | `5ddd0dc924bb69895e2ef956c871ce2ce86e00bea0ef1e6b20127fea0dfe217a` |
| `Expand.log` | `2b17b9ab065bbbb8412b880fa5bc81f12ee4abf2157401b6232b6aacb6cbada7` |
| `Stripes.log` | `8f306601aa0793f91b9cca0a84ff7f12226aa62eb388f99133ca88e789b42ed6` |
| `Header.log` | `357e5e6eff1e0d4b1e2eecc508244edbff8c308401822ac1e33730fa853b337e` |
| `Loaded2.log` | `c4c972a5f8e2f0a7f0f19a4afe54603404b49ee4accbd3a74de68bfca0e85235` |
| `paper.tex` | `730b3982d2216b9faa967b66dc651952e299981dff77e6de202a6058bfef436e` |
| `paper.pdf` | `27c9ca69666cb2cad10453d9b5b1d50160b3e13f8a6beabd60c659aca92c2d12` |

## Bakkie math-formalize80-197

**PARTIAL.** The checked endpoint is
[generated_solver](research/reports/2026-11-29-general-urm-treewidth/URMPostorderGenerate.lean)
at `d4eb95c4c28b2cea68154f4b12123df08c2a78db`. On 30 December the clean linked worktree
and fetched PR branch started together at
`7568234c8c9aca8d66234750938072279592f917`. Both Lean Action CI
runs there were queued at the start and on recheck. Both runs were
also queued at `4f17ca207` and `d4eb95c4c`. The evidence here is local to bakkie.

### What is now constructed

* `20c423845` was an early checkpoint during the fresh build.
  `08a765f2b` corrected the dependent inverse proof and supplied
  integer seeds for the polynomial templates. Mixed-radix addressing
  and cut tests implement the address book.
* `52784fab1` and `2e679efdb` produced the postorder plan, built
  the banks, routed both edge orientations and checked `solve_all`.
  At the empty root every surviving history has the initial key.
* `42898efeb` and `955e1b90c` serialized the input and program,
  bounded the factory search domains and composed the counters
  with the evaluator. `ad727d3c5` and `6534b092b` identified
  the reply over all surviving histories and generated a source
  with exactly one record per introduced edge.
* `d4eb95c4c` changed the vector reader to match each index directly
  and proved `prepend_split`. The wire format and suffix law stayed
  the same. The [proof map](lean/docs/general-urm-treewidth.md)
  covers the construction, including 18 new Lean modules.

For a supplied valid nice decomposition on $p$-bit vertex names take
$b=t+1$ slots, $D$ nodes, $m$ edges and weights of magnitude at most
$2^B$. The generator chooses $u=\operatorname{Nat.log}(2,m)+1+B$.
[The entry point](research/reports/2026-11-29-general-urm-treewidth/URMPostorderCold.lean)
takes bits alone. It reads the graph records and decomposition,
builds the library and commands, reads back the serialized program
and writes a reply. Both readers preserve arbitrary suffixes.
[uniform_solver](research/reports/2026-11-29-general-urm-treewidth/URMPostorderUniform.lean)
also applies to arbitrary record order and agreeing duplicates under
the coverage, validity and width promises.

The answer agrees with `Program.solve`. Absence means exactly that
no numbered history survives. A present answer gives the maximum
and each signed coefficient summed at that score, even when the
mass vanishes. If the required edges belong to the graph then a
matching respecting both masks attains the score.

For $I$ source bits, state width $J$ and branch width $H$, the
[combined bound](research/reports/2026-11-29-general-urm-treewidth/URMPostorderCharges.lean)
is $167\cdot 2^{40(2J+H+4)}I^{40}$. This adds predicate trials,
plan visits, annotated gates, transfer units and selected peak bits.
There are at most $31(2^{2J+H})^7$ factory trials and exactly $D$
plan visits. The peak includes the source, three program images,
routing gate outputs, reply and evaluator workspace.
[Signed counting](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
gives the individual terms.

**Open.** These counters give no bit cost for an individual trial,
enumeration, parsing, slot assignment or implementing wiring.
Transient construction storage, including the decoded key cache
and planning stack, falls outside the peak. Obtaining a suitable
decomposition, full bit-time and global peak storage from graph
input, unique restriction and equality with graph counts remain
open in this verified scope.

### Local verification

The fresh serial build started with an empty private output directory
on Lean 4.35.0. Every Lean invocation used `-M49152`. Compilation,
replay and the imported axiom audit also used `--trust=0`.
The cached package revisions matched [the manifest](lean/lake-manifest.json),
including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The private output came first in `LEAN_PATH` followed by those
package builds. The compiler command for each local file was

```sh
"$T/bin/lean" -M49152 --trust=0 --root="$folder" -o "$dest" "$src"
```

`program.log` records the first 92 modules through `URMPostorderAdvice`.
`inc1.log` through `inc30.log` continued the same build. The driver
checked each source again after compilation and reused an object
only if its marker matched the SHA-256 of the source followed by
the recursive digests of its local imports in order. Early proof
errors were corrected, including the activity projection in
`URMActivity`. After the vector change two processes exited 143,
during `URMPostorderSource` and `URMPostorderUniform` respectively.
Each incomplete step lacked a current marker and was rebuilt on
resumption along with its remaining dependents.
The final target exited 0 with recursive digest
`cb7a8a631e3e72860f9669c6f8628d1ecd214b11a8855d9b44ca738c5532cd1a`.

`checked.log` contains the successful final blocks and identifies
their source logs. The 113 local modules (102 dossier, 11 canonical)
all had matching objects and source hashes, with 62 inherited
warnings and no errors. A whole-word scan found no `sorry`, `sorryAx`,
`admit`, `native_decide` or `axiom`. The
[log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
matched all 35 required reports with `--program` and all 617 printed
queries with `--through URMPostorderGenerate`. Kernel replay exited
0, skipping 56 unsafe or partial declarations. A separate imported
`Lean.collectAxioms` check included those declarations and exited 0.
All 4,085 declarations depended only on subsets of `propext`,
`Classical.choice` and `Quot.sound`. Excerpts follow.

```text
'URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.generated_solver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
PASS URMPostorderGenerate 113 Wed Dec 30 03:55:37 2026
Matched 617 queries from 102 dossier modules through URMPostorderGenerate. Check build exit and kernel replay separately.
PASS 113 modules, 4085 constants including 56 unsafe/partial skipped
PASS 4085 declarations across 113 local modules
```

`bash -n` passed on the dossier driver. Static checks covered its
1,420 modules and 2,001 local imports in order, plus syntax of 111
Python entries. The log checker self-test counted 5,385 queries
and accepted 8 synthetic cases while rejecting 110. The full
dossier driver was not run. Only the 113 modules above are claimed.

### Executable checks and paper

The first combined scratch test was interrupted after four minutes
without output. A separate zero-slot run produced no verdict. Smaller
probes isolated slow reply decoding, including a timeout after
encoding 443 bits. After the direct index change, `After.lean` passed
under `lean -M49152 --trust=0 --run`. It checked all 511 words of
widths zero through eight with a suffix, a 99-bit source and every
strict truncation, a right-first join, a reversed edge of weight
$-7$ and an unrelated record. The ten commands used 730 routing
gates. Other checks covered candidate inversion, a cut and a loop,
a 69-bit generated source, leaf stripes, and present and absent
replies at zero and one slot (51 and 443 bits).

`BootZero.lean` then built every bank at zero slots and serialized,
loaded and ran the one-command leaf program with a suffix. It passed
on 2,101,266 program bits and 49,281 factory trials. The evaluator
reported 14,727,270 annotated gates, 924 transfer units and
15,426,783 local peak bits. The score was zero with constant
coefficient one and zero higher coefficients. This exercises
`factory` through `boot` below the scheduled range $b=t+1$.
No positive-slot padded library was materialized in these tests.
Even one slot gives $J=68$ and $2^{136}$ address pairs per bank.
The general correctness result comes from the proofs.

`4f17ca207` updated the [paper](preprints/general-urm-treewidth/paper.pdf),
reports, READMEs, proof map and catalogue. Cached Tectonic rebuilt the
[TeX source](preprints/general-urm-treewidth/paper.tex) offline.
The 115-page PDF passed `qpdf --check`. The host emitted Fontconfig
warnings. The TeX log had no unresolved references, missing characters
or box warnings. Rendered pages 32–34 and 115 were inspected.

The private bakkie directory is
`~/projects/math/scratch/math-formalize80-197.hE3ZFWxN`.
The SHA-256 values below identify the local evidence and the two
paper files.

| File | SHA-256 |
|---|---|
| `program.log` | `93641d1768dca639eb100912cc491d7bcd849897f800a74360596f9e25b514ca` |
| `inc30.log` | `22b9fe0daa9754773b06945b025f6affb047f6537bbf7949934bc0328dbe7a2c` |
| `checked.log` | `e17e417825c6fc257f7680f38e3c2c969060ca03c23728c71afacf6d40502c87` |
| `generate.audit` | `e6c88b534bfd08fc91f68c3a0c02a3f1d89c7c4ba037a3d0b6707441f0e2deb4` |
| `replay.log` | `59859411258859c72a9426832e99507f8222e03c91459343047552ae7e00c4d4` |
| `imports.log` | `09dcb9eb9e7807d7e406b41fc76c3540539b4578c00e7456b5a22ab24c80ecc7` |
| `After.log` | `65435dbb9339f6fcaf9158cd10302158942e906740c75345a8712663764fc586` |
| `BootZero.log` | `6b6889e286a995db0645a7dc2643b81a0185ec02250d4cf18617de45aca2a589` |
| `driver.log` | `ad0c8f157a96643d63121dd36203545724bd171ae8051c55d3d1b419501d61c7` |
| `paper.tex` | `3352183ce38042b98419f4a52fdf258f63cb2cdd641ef726dc014d6c3b7777b7` |
| `paper.pdf` | `1f4b0f384c34a67ca2652155d310585e35bd32b47d3e9cf5dc077a781dbdae10` |

## Bakkie math-formalize79-197

**PARTIAL. Verified through [scheduled_budget](research/reports/2026-11-29-general-urm-treewidth/URMPostorderAdvice.lean)
at `fd9d715969a2f3ca3771b987bf8b32d08e6a2b4e`.** On 30 December
2026 the clean worktree, fetched PR branch and GitHub head agreed
at `1299f6e2845799929325298cdb05f715aa40b0f4`. Both Lean Action CI
runs on that revision were queued at the start and at the subsequent
check after `349f9b00a`. The evidence below is local to bakkie.

### Scope of the new bound

* `5bf86c531` and `4ff894fb3` introduced word arithmetic, signed
  decoding, truncated polynomial products, competition and padded
  branch banks with a charge for selecting both halves at each
  address bit.
* `b5c49cd15` and `6c98055b7` proved the postorder evaluation
  through the final probe. Vacancies, empty tables, full suffix
  hits, right-first joins and cancellation at the optimum are
  covered. A present zero polynomial remains distinguishable
  from absence.
* `36b1893c2`, `fdca851b2` and `fd9d71596` shared a fixed library
  and root address across the specified dimensions, charged for
  dispatch and bounded the total. The [proof map](lean/docs/general-urm-treewidth.md)
  gives the chain of 16 new modules and the
  [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
  gives the individual gate and space allowances.

For a supplied valid nice decomposition take $b=t+1$ slots, $D$
nodes, $m$ introduced edges and weights of magnitude at most $2^B$.
Set $u=\operatorname{Nat.log}(2,m)+1+B$ and let $J,H$ denote the
state and branch widths. For all masks and such weights, running
the library on the scheduled commands agrees with `Program.solve`
on absence, optimum score and all signed coefficients. The cost
includes $2DT+4DF$ transfer units for $T$-bit commands and $F$-bit
frames. Annotated Boolean gates plus transfers plus peak resident
bits are at most $2^{40(2J+H+4)}(D+u+2)^{40}$. The space allowance
includes the entire library, root address, commands, operand stack,
current bank, raw array, output frame, gate outputs and probe.
This is a separate evaluation from the three-file replay below.

**Open.** The library uses a key assignment obtained by finite choice.
The model counts annotated operations with fixed routing and free
constants, wiring and fanout. The arities and join order are invariant
under changes of weights and masks on one decomposition. Constructing
the library and commands uniformly, obtaining the decomposition and
implementing the wiring on a bit machine remain outside the bound.
Full solver bit-time and global peak storage from graph input remain
open. The verified readout concerns accepting numbered histories.
The graph counting and unique restriction arguments remain outside
this build.

### Build and kernel evidence

The serial build used a fresh, initially empty private output directory
and Lean 4.35.0 with `-M49152 --trust=0`. Each cached package revision
matched the [manifest](lean/lake-manifest.json), including Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The direct compiler
invocation for each local module had the following form, with the
private output first in `LEAN_PATH` and the package builds after it.

```sh
"$T/bin/lean" -M49152 --trust=0 --root="$folder" -o "$dest" "$src"
```

`program.log` covers the first 76 modules through `URMPostorderFiles`.
The same build continued in `inc1.log` through `inc29.log`. A module
was reused only with its object and the matching SHA-256 digest of
its source bytes followed by the recursive digests of its local
imports in source order. The driver checked for source changes after
compilation. Early attempts exposed errors in the new proofs,
including the pending presence flag during insertion and the instance
for enumerating Boolean fields. Failed steps were corrected and
rebuilt. The final target exited 0. Its recursive source digest was
`7a945f2c1e7e462029323e5576c57bc31c7b499ba49d4812ef731bc1ebaea1a1`.

`checked.log` collects the successful blocks for the final digests,
with the originating logs named. All **92 local modules** (81 dossier
and 11 canonical) had matching sources and objects. There were 62
inherited warnings and no errors in those blocks. The whole-word
scan of these sources found no `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom`. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
matched 35 queries with `--program` and 489 with
`--through URMPostorderAdvice`. Independent kernel replay and a
separate imported `Lean.collectAxioms` audit both exited 0. Replay
skips 46 unsafe or partial declarations. The audit included those
46 and found only subsets of `propext`, `Classical.choice` and
`Quot.sound` across all 3,365 declarations. Excerpts follow.

```text
'URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.scheduled_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
PASS URMPostorderAdvice 92 Wed Dec 30 02:22:44 2026
Matched 489 queries from 81 dossier modules through URMPostorderAdvice. Check build exit and kernel replay separately.
PASS 92 modules, 3365 constants including 46 unsafe/partial skipped
PASS 3365 declarations across 92 local modules
```

The private bakkie scratch directory is
`~/projects/math/scratch/math-formalize79-197.SpDMxAye`.
The logs there have the following SHA-256 values.

| File | SHA-256 |
|---|---|
| `checked.log` | `c0946251683a7e9ec13272833894281d48c398b764d006c6a72f53bcf825c053` |
| `kernel.log` | `58e38e5e6f774592cd3eac0eca76522db7c9dcc99746e4e19ac305c2233c34aa` |
| `imported.log` | `9860d3e292235e72805bd68453f90a27012e2da57d93e11bb20ad0aae420a59e` |
| `dispatch.audit` | `c27d2230a19423519b805c0ea9983bab8897c17764891d7e9d8f7df970cfc194` |

### Finite checks and paper

The independent [Python audit](research/reports/2026-11-29-general-urm-treewidth/urm-postorder-bank-audit.py)
passed on 21,844 word pairs through seven bits and 803 synthetic
plans with 4,406 nodes. The 48,492 raw positions included 41,335
vacancies. The audit exercised 73,395 modular products, 145,476
insertion cells, 207 right-first joins and 3,212 probes. Of the
probes, 2,546 were absent and 34 returned a present zero polynomial.
It also checked 23 template selections and 4,064 weight replacements.

The driver passed `bash -n` and static coverage checks for 1,402
dossier modules, 1,975 local imports and 111 Python entries. The
log checker self-test accepted 8 synthetic cases and rejected 110.
The full dossier driver was not run. Lean verification here extends
only to the 92 modules above.

`349f9b00a` updated the reports, catalogue, proof map and
[paper](preprints/general-urm-treewidth/paper.pdf). Tectonic rebuilt
the [source](preprints/general-urm-treewidth/paper.tex) offline.
The 114-page PDF passed `qpdf --check`. The log had no missing
characters, unresolved references or box warnings. Rendered pages
30–32 and 114 were inspected. SHA-256 values follow.

| File | SHA-256 |
|---|---|
| `paper.tex` | `791d62f0b05fcd1a1bad0c0a97ac900837bf321e2939d939a4054a2ceec20143` |
| `paper.pdf` | `414ff4650774cbb5061a93858c5ea2b0fdc050245f45969b674974dc00a3c04d` |

## Bakkie resume of math-formalize78-197

**PARTIAL. The four Program dependencies are clear.** On 30 December
2026 the fetched PR branch and clean worktree agreed at
`c1b1b1583aa9fe46c5aa34a49ab2c7fbd120a088`. This section supersedes
the pending verification requests in the historical handoff below.

### Program build

The preserved `verify-20261228a` log from `ab15343643e6` shows
that `URMProgram.lean:62` could not synthesize `Std.Total` at
the sort of attached function-valued codes. The proof at line 77
then failed to match the resulting enumeration. The explicit
list comparison and the separation of history readout were already
in the resumed source. No additional change to those declarations
was necessary.

A new private output directory held the entire local dependency
set, built serially with Lean 4.35.0, `-M49152 --trust=0`,
and cached packages checked against every revision in the
[manifest](lean/lake-manifest.json), including Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
The build through [URMReachable](research/reports/2026-11-29-general-urm-treewidth/URMReachable.lean)
exited 0. The local and imported checks both passed.
The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
matched 35 reports with `--program` and 261 from 40 modules with
`--through URMReachable`. It rejected the historical log at line 62.
The plain build log `program.log` has SHA-256
`7f79ebd4ed2f643c638436ac43caccb93f4b2311889622fbf270df007a0cb925`.

```text
'URMForestLift.Reduction.Summary.Bits.Program.enumerate' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMForestLift.Reduction.Summary.Bits.Program.enumeration' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMForestLift.Reduction.Summary.Bits.Program.solve' depends on axioms: [propext, Classical.choice, Quot.sound]
'URMForestLift.Reduction.Summary.Bits.Program.solve_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
URMProgram imported dependency checks passed
PASS URMReachable 40 Wed Dec 30 00:52:07 2026
```

The independent integer audit again passed 3,212 filtered lists on
803 layouts and 149,058 probes on 74,529 synthetic plans. It counted
17,760 present answers with zero signed mass at the attained maximum.
The comparison is with accepting histories. Translating histories
to graph counts and bounding the whole machine remain separate.

### Postorder evaluation and collection

**Verified through [URMPostorderFiles](research/reports/2026-11-29-general-urm-treewidth/URMPostorderFiles.lean)
at `d5dd4d1406335c7d6570a349546d8b33f174a99c`.** This includes the
four declarations above. The wider formalization remains **PARTIAL**.

* The fresh build exposed additional proof failures. `e9fd9c2f3`
  counted the pin domains using explicit finite sums in `URMSize`
  and reused those lemmas in `URMVisits`. `8cc5ee813` closed the
  join case of `schedule_edges` by reduction after summing the
  disjoint edge sets. `856aa9fd2` specialized enumeration length
  to the dependent introduction list in `URMHistorySize`.
* The new [postorder proofs](lean/docs/general-urm-treewidth.md)
  in `c1df7c613`, `8c188f8e3` and `d08ed48d6` establish the
  minimum number of whole frames for depth-first orders that
  compute each child once, restore the logical join order and
  recover the ordinary table. The scheduled run charges exactly
  $4DF$ units on the completed stack through the root read.
* `d7e946807` and `d5dd4d140` add the raw file and a reusable
  accumulator frame. On a supplied valid nice decomposition
  with $D$ nodes and the stated weight bound, let $A$ bound raw
  rows per node, $P$ be the row width and $F$ the table width.
  The three files use at most $AP+(2+\lfloor\log_2D\rfloor)F$
  cells together and $4D(AP+(A+2)F)$ transfer units. The model
  charges two units per bit moved. It needs no initialization of
  unused capacity. The proof covers zero emissions, an empty
  table, signed cancellation and a zero total edge weight.

`solve_matching` also passed. Under its input hypotheses a present
answer is attained by a matching with the prescribed masks.
The full comparison with graph counts is outside this build.
The packing maps come from finite cardinality and inversion on
valid frames. The bounds exclude their implementation costs,
script generation, local computations and storage for decoded
values. This evaluation order is separate from the fixed-order
producer. Full solver bit-time and global peak storage remain open.

### Build evidence and scope

On bakkie the serial build continued in the same initially empty
output directory. For each local source the driver included the
recursive digests of its direct local imports, in source order,
in a SHA-256 digest. It recorded a successful result only after
exit 0 and a check that the source had stayed unchanged. Failed
or changed modules were retried before continuing. Two attempts
ended with status 143 while processing `URMSchedule` and the
canonical `DP`. Neither interruption supplied a successful result
for the interrupted module.

The final target exited 0 with **76 local modules** (65 dossier
and 11 canonical). The recursive source digest was
`fcc70688d97aea0b407e8ed314abc3f63fd53a04c2ccdfc593ccd8f5813d687c`.
Each source and dependency digest matched the committed version.
All 76 sources passed the whole-word scan for `sorry`, `sorryAx`,
`admit`, `native_decide` and `axiom`. The final log contains 62
warnings, including deprecations and linter suggestions, and no
errors. The following are excerpts from the successful logs.

```text
'URMForestLift.Reduction.Summary.Bits.Program.Post.scheduled_files' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
PASS URMPostorderFiles 76 Wed Dec 30 01:18:32 2026
Matched 415 queries from 65 dossier modules through URMPostorderFiles. Check build exit and kernel replay separately.
PASS 76 modules, 2809 constants including 35 unsafe/partial skipped
PASS 2809 declarations across 76 local modules
```

Both independent Lean checks exited 0. The first used
`Lean.Kernel.Environment.replay` on the local objects in dependency
order over the imported Mathlib and Lean utilities. The kernel
replay API skips unsafe and partial constants. The second imported
the final target and ran `Lean.collectAxioms` on every declaration
from the 76 modules, including the skipped constants. All results
were subsets of `propext`, `Classical.choice` and `Quot.sound`.

Every compilation and audit used `-M49152 --trust=0`. During
replay setup, Lean's `findSysroot` made a separate
`lean --print-prefix` query without the memory flag. It returned
the 4.37.1 library path and the helper stopped on an incompatible
header before replaying any object. The successful helper read
the explicit 4.35.0 sysroot. The auxiliary import checker needed
explicit natural-number counter types before it ran.

Local evidence is in
`/home/derekblair/projects/math/scratch/math-formalize78-197.iVCL1WyQ`
on bakkie. `program.log` and `inc1.log` through `inc10.log` retain
the attempts. `checked.log` assembles the successful blocks for
the final sources with their original log names. The checker
passed both `--program` and `--through URMPostorderFiles` on it.

| File | SHA-256 |
|---|---|
| `checked.log` | `51a03c2f8ba15d5eadd1c8330f58bdadf514fd658710b94ad7f8c41cab9595c5` |
| `kernel.log` | `605f3dfdf92d87b3e69e654201a73570cf72a8cd6ad40f5171acc3989dafccf2` |
| `imported.log` | `6378f812c675faf929e5f6f4e193649698a656395e6f86d9d85ba7cb27bfd866` |
| `order-extra.audit` | `57a8475b615d782bea98d8783d3b9e50913f7f70830f60666a1a2c8331e246dc` |

### Finite checks and paper

The [order audit](research/reports/2026-11-29-general-urm-treewidth/urm-table-order-audit.py)
compared 9,306 orders of 1,374 shapes through ten nodes. The rule
attained the minimum for each shape. On the separate right comb
the peak fell from 193 to two frames. Across 5,502 synthetic
three-file runs the audit checked 241,008 partial updates at
53,614 nodes, including 8,240 empty inputs and 23,813 reductions
with previously saved tables. Using 28-bit singleton codes and
84-bit table codes, it recorded 144,000,192 transfer units.
The slot, code and transition audits also passed on 5,254 tables,
12,447 raw codes and 729 probes respectively.

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed shell syntax and static coverage checks for 1,386 dossier
modules, 1,959 local imports and 110 Python entries. The log
checker self-test counted 5,202 queries, accepted eight fixtures
and rejected 110. The full dossier driver was **not run**.
Declarations beyond the 76-module build remain **UNVERIFIED**
by this tranche.

The [TeX](preprints/general-urm-treewidth/paper.tex) and
[112-page PDF](preprints/general-urm-treewidth/paper.pdf) at
`e5345b945` include the bounds on pages 29–30 and the finite checks.
Offline Tectonic completed with host Fontconfig warnings. The TeX
log had no missing characters, undefined references or box warnings.
`qpdf --check` found no syntax or stream encoding errors. PDF SHA-256
`acfce04f6cbe7e0b92f3007487ee8655351af634c708500012f2be6384bbe6f3`.

## Successor from e689173dc494 (math-formalize78-197)

**PARTIAL. Lean UNVERIFIED.** The four reported Program dependencies
have source changes and remain unconfirmed. There is no fresh Lean
build, axiom report or kernel replay here. The additional draft covers
the physical transfers of the slotted controller and its five retained
local heads through bank admission. A full bit-time theorem and the
global peak remain open.

I fetched the requested branch on nibbles and reset the assigned
worktree to `e689173dc49460fb678822dc4295cae04bfaaf61` before writing.
The worktree was clean. The branch and PR refs agreed. Checkpoints
went to `research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).

| Commits | Changes |
|---|---|
| `f4984a7294`, `a29c2d4e5b` | Direct key comparison, its decision and two generator proofs |
| `82620a59ca` | Readout on arbitrary rows and the table-to-histories identity |
| `7140b122cd`, `a086b8ddc0` | Physical edits, amortized charge, free sides, capacity and replay |
| `dcafc76cea`, `7f58e7a8ba` | Joint cuts and both index walks. The second commit fixes a filename collision in the first and restores the original decision controller byte-for-byte. |
| `47c56ec921` | Six projected paths, checks of the history bridge and physical replays |
| `42ecca0452` | Paper source and both reports |

### Program repair and checks still required

The previous bakkie batch `verify-20261228a` at `ab15343643e6`
exited 1 with `sorryAx` on `Program.enumerate`, `Program.enumeration`,
`Program.solve` and `Program.solve_spec`. The report identifies
the affected declarations. It does not establish which expression
first failed. All four original queries and both the local and
imported dependency checks remain enabled.

* [URMProgram](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) now passes the list comparison,
  its decision from the list linear order, transitivity, antisymmetry
  and totality to the finite sort. This avoids order search on
  function-valued codes. `keyedAttach_ordered` and `enumerate_ordered`
  connect it to sorting under the lifted order. The enumeration
  proof, [screen](research/reports/2026-11-29-general-urm-treewidth/URMCodeSweep.lean) and
  [stack generator](research/reports/2026-11-29-general-urm-treewidth/URMCodeStack.lean) use this identity.
* The solver supplies the state equality decision to both probe and
  table. `solve_histories` uses [table_exact](research/reports/2026-11-29-general-urm-treewidth/URMRecurrence.lean).
  The [history_readout](research/reports/2026-11-29-general-urm-treewidth/URMReadout.lean) proof is independent of
  table construction. It works on every list and retains zero mass at
  an attained optimum. The solver specification now follows by
  rewriting the table evaluation and applying that lemma.
* The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py) requires 35 reports in
  `--program` mode. These are the 31 queries in URMProgram plus
  `table_exact`, `rootResult`, `history_readout` and `readout`. It also
  requires the successful import check in [URMReachable](research/reports/2026-11-29-general-urm-treewidth/URMReachable.lean).
  Its self-test accepted 8 synthetic logs and rejected 110. A separate
  prefix test accepted the 35 reports with the marker and rejected
  all 70 single omissions and contaminations. These are tests of the
  log parser only.

### Local physical work and retained space

The [edit model](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineHeads.lean) moves a prefix to the
free side and overwrites free cells before allocating more. Each
read or write costs two. [Successful steps](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineEdits.lean)
cover the source, return stack, two clock heads and separate slot
and endpoint heads. Role changes leave the physical clocks in place.
Restoring the slots keeps the names until issue. The final reads
empty the delivered fields. If $m$ is motion and $p$ is the old
charge, the credit inequality is $2m+C'\le 2p+C$. The two initial
stack cells and the final phase each give credit two. Including
the initial writes, the [replay](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineReplay.lean)
therefore fits $19Y$ for $Y$ outline bits with the clock supplied.
The receiving client is a separate operation.

With $D$ suffix bits, $x$ unread bits, $s$ pending stack bits
and $a$ live field bits, the [space potential](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineCapacity.lean)
is $9x+4s+8a$ plus a phase reserve. Since $x\ge D$, cancelling
$9D$ leaves $4s+8a\le8+9Y$. Clock sides each fit $v$ cells.
The [remaining motion paths](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineCuts.lean) account
for all six heads. Keeping all stale cells on the five local heads
costs $2R_c\le8+9Y+4v$. The final positions attain
$F_*+J_*+R_c$ over the independent cuts, with the source in the
bank term. Under the preceding four bounds on input, allocation,
preorder files and tag room, $Y\le K$, $6q+1\le K$ and $v\le q+1$
give $R_c\le5K+5$. Including registers, the
[combined estimate](research/reports/2026-11-29-general-urm-treewidth/URMDecisionControllerBank.lean) is
$15K+18+f+h+u+g$. [TagRun](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTagRun.lean)
includes it for both index directions. Guard and filter work,
other call stacks, trial continuations, client storage, routing
and circuit interiors remain outside this local result.

### Finite checks on nibbles

Five Python audits passed individually with `python3 -B`.
The full driver and its other 104 Python entries were not rerun.

* [Program](research/reports/2026-11-29-general-urm-treewidth/urm-program-audit.py) compared 3,212 filtered lists
  on 803 layouts, including 685 with repetitions. Two probes per
  plan on 74,529 synthetic plans gave 61,762 absences and 87,296
  present results, including 17,760 cancellations.
* [Controller](research/reports/2026-11-29-general-urm-treewidth/urm-fine-audit.py) checked both inequalities
  at each of 621,000 steps on 9,252 synthetic runs. Physical motion
  used 4,465,584 units against 4,952,232 charged. On 18,504 steps
  it exceeded the individual charge. The maxima were 30 for motion
  and 15 for charge. Thirteen allocator fixtures added 1,206 steps.
* [Header](research/reports/2026-11-29-general-urm-treewidth/urm-header-audit.py) checked 23,136 conversions
  and slot splits, including 1,344 zero counts, plus 13 fixtures
  and 9 named builds.
* [Space arithmetic](research/reports/2026-11-29-general-urm-treewidth/urm-shared-room-audit.py) checked the
  largest integral five-head allowance and combined estimate on
  65,610 tuples, equally split among growth, exact fit and leftover
  cells. This includes 972 synthetic cases with an edge column and
  no tags.
* [Physical handoff](research/reports/2026-11-29-general-urm-treewidth/urm-header-bank-audit.py) passed on all
  188 inputs below. The 26 named requests agreed with enumeration,
  including 4 rejections, 11 round trips and 40 probes. The bank
  comparisons share the switches and interpreter. The setup and
  bank column includes the node register. Both peak columns exclude
  the extra register allowances. Motion and charge are controller
  totals, with the two initial writes included.

| Inputs | Steps | Motion | Charge | Steps over local fee | Setup and bank peak | Peak with controller |
|---|---:|---:|---:|---:|---:|---:|
| 166 normalized trees | 26,728 | 198,616 | 219,586 | 2,014 | 8,164 | 8,959 |
| 13 fixtures | 1,206 | 8,868 | 9,960 | 108 | 723 | 850 |
| 9 named builds | 624 | 4,612 | 5,249 | 61 | 448 | 522 |
| Total work | 28,558 | 212,096 | 234,795 | 2,183 | — | — |

### Static checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed `bash -n`. Its 1,377 Lean modules
occur once each in dependency order, with 1,945 local imports,
5,162 distinct axiom queries and 51 selected repair queries. The
decision solver reaches 1,316 modules and 4,940 queries including
all six added modules with their 21 queries and all five modified
modules. The dossier has zero whole-word occurrences of `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom` in Lean source.
Python syntax, local links in both reports and this section, TeX
delimiters and environments, and diff whitespace were checked.

No Lean process was launched or software installed. A 24 GiB cap
exceeds half the 32,386,536 KiB of physical memory on nibbles.
The coordinator on bakkie should run the fresh
[driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) with the approved 49,152 MiB wrapper and
preserve the exact checkout hash, plain log, exit status and
kernel replay result. Start at the repository root.

```sh
bash research/reports/2026-11-29-general-urm-treewidth/check.sh "$PWD/lean"
```

From the dossier check the prefix through URMReachable, then the
full log in both scopes.

```sh
python3 -B urm-repair-log.py --program LOG
python3 -B urm-repair-log.py LOG
python3 -B urm-repair-log.py --all LOG
```

Inspect the four Program roots first, then the two order identities,
`solve_histories`, `history_readout`, `paid_move`, `weight_move`,
`lift_path`, `checked`, `routes`, `together`, `controller_bank`,
`tag_named` and `decision_solver`. Require a successful fresh build
and kernel replay, no proof escapes and only `propext`,
`Classical.choice` and `Quot.sound` in axiom reports.
The [paper source](preprints/general-urm-treewidth/paper.tex),
[main report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The PDF is unchanged. Regeneration is pending with
the coordinator on bakkie.

## Successor from 1265944cacc7 (math-formalize77-197)

**PARTIAL. Lean UNVERIFIED.** I changed the source for all four
reported dependencies. A fresh build, kernel replay and axiom log
are still needed to establish whether any of the four has cleared.
This tranche also follows the input tape from setup to admission,
charges each controller read and gives a local storage bound for
both index walks. Full bit time and global peak storage remain open.

I fetched the branch, checked it against the PR head, reset the
assigned nibbles worktree to
`1265944cacc71311f3352034b5ab793c22f5f8cf` and checked that it was
clean before writing. I pushed these checkpoints to
`research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).

| Commits | Changes |
|---|---|
| `78b635b8de` | Keyed enumeration, generic root readout, synchronous checks and prefix log requirements |
| `148a08281b` | Input paths and costs on both sides of a controller pause |
| `b770da8393` | Handoff of the actual free cells, setup decomposition and bank comparison |
| `3bdde47463` | Joint maximum and register allowances in both walks |
| `e068d733a1`, `c0ec97054e` | Turn rewrites, arithmetic audit, tape namespaces and local proof bindings |
| `60560c2820` | Paper source and both reports |

### Status of the four dependencies

The reported bakkie batch `verify-20261228a` at `ab15343643e6`
exited 1 with `sorryAx` on `Program.enumerate`,
`Program.enumeration`, `Program.solve` and `Program.solve_spec`.
That result predates the starting head. The cause is unconfirmed.
A dependency in enumeration could reach both solver declarations
through the insert and join branches of the compiled plan.

* [URMProgram](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean)
  now takes the injective list key directly to `keyedAttach`.
  The construction and specification use an abstract element type.
  They fix one lifted order, including its decision, and give strictly
  increasing keys, uniqueness, coverage and cardinality. The application
  permits repeated occurrences in any surjective layout. The resulting
  order is definitionally the earlier `codeOrder`.
* [URMReadout](research/reports/2026-11-29-general-urm-treewidth/URMReadout.lean)
  defines `rootResult` for an arbitrary key with decidable equality.
  Both solver declarations pass the same state decision for collection
  and the final probe. `solve_eval` exposes the old formula to
  `URMForestRecountPlan`, `URMRadixMap` and `URMRadixScoreTable`.
* URMProgram now disables asynchronous elaboration, looks up all
  four declarations in the kernel environment and checks their
  dependencies. [URMReachable](research/reports/2026-11-29-general-urm-treewidth/URMReachable.lean)
  checks them again on import. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
  requires 27 queries from URMProgram, `rootResult` and `readout`,
  plus the successful import check in `--program` mode. No result
  from an actual Lean run on this tranche is available here.

### Local work and space in the unverified source

The [expanded controller](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineReads.lean)
consumes at most three input bits per successful transition.
The existing charge covers two units per bit moved. Splitting
a successful path at any [pause](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineInput.lean)
gives separate allowances for the consumed and remaining parts.
If the outline is $y=a_1a_2$ and the dense suffix is $d$, the
live side at that pause is $a_2d$ and the free side is
$a_1^{\rm rev}l'$, where $l'$ survived the allocator's turn.

Write $X,Y,D$ for the named tree, outline and dense lengths,
$b=t+1$, $q$ for the vertex count, $v=1+\lfloor\log_2 q\rfloor$
with $v=1$ at zero, $H=q(q+1)/2$ and $T=2vH$.
The [turn](research/reports/2026-11-29-general-urm-treewidth/URMHeaderHandoff.lean)
and [named scan](research/reports/2026-11-29-general-urm-treewidth/URMHeaderHandoffNamed.lean)
leave $Z=\max(X+b+q+1+f,Y)$ free cells on the dense head.
The bank turns the live bits onto a fresh destination. Keeping
the free side at entry gives the same linked result and charge.

The [setup peak](research/reports/2026-11-29-general-urm-treewidth/URMHeaderShared.lean)
$F_*$ already counts the restored vertex head $W$ and dense
head $D+Z$. Keep the other setup files. Over [independent cuts](research/reports/2026-11-29-general-urm-treewidth/URMHeaderBankCuts.lean)
of setup with tally and capture, the outline scan and bank
admission, the [last cut](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSharedPeak.lean)
attains
$$
F_*+R_N+5v+T+D+E+\mathbf{1}_{H>0}E
$$
with node allowance $R_N$ and captured edge length $E$.
The [register estimate](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSharedRoom.lean)
keeps the preorder registers and column allowance. Under
$L+b\le K$, allocation and preorder files each at most $K$,
and tag room at most $2K$, the total fits $10K+13+f+h+u+g$.
The diagonal records give $6q\le D$. The initial free length
$f$ occurs once. [TagRun](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTagRun.lean)
includes this result for both directions alongside the previous
observations. The local maximum excludes other controller stacks,
clients and circuit interiors. Guard and filter work, routing,
trial continuations and a global bound still need proofs.

### Finite evidence on nibbles

I ran five Python audits individually with `python3 -B`. The full
driver and its other 104 Python entries were not rerun individually.

| Audit | Observations |
|---|---|
| [Enumeration and readout](research/reports/2026-11-29-general-urm-treewidth/urm-program-audit.py) | 803 layouts including 685 with repetitions, 3,212 matching lists. Two keys per plan on 74,529 plans gave 61,762 absent and 87,296 present results, including 17,760 cancellations. |
| [Controller](research/reports/2026-11-29-general-urm-treewidth/urm-fine-audit.py) | 9,252 synthetic runs, 621,000 steps and 338,616 bits. The counts for zero to three bits per step were 347,292, 208,944, 64,620 and 144. Thirteen allocator fixtures added 1,206 steps. |
| [Header](research/reports/2026-11-29-general-urm-treewidth/urm-header-audit.py) | 23,136 conversions and slot splits including 1,344 zero counts, plus fixtures and named builds. |
| [Physical handoff](research/reports/2026-11-29-general-urm-treewidth/urm-header-bank-audit.py) | 188 inputs across the three groups below. All 26 named requests agreed with enumeration, including four rejections, eleven round trips and forty probes. |
| [Space arithmetic](research/reports/2026-11-29-general-urm-treewidth/urm-shared-room-audit.py) | 65,610 tuples with 21,870 each for growth, exact fit and leftover cells. Includes 972 synthetic cases with edges and no tags. |

The first bank comparison mutated the reference column and then
tried to reuse its scratch as an empty destination. I gave the
reference a separate column with the same source and reran the
complete comparison successfully. The reference uses grouped tags
and an empty dense free side. The tested path uses the tape generator
and allocator's free cells. Both share the switches and interpreter.
The normalized runs use generated dense data and alternate fresh
and occupied free sides. The peaks count cells, including the node
register in the joint column, before the extra register allowances.

| Inputs | Outline bits | Steps | Sum of $Z$ | Turns needing growth | Setup peak | Joint peak |
|---|---:|---:|---:|---:|---:|---:|
| 166 normalized trees | 15,184 | 26,728 | 16,541 | 51 | 3,598 | 8,164 |
| 13 fixtures | 726 | 1,206 | 787 | 2 | 413 | 723 |
| 9 builds | 388 | 624 | 469 | 1 | 250 | 448 |

### Checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed `bash -n`. The static scan counted 1,371 Lean modules in
dependency order, 1,936 local imports and 5,136 distinct axiom
queries, including 45 selected repair queries. The solver reaches
1,310 modules including itself, with 4,914 queries. This covers
all eight new modules and their 18 queries, and six of seven
modified modules. Include `URMForestRecountPlan` separately.
No whole-word `sorry`, `sorryAx`, `admit`, `native_decide` or
`axiom` occurred in the Lean dossier. Python syntax, local links
in both reports and this section, TeX delimiters and environments,
and diff whitespace were checked.

The checker self-test accepted eight synthetic logs and rejected
104. An additional prefix test accepted all 29 reports plus the
import check, rejected a truncated prefix and rejected each of
the four contaminated declarations in isolation. These tests
exercise the checker only.

No Lean process was started and nothing was installed. The
required nibbles cap of 24 GiB exceeds half of 32,386,536 KiB
physical memory. Available memory also fell short of the 28 GiB
launch threshold. The coordinator on bakkie should retain the
exact head, exit status, plain build log and kernel replay result.
Run the driver from the repository root with the approved
49,152 MiB wrapper. The driver uses a fresh dossier output
directory and `lean --trust=0 -M 49152`.

```sh
bash research/reports/2026-11-29-general-urm-treewidth/check.sh "$PWD/lean"
```

From the dossier check the early log through URMReachable, then
the completed log with both scopes.

```sh
python3 -B urm-repair-log.py --program LOG
python3 -B urm-repair-log.py LOG
python3 -B urm-repair-log.py --all LOG
```

Inspect the four declarations first, then `enumerate_strict`,
`solve_eval`, the recount and radix consumers, `input_trace`,
`reused_named`, `bank_max`, `shared_bank`, `shared_space`,
`tag_named` and `decision_solver`. Require a successful fresh
build and kernel replay, no proof escapes and only `propext`,
`Classical.choice` and `Quot.sound` in the axiom reports.
The [paper source](preprints/general-urm-treewidth/paper.tex),
[main report](research/reports/2026-11-29-general-urm-treewidth/README.md)
and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The PDF is unchanged. Regeneration is pending
with the coordinator on bakkie.

## Successor from 0f80e1dbfc44 (math-formalize76-197)

**PARTIAL. Lean UNVERIFIED.** None of the four reported
`sorryAx` dependencies has been cleared by a fresh build here.
The new work covers physical transfers of both tag counters
and endpoints, their costs through both index walks, and local
peak storage through the bank handoff. The end-to-end bit-time
theorem and global peak storage remain open.

I fetched the PR and branch refs, confirmed they agreed, reset
the assigned nibbles worktree to
`0f80e1dbfc44e4db4f80ab3ba9e7f4d78e2752d3` and checked that it
was clean. I pushed the following checkpoints to
`research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).

| Commits | Scope |
|---|---|
| `0091a2f61f` | Diagnostics at declaration and import, early log check |
| `0964e1fdad`, `8ee77a8136` | Bit transfers, carry sweep, two loops, work identity |
| `901fc07dc5` | Local maximum, tag delivery, receipt identity and both index directions |
| `132c9b8753`, `7f685781bf` | Retained heads at admission, replay, paper and reports |
| `f915b22bf9` | Extension of every reachable prefix to the same terminal trace |

### Four Program declarations

The last reported bakkie result, `verify-20261228a` on
`ab15343643e6`, exited 1 with no reported errors and four
`sorryAx` reports. I compared that version of
[URMProgram](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean)
with the starting head. The shared sort definition, list key, explicit
equality decision and local dependency checks postdate that
run. I found no more recent build log here. Source inspection
does not identify the original cause or establish elimination.

The local check now logs each affected declaration and each
immediate reference carrying the unexpected dependency.
[URMReachable](research/reports/2026-11-29-general-urm-treewidth/URMReachable.lean)
checks the same four imported declarations before its first
proof. Both check the existence and dependencies of
`Program.enumerate`, `Program.enumeration`, `Program.solve` and
`Program.solve_spec`. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
now accepts `--program` for the prefix through that import.
It requires 23 queries from URMProgram, the readout theorem
and one successful import check. The self-test accepted eight
synthetic logs and rejected 99. A separate CLI test accepted
a complete synthetic prefix and rejected truncation and four
single-root contaminations. These are tests of the checker.

### Tape generation and storage in the unverified source

Use $q$ vertices, $v=1+\lfloor\log_2 q\rfloor$ with log
zero at zero, $H=q(q+1)/2$, and $T=2vH$. The source is the
word restored by the width fork. Let $W$ include its free cells.

* The [loader](research/reports/2026-11-29-general-urm-treewidth/URMTagLoad.lean)
  turns the word through the right endpoint head into the
  outer count and writes a zero left endpoint. The inner
  count and scratch are initially empty. The tag head is
  the seventh head. Every [event](research/reports/2026-11-29-general-urm-treewidth/URMTagEvents.lean)
  charges its operation. A [second write](research/reports/2026-11-29-general-urm-treewidth/URMTagTransfer.lean)
  copies a bit to two destinations. [Duplicate on return](research/reports/2026-11-29-general-urm-treewidth/URMTagDouble.lean)
  for a copy, on the outward pass for emission. Both cost $10v$.
* A [carry sweep](research/reports/2026-11-29-general-urm-treewidth/URMTagRipple.lean)
  and return cost $13v+1$ including the seed and five gates
  per bit. Only a decrement needs the extra test. One
  [controller](research/reports/2026-11-29-general-urm-treewidth/URMTagMachine.lean)
  copies the old count before a test. [Opening a row](research/reports/2026-11-29-general-urm-treewidth/URMTagOuter.lean)
  takes $33v+2$, [each pair](research/reports/2026-11-29-general-urm-treewidth/URMTagInner.lean)
  $46v+3$ and closing the row $30v+3$. Loading takes $10v$
  and the final failure $23v+2$, even for $q=0$.
  The [triangle](research/reports/2026-11-29-general-urm-treewidth/URMTagTriangle.lean)
  costs
  $$
  P_{\rm tape}=33v+2+q(63v+5)+H(46v+3).
  $$
  For $S=v+9+q(30v+27)+H(20v+18)$ the previous serial
  bill is $P_{\rm tape}+S=2T+5vq+\Delta$.
* The [evaluator](research/reports/2026-11-29-general-urm-treewidth/URMTagDrive.lean)
  observes at most $(2^v+1)^2$ transitions. The [path](research/reports/2026-11-29-general-urm-treewidth/URMTagTapesPeak.lean)
  has $H+2q+1$ decisions, no short read and the same spent
  header and tag bits as the serial supplier. Every reachable
  prefix extends to that terminal path, with the corresponding
  prefix of its events. A push grows the allocation only if it
  encounters a blank. The maximum is $W+5v+T$.
* The [bank](research/reports/2026-11-29-general-urm-treewidth/URMTagTapesLink.lean)
  consumes this head directly. The [header wrapper](research/reports/2026-11-29-general-urm-treewidth/URMHeaderTapesLink.lean)
  preserves failure. Adding $S$ to a successful [new receipt](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTapes.lean)
  recovers the old one. [Both directions](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTagRun.lean)
  keep the halt and $j+2N$ grouped steps, with work including
  steps plus $S$ at most $498K+61$ under the previous hypotheses.
* Keep six heads after handoff. Count the tag head only
  with the consumer. With $D$ dense bits, $a$ old dense
  source cells, a fresh destination and $E$ captured edge bits,
  the [fourteen final heads and node register](research/reports/2026-11-29-general-urm-treewidth/URMTagTapesRetained.lean)
  attain the maximum over the [allowed cuts](research/reports/2026-11-29-general-urm-treewidth/URMTagTapesCuts.lean)
  on each [named input](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTagPeak.lean),
  $$
  R_N+W+5v+T+2D+a+E+\mathbf{1}_{H>0}E .
  $$
  The node, row and edge projections allow independent
  pauses. A generation pause keeps the dense and edge inputs
  present. This is a local statement.

The event list and observation horizon describe execution.
Materializing the trace, evaluating the recursion and generating
the width-specific control are outside this accounting. The
route still assumes the promised input and typed dimensions,
including address and guard widths, precision marks and query
data. Open work includes the unit per visit, wiring and fan-out,
other decoded fields and stacks, trial operations, grouped
comparisons and switches, circuit construction and storage
inside guards, filters, frame transfers and the pile consumer.
No priority claim is made.

### Finite evidence for this tranche

**Eight driver programs passed on nibbles** with Python bytecode
disabled. The runs were `urm-program-audit.py`, `urm-tag-clock-audit.py`,
`urm-reverse-bank-audit.py`, `urm-streamed-mark-audit.py`,
`urm-counter-tape-audit.py`, `urm-code-audit.py`,
`urm-transition-audit.py` and [urm-tag-tapes-audit.py](research/reports/2026-11-29-general-urm-treewidth/urm-tag-tapes-audit.py).
I checked that the 99 other programs in the driver are unchanged
from the starting head. I did not rerun them. The Program replay
again matched 3,212 filtered lists and 74,529 synthetic signed
plans, including 17,760 present zero-mass answers.

The new replay checked each movement, including the free sides,
and compared tag bits with direct enumeration. It used all words
at widths one through six with two choices of initial free side,
plus five larger cases through 129 vertices. On these 257 inputs
there were 128,816 pairs and 8,463,466 writes, of which 6,848,251
reused cells. The comparison with the preceding serial replay
gave the same pair, gate and carry-test totals for every group
below. Work plus the saving equalled the previous generation
charge including tag writes in each group.

| Inputs | Pairs | Work | Saved | Seven heads | Fourteen heads and register |
|---|---:|---:|---:|---:|---:|
| 642 synthetic banks | 1,149 | 215,298 | 131,895 | 24 | No node input |
| 20 nonempty columns without tags | 0 | 4,132 | 304 | 102 | No node input |
| 166 normalized trees | 2,468 | 580,220 | 312,424 | 1,564 | 7,176 |
| 13 fixtures | 88 | 17,431 | 10,010 | 78 | 463 |
| 9 named builds | 53 | 11,596 | 6,493 | 78 | 271 |

The two storage columns are maxima of per-input sums. Both
include the vertex head with its free cells. The normalized
trees use separately converted vertex counts and generated
dense bits. The fixtures and builds use the width fork's
restored word and their own dense suffix. An initial combined
replay stopped on a harness assertion that expected omitted
free-side arguments. The caller passes explicit empty tuples.
The revised check counts the old source cells and requires an
empty destination for the combined observation. The full rerun
passed, including 26 requests compared with enumeration, four
rejections, eleven round trips and forty probes. The bank
switches and interpreter are shared. These checks exercise
Python models only.

### Verification status and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed `bash -n`. The source audit found 1,363 Lean modules
in dependency order, 1,923 local imports and 5,113 distinct
axiom queries. The solver reaches 1,302 modules including
itself, with 4,891 queries. All 16 new modules and their 61
queries plus all four modified modules are in that closure.
No whole-word `sorry`, `sorryAx`, `admit`, `native_decide`
or `axiom` occurred in the dossier's Lean source. These
counts say nothing about elaboration. Python syntax, local
links in both reports and this section, TeX delimiters and
environments and diff whitespace were checked.

I ran no Lean process and installed nothing on nibbles.
The required 24 GiB cap exceeds half of the machine's
32,386,536 KiB of physical memory. Available memory was
also below 28 GiB. On bakkie the coordinator should run
the driver from the exact PR head with the checkout's
`lean` directory as argument under the approved 49,152 MiB
wrapper. Retain the commit ID, plain log, exit status and
kernel replay result. The driver creates a fresh dossier
output directory and uses `lean --trust=0 -M 49152`.

From the dossier, check the early log through URMReachable
first. Then check the complete log.

```sh
python3 -B urm-repair-log.py --program LOG
python3 -B urm-repair-log.py LOG
python3 -B urm-repair-log.py --all LOG
```

Inspect the four Program results, then `sweep_eq`,
`one_row`, `triangle_run`, `saving`, `Tapes.generate_eq`,
`Tapes.checked`, `combined_peak`, `tapeLink_eq`, `tape_halt`,
`tag_named` and `decision_solver`. Require a successful fresh
build and kernel replay, no proof escapes, and only
`propext`, `Classical.choice` and `Quot.sound`. The
[paper source](preprints/general-urm-treewidth/paper.tex),
[optimization report](research/reports/2026-11-29-general-urm-treewidth/README.md)
and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. Regeneration of the [PDF](preprints/general-urm-treewidth/paper.pdf)
is pending with the coordinator on bakkie.

## Successor from 844aacf59df1 (math-formalize75-197)

**PARTIAL. Lean UNVERIFIED.** The four reported `sorryAx`
dependencies remain open pending a fresh build. There is no
new kernel or axiom result. The [paper source](preprints/general-urm-treewidth/paper.tex),
[optimization report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
awaits the coordinator rebuild on bakkie.

I fetched the branch and PR refs on nibbles, reset the designated
worktree to `844aacf59df11baad91a5ae15c6244da37709bcd` and
confirmed a clean start. I pushed the Program checkpoint first
and the following increments to `research/general-urm-treewidth-ethtight`
on [draft PR #197](https://github.com/derekblair/math-proofs/pull/197).

| Pushed commits | Change |
|---|---|
| `cfe774d3f1` | Injective list key, dependency guard and focused log checks |
| `13d2d25e9a`, `4b832b686e` | Serial tag generation from the restored word, adder tapes and linkage |
| `2ed75de041`, `f8c107cd01` | Twelve tape extents, node register, cost bounds and both index directions |
| `b405230ada`, `d4f621cfa1` | Cursor transitions, prefix bounds and explicit linker cases |
| `5a2748c53c`, `60c57f3756` | Serial replay, paper and both reports |
| `0986f3e049` | Finite order and signed readout checks and results |

### Program dependencies

Batch `verify-20261228a` on bakkie at `ab15343643e6` exited 1
with zero reported errors and `sorryAx` on `enumerate`,
`enumeration`, `solve` and `solve_spec` in
`URMForestLift.Reduction.Summary.Bits.Program`. No newer log
was available here to isolate the cause or evaluate the
predecessor's `7485c3fa7c`.

[Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean)
keeps the predecessor's generic sort and explicit state equality.
It now lifts the order directly along a list key. List entries
cover every bag slot and every image of the surjection on
occurrences. Equality of the lists therefore recovers the
padded arrays and the codes. Both insert and join feed this
enumeration into the compiler. All four original axiom
queries remain. A new `run_cmd` also calls `Lean.collectAxioms`
on each declaration and raises an error for any dependency
outside `propext`, `Classical.choice` and `Quot.sound`. The
[log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
also follows the key, both branches, table, probe, evaluation
and readout. These changes still need to be elaborated.

The [finite audit](research/reports/2026-11-29-general-urm-treewidth/urm-program-audit.py)
checked 236,380 codes across 803 surjective layouts, including
685 with repeated occurrences. Bag width and the number of
occurrence pins were at most three, with at most four live pins
in all and at most four occurrences. First-occurrence enumeration
agreed with sorting by the padded key on all 3,212 lists.
For 74,529 synthetic integer plans the audit compared tables
with 156,816 full histories, using two root queries per plan.
It found 61,762 absent and 87,296 present answers, including
17,760 present with zero signed mass at the optimum. The
callbacks are synthetic. This checks neither graph compilation
nor Lean dependencies.

### Generating the triangle and measuring the tapes

The following are claims in the unverified Lean source.
Use the preceding account's input $1^q0\,1^t0\,x$, $L=|x|$,
$R=L+B+2$, $N$ nodes, $q$ vertices and $m$ distinct edges.
Let $v=1+\lfloor\log_2 q\rfloor$, with log zero at zero,
$H=q(q+1)/2$, $w=2v$, $p=1+\lfloor\log_2 m\rfloor+B+5$,
$T=Hw$, $D=Hp$ and $A=m(w+p)+H-m$. Write $E$ for the
length of the stream of oriented edge bits.

1. [Read](research/reports/2026-11-29-general-urm-treewidth/URMTagClockInput.lean)
   the word left by the width fork for $3v$ units. The
   [outer test](research/reports/2026-11-29-general-urm-treewidth/URMTagClock.lean)
   adds ones without carry in. A carry out saves the low
   word as the next outer count. The [inner loop](research/reports/2026-11-29-general-urm-treewidth/URMTagClockRow.lean)
   starts with the old count and the left endpoint. Each
   successful test pushes both endpoints and increments the
   right one. Failure increments the left endpoint and
   returns to the saved count. [Row induction](research/reports/2026-11-29-general-urm-treewidth/URMTagClockRows.lean)
   identifies the reversed stack with the original tag stream.
   The [cursor](research/reports/2026-11-29-general-urm-treewidth/URMTagClockControl.lean)
   makes $H+2q+1$ transitions, including the last failed
   outer test even at $q=0$. Each [reachable prefix](research/reports/2026-11-29-general-urm-treewidth/URMTagClockRoute.lean)
   extends to the same halt and fits the final charge and
   tag extent. The [bank](research/reports/2026-11-29-general-urm-treewidth/URMTagClockLink.lean)
   takes these bits. The [linker](research/reports/2026-11-29-general-urm-treewidth/URMHeaderTagLink.lean)
   preserves failure and the successful program and node count.
2. The [adder](research/reports/2026-11-29-general-urm-treewidth/URMTagClockAdder.lean)
   uses $5v$ gates and $4(6v+2)+2(v+1)=26v+10$ units for
   transfers and tests. Put $C=31v+10$. There are $H+q$
   increments and $H+2q+1$ decrements, each decrement with
   a carry test. Retain the old $2T$ write charge and credit
   the old $5vq$ generation charge. The increment over
   $P_e+P_b$ is
   $$
   \Delta=3v+(C+1)(H+2q+1)+CH+(26v+10)q .
   $$
   With $q\le H$ and $6H\le L$, the [estimate](research/reports/2026-11-29-general-urm-treewidth/URMTagClockBounds.lean)
   gives $\Delta\le49R^2\le K$ for the earlier degree at
   least three and ceiling $K\ge64R^3$.
3. The four adder tape extents are $2v+1,v,2v+1,v$.
   Combine their [cuts](research/reports/2026-11-29-general-urm-treewidth/URMTagClockCuts.lean)
   with the three tally and conversion heads, the node
   register, the tag and two dense heads and the two edge
   heads. For $\ell=1+\lfloor\log_2 N\rfloor$ put
   $R_N=N+1+\max(\lfloor N/2\rfloor+1,\ell)+2\ell$.
   With $a$ old dense source cells and a fresh destination
   the [attained maximum](research/reports/2026-11-29-general-urm-treewidth/URMTagClockPeak.lean)
   over independent pauses in these projections is
   $$
   R_N+6v+2+T+2D+a+E+\mathbf{1}_{H>0}E .
   $$
   The [named input](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTagPeak.lean)
   uses the actual supply output. Dropping the grouped tag
   copy and allowing ten more words for counts, endpoints
   and a pair gives $R'_b=R_b-T+16v+2\le2K$.
4. The [new walk](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTags.lean)
   preserves the halt and $j+2N$ grouped steps in [both directions](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTagRun.lean).
   Including the steps, work fits $498K+61$ and the observation
   sum fits $506K+37+2f+h+u+g$ for the four original free
   lengths. Three extra degrees suffice before these free
   lengths. The [solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
   keeps ten across all routes and retains its feasibility,
   optimum, histogram and conditioned inverse statements.

The full bit-time theorem remains written only. The observation
above does not give global peak storage. Open work includes
the bit cost behind a unit per visit, wiring and fan-out,
constructing circuits and controllers, grouped comparisons
and switches, other decoded fields, stacks, trial operations
and the remaining guard, filter, frame and pile interiors.
The route assumes the promised encoding, typed dimensions
including address and guard widths, precision marks and query
data. Earlier routes still use grouped arrays or supplied
counts. No priority claim is made.

### Finite evidence and handoff

**Seven Python programs in the driver passed here** with
bytecode disabled. They were `urm-program-audit.py`,
`urm-tag-clock-audit.py`, `urm-reverse-bank-audit.py`,
`urm-streamed-mark-audit.py`, `urm-counter-tape-audit.py`,
`urm-code-audit.py` and `urm-transition-audit.py`. The other
99 programs are unchanged from the starting head. I checked
their names against the predecessor's passing batch log.
I did not rerun those 99 in this tranche.

The [serial replay](research/reports/2026-11-29-general-urm-treewidth/urm-tag-clock-audit.py)
checked 10,920 positive-width calls through six bits,
both carry inputs at width zero and 393,078 reused cells
among 393,216 writes. Across 42 boundary cases through
129 vertices it checked 972,544 pushes for 66,296 pairs.
The [reverse bank](research/reports/2026-11-29-general-urm-treewidth/urm-reverse-bank-audit.py)
also agreed in 642 synthetic cases and 20 nonempty edge
columns without tags. The normalized trees used separately
converted vertex counts and generated dense payloads. The
fixtures and named builds used the word from the width fork
and their own dense suffixes.

| Measurement | 166 normalized trees | 13 fixtures | 9 named builds |
|---|---:|---:|---:|
| Increments | 3,194 | 128 | 77 |
| Decrements and carry tests, each | 4,086 | 181 | 110 |
| Header load | 1,452 | 87 | 60 |
| Adder transfers and tests | 726,076 | 22,564 | 14,844 |
| Adder gates | 125,630 | 3,745 | 2,495 |
| Generation before tag writes | 857,244 | 26,577 | 17,509 |
| Increment $\Delta$ | 845,674 | 26,097 | 17,194 |
| Generation including tag writes | 892,644 | 27,441 | 18,089 |
| Maximum tag cells | 1,530 | 60 | 60 |
| Maximum across twelve heads and register | 7,174 | 465 | 273 |

Each maximum was taken after measuring the input's own
extents together. The 26 requests agreed with enumeration,
including four rejections, eleven round trips and forty
probes. These replays share grouped switches and the interpreter.

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed
`bash -n`. The source check found 1,347 Lean files in dependency
order, 1,900 local imports, 5,052 distinct axiom queries and
106 Python programs. The solver reaches 1,286 modules including
itself with 4,830 queries. All 15 new modules and their 46
queries, plus both edited modules, are in this closure. No
whole-word `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`
occurred in any Lean file in the dossier. The log checker
requires 40 focused declarations. Its self-test accepted
seven synthetic logs and rejected 87. Python syntax, local
file links in both reports and this section, TeX delimiters
and environments, and diff whitespace were checked. These
are source and finite checks only.

No installation or Lean build ran on nibbles. The only
permitted local cap of 24 GiB exceeds half of the physical
32,386,536 KiB. Available memory was also below 28 GiB.
On bakkie the coordinator should run the driver on the
exact PR head with the repository's `lean` directory as
argument under the approved 49,152 MiB wrapper. It uses a
fresh dossier output directory and `lean --trust=0 -M 49152`.
Preserve the head, plain build log, exit code and kernel
replay result. Inspect the four Program dependencies first,
then `generate_eq`, `route`, `adder_room`, `joint_max`,
`tagLink_named`, `tag_peak`, `tag_named` and `decision_solver`.
From the dossier run `python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG`. Require a successful
build and kernel replay, no proof escapes and only the three
standard axioms above. Regenerate the PDF on bakkie.

## Successor from 686b8e345ff8 (math-formalize74-197)

**PARTIAL. Lean UNVERIFIED.** The last reported coordinator
build failed. There is no fresh Lean, kernel or axiom result
for these changes. PDF regeneration is pending on bakkie.

On nibbles I fetched the PR and branch refs, reset the designated
worktree to `686b8e345ff83cdf37d958d40acf673db4a8c479` and
confirmed a clean start. I pushed the repair first and then
the source, audit and paper checkpoints to
`research/general-urm-treewidth-ethtight` on
[PR #197](https://github.com/derekblair/math-proofs/pull/197).
The PR remains a draft.

### Four reported axiom dependencies

Bakkie batch `verify-20261228a` at `ab15343643e6` exited 1
with `sorryAx` reported on `enumerate`, `enumeration`, `solve`
and `solve_spec` in `URMForestLift.Reduction.Summary.Bits.Program`.
These declarations are in [URMProgram](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean).
Its source was unchanged at the starting head. The report
identified affected declarations. I had no underlying
elaboration diagnostic to establish a unique cause.

* In `7485c3fa7c` I moved the sort itself under the same
  abstract linear order as its proof. Both now take the
  array order explicitly at the code type. This avoids
  resolving the relation again in the presence of the
  function space's pointwise order. The [cut](research/reports/2026-11-29-general-urm-treewidth/URMCutFollow.lean),
  [graph membership](research/reports/2026-11-29-general-urm-treewidth/URMIncMembership.lean),
  [graph follow](research/reports/2026-11-29-general-urm-treewidth/URMIncFollow.lean), [introduction](research/reports/2026-11-29-general-urm-treewidth/URMLevelIntro.lean)
  and [join](research/reports/2026-11-29-general-urm-treewidth/URMLevelJoin.lean) proofs use the resulting
  membership and uniqueness lemmas.
* Both insert and join code lists feed `compile`. The
  [probe](research/reports/2026-11-29-general-urm-treewidth/URMReadout.lean), [table](research/reports/2026-11-29-general-urm-treewidth/URMRecurrence.lean)
  and readout also now take the same explicit state equality
  decision in the solver. Seven more queries follow the
  order, sort, list interfaces, both lists and compilation.
  The [filter](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py) still requires all
  four affected declarations. Only a successful fresh build
  and clean dependency reports can clear this failure.

### From the preorder file to the two decision walks

All statements below describe Lean source awaiting verification.
The input head has $1^q0\,1^t0\,x$ live. Let $L=|x|$,
$N$ count tree nodes, $q$ vertices, $m$ distinct graph edges,
$H$ unordered vertex pairs including the diagonal and $s_E$
edge introductions. Let $v=1+\lfloor\log_2 q\rfloor$,
$E=2vs_E$ and $\ell=1+\lfloor\log_2 N\rfloor$,
taking logarithms as zero at zero.

1. [Capture](research/reports/2026-11-29-general-urm-treewidth/URMEdgeTapeCapture.lean) a zero stop and one
   mark per successful dispatch, including the last leaf.
   [Read back](research/reports/2026-11-29-general-urm-treewidth/URMNodeRead.lean) the converted digits by
   prepending. The [register](research/reports/2026-11-29-general-urm-treewidth/URMNodeClock.lean) supplies
   $N$ to the linker for address sizing and $2N$ archive
   steps. The conversion and read charge $C_N$ satisfies
   $C_N+5\operatorname{popcount}(N)=8N+17\ell+4$.
   Its retained sum is
   $R_N=N+1+\max(\lfloor N/2\rfloor+1,\ell)+2\ell$.
   With $a$ digits left, the charge reserving the last test
   is $C_N-4a$ and the size is $R_N-a$.
2. [Orient](research/reports/2026-11-29-general-urm-treewidth/URMEdgeTapeEvents.lean) both name words on
   dispatch. For each dense tag, [scan](research/reports/2026-11-29-general-urm-treewidth/URMEdgeTapeProbe.lean)
   every captured code, including duplicates and codes after
   a hit. [Restore](research/reports/2026-11-29-general-urm-treewidth/URMEdgeTapeReturn.lean) the source
   from scratch. The [two tapes](research/reports/2026-11-29-general-urm-treewidth/URMEdgeTapeSpace.lean)
   retain at most $2E$ cells. The [first linker](research/reports/2026-11-29-general-urm-treewidth/URMHeaderEdgeLink.lean)
   still uses typed dense rows. [Its extra charge](research/reports/2026-11-29-general-urm-treewidth/URMHeaderEdgePrice.lean)
   includes orientation, capture, tally, terminal tests,
   decoding, rewrites, returns and comparisons.
   $$
   P_e=8E+2(N+1)+C_N+H(12E+3s_E+2).
   $$
   Disjoint fields give $2N+E+6H\le L$. The [first walk](research/reports/2026-11-29-general-urm-treewidth/URMDecisionStreamRun.lean)
   adds $R_N+2E+2v+1\le4L+7$ cells to earlier observations.
3. [Turn the dense suffix](research/reports/2026-11-29-general-urm-treewidth/URMReverseBankInput.lean)
   and push the generated tags. [Pop](research/reports/2026-11-29-general-urm-treewidth/URMReverseBankRead.lean)
   the tags and payloads in reverse row order and
   [update](research/reports/2026-11-29-general-urm-treewidth/URMReverseBankLoop.lean) five [fixed columns](research/reports/2026-11-29-general-urm-treewidth/URMReverseBank.lean)
   on each membership result. The [suffix invariant](research/reports/2026-11-29-general-urm-treewidth/URMReverseBankFold.lean)
   preserves both free sides and the order of the right fold.
   The [archive](research/reports/2026-11-29-general-urm-treewidth/URMReverseBankLink.lean) links to the
   [same program](research/reports/2026-11-29-general-urm-treewidth/URMHeaderBankLink.lean) without receiving
   decoded pair, dense or marked lists. Set $w=2v$,
   $p=1+\lfloor\log_2 m\rfloor+B+5$, $T=Hw$, $D=Hp$
   and $A=m(w+p)+H-m$. The additional work and
   [space allowance](research/reports/2026-11-29-general-urm-treewidth/URMReverseBankSpace.lean) are
   $$
   P_b=5T+8D+H+2+H(1+3A)+5vq,\qquad
   R_b=2T+2D+w+p+2A .
   $$
   The gate charge is deliberately conservative where earlier
   accounts overlap. With $a$ old dense source cells and a
   fresh destination, [independent pauses](research/reports/2026-11-29-general-urm-treewidth/URMReverseBankPauses.lean)
   on the five heads fit their [actual final sum](research/reports/2026-11-29-general-urm-treewidth/URMReverseBankPeak.lean)
   $T+2D+a+E+\mathbf{1}_{H>0}E$. Only a nonempty tag
   stream starts the scratch.
4. Take the earlier common degree at least three. With
   $R=L+B+2$ its ceiling $K$ covers $64R^3$. The
   [bank bound](research/reports/2026-11-29-general-urm-treewidth/URMReverseBankBounds.lean) gives
   $P_b,R_b\le K$ and the [walk](research/reports/2026-11-29-general-urm-treewidth/URMDecisionBank.lean)
   uses $P_e\le17K+23$. Both [index directions](research/reports/2026-11-29-general-urm-treewidth/URMDecisionBankRun.lean)
   keep the halt and $j+2N$ grouped steps. Including steps,
   work fits $497K+61$ and the observation sum fits
   $505K+37+2f+h+u+g$ for the four original free lengths.
   Three additional degrees cover both before external free
   lengths. The [joint solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
   keeps ten across all routes. Its feasibility, optimum,
   histogram and conditioned inverse claims are unchanged.

The bit-time theorem remains written only. These are bounds
on particular accounts. Global peak storage, the work behind
a unit per visit, scheduling wires and fan-out, construction
of controllers and circuits for the decoded dimensions, the
tag array, grouped comparisons and switches, other typed
labels, stacks and trial operations, and parts of guard,
filter, frame and pile storage remain open. Inputs still
require the promised encoding, typed $t,q,m,B$, width marks
and query data. The older linkers still use supplied counts
or typed lists. No priority claim is made.

### Checkpoints and finite evidence

| Pushed commits | Change |
|---|---|
| `7485c3fa7c` | Program sort, equality choices, consumers and repair queries |
| `2ac3fbbfc8`, `7f0f38f750` | Tally, register transfer and oriented code capture |
| `35ca783fe4`, `af8d9eca96`, `ab276e9501` | Repeated comparisons, restoration, projected space and count-driven linkage |
| `3c3dbb3a24`, `3820b684d9` | Search price and solver integration |
| `c5bdcdf7a2`, `5297d9dd20`, `a3bb6b7dbb` | Both Python replays, reverse reads, columns and archive |
| `a9c802f4d9`, `d156d9bcd2` | Head paths, cubic estimates and joint walk |
| `bbc1674817`, `14a3f0a038` | Paper and both reports |
| `78fc03d3dc`, `7e10df1529` | Attained five-head bound, measurements and exposition |

**All 104 Python programs in the final driver exited zero
with bytecode disabled.** The original 102 ran in a two-worker
batch. I compared the set of names and exit codes in its
completion log against the driver. The last two programs
ran separately, including a fresh run after adding the
five-head observation. GitHub showed the PR open and draft
at the handoff checkpoint `436f5e7f08`.

The [search audit](research/reports/2026-11-29-general-urm-treewidth/urm-streamed-mark-audit.py)
checked 38 count boundaries through 4,097, 90 synthetic
columns including 60 with duplicates, and 279 dirty scratch
cases. It counted 2,188 dispatches on 166 trees and compared
the 550 captured codes against 2,468 tags. It scanned 153,096
bits with 149,484 overwrites. The [reverse bank](research/reports/2026-11-29-general-urm-treewidth/urm-reverse-bank-audit.py)
matched the grouped layout in 642 synthetic cases including
427 with old cells, 166 trees with generated payloads,
13 fixtures and nine builds with their own dense suffixes.
Another 20 nonempty edge columns with no tags tested the
generic zero-row case outside the named graph format. They
kept all 1,426 bits with zero scratch growth.

| Observation | 166 trees | 13 fixtures | 9 builds |
|---|---:|---:|---:|
| Count including tally | 32,132 | 2,098 | 1,222 |
| Capture writes | 7,224 | 240 | 136 |
| Comparisons | 18,054 | 192 | 104 |
| Tests, traffic and decoding for searches | 1,553,950 | 10,448 | 5,970 |
| Orientation and membership gates | 363,972 | 3,120 | 1,768 |
| $P_e$ | 1,957,278 | 15,906 | 9,096 |
| Tag bits | 17,700 | 432 | 290 |
| Dense bits | 37,082 | 1,218 | 382 |
| Reverse tapes, decoding and tests | 387,956 | 12,018 | 4,577 |
| Column gates | 1,672,532 | 12,730 | 5,126 |
| Tag generation | 11,570 | 480 | 315 |
| $P_b$ | 2,072,058 | 25,228 | 10,018 |
| Count peak including register | 90 | 39 | 29 |
| Two edge heads | 320 | 48 | 24 |
| Tag and two dense heads | 6,732 | 360 | 200 |
| Five heads measured together | 7,052 | 408 | 224 |

Both substitutions retained 26 agreements with enumeration
on the nine builds, with eleven round trips, forty probes
and four rejections. The replays share the grouped switches
and the interpreter. The peaks are local observations.
I checked all 48 entries in this table against the logs.

### Static checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed `bash -n`. There are
1,332 Lean files in dependency order, 1,873 local imports,
4,999 distinct axiom queries and 104 Python audits.
The solver reaches 1,271 modules including itself with 4,777
queries. All 26 added modules and their 81 queries are in
that closure. Of the seven edited modules, `URMIncFollow`
and `URMIncMembership` are outside the closure, so check
the full dossier. No whole-word `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom` occurred in any dossier Lean file.
The log checker self-test accepted seven synthetic fixtures
and rejected 71. It requires 32 focused declarations.
Python syntax, local links in the two reports and this
section, TeX braces, displays and environments, and diff
whitespace were checked. These checks do not establish
Lean elaboration or actual dependencies.

No Lean build or installation ran here. The tranche's only
permitted local cap, 24 GiB, exceeds half the physical
32,386,536 KiB on nibbles. Available memory also fell below
28 GiB. The coordinator run on bakkie needs the exact PR head
and a fresh dossier directory for compiled modules. Run the
driver with the repository's `lean` directory as its argument
under the approved 49,152 MiB wrapper. It invokes
`lean --trust=0 -M 49152`. Preserve the head, plain output,
exit code and kernel replay result. Inspect all diagnostics,
especially the four Program queries, `capture_eq`, `cuts`,
`bankLink_named`, `peak`, `bank_named` and `decision_solver`.
Check the log from the dossier with
`python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG`.
Require a successful build, no proof escapes and only
`propext`, `Classical.choice` and `Quot.sound` as dependencies.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[optimization report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) are updated.
The [PDF](preprints/general-urm-treewidth/paper.pdf) awaits
the coordinator rebuild on bakkie.

## Successor from ab15343643e6 (math-formalize73-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
On nibbles I fetched the branch and PR refs, reset the designated
worktree to `ab15343643e67b21cc926cb1c43f189f5860d5f3` and confirmed
a clean start. I pushed checkpoints to
`research/general-urm-treewidth-ethtight`. The branch and PR refs
both reached `9d6e9929150f1b2382a701c33ad32a09f4451971` after
the paper and report changes. GitHub showed
[PR #197](https://github.com/derekblair/math-proofs/pull/197)
open and draft there.

### Scope of the Lean drafts

The [input](research/reports/2026-11-29-general-urm-treewidth/URMHeaderInput.lean) is one head with
$1^q0\,1^t0\,x$ live. The $L=X+D$ bits of $x$ contain the
named tree and dense fields. The input, spare, parity and saved
bank heads have arbitrary free lengths $f,h,u,g$. Write $b=t+1$
and $v=1+\lfloor\log_2 q\rfloor$ with $v=1$ at zero.

1. **Convert the first field.** Correct the [pair induction](research/reports/2026-11-29-general-urm-treewidth/URMDirectSourceHalf.lean)
   in `walk_eq` to pass $p+3+3+2$ after two reads and a push.
   Place the [next stop](research/reports/2026-11-29-general-urm-treewidth/URMHeaderPass.lean) above any
   live suffix. A pass halves the leading field, saves the parity
   and tests the new quotient. A one [swaps roles](research/reports/2026-11-29-general-urm-treewidth/URMHeaderLoop.lean).
   A zero ends conversion after popping the stop. No supplied
   marker heads or fuel are used. The first pass also runs at
   zero. A direction bit and the [local moves](research/reports/2026-11-29-general-urm-treewidth/URMHeaderPath.lean)
   give a [deterministic path](research/reports/2026-11-29-general-urm-treewidth/URMHeaderPrefix.lean) with
   work and space bounds at every reachable prefix.
2. **Keep the two suffixes.** Later quotients [fit the spent cells](research/reports/2026-11-29-general-urm-treewidth/URMHeaderReuse.lean).
   Turn the saved parities onto the spent spare. With $w$ set
   bits, the [conversion charge](research/reports/2026-11-29-general-urm-treewidth/URMHeaderCost.lean) is
   $8q-5w+13v+3\le21q+16$. Put $H=\max(h,\lfloor q/2\rfloor+1,v)$
   and $U'=\max(u,v)$. The [three tapes](research/reports/2026-11-29-general-urm-treewidth/URMHeaderPeak.lean)
   peak at $L+b+q+1+f+H+U'$. The [clocks](research/reports/2026-11-29-general-urm-treewidth/URMHeaderClocks.lean)
   take the actual binary word and remaining input. Keep all
   clock heads and scratch for another $3b+3v$ cells.
3. **Stop both scans on their control states.** The [preorder walk](research/reports/2026-11-29-general-urm-treewidth/URMPreorderVisits.lean)
   dispatches while the bank is active and a header is present.
   A subtree induction covers the right returns of joins. The
   [expanded controller](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineStop.lean) decreases
   $9l+s+\delta$ for $l$ unread bits, $s$ stack bits and phase
   offset $\delta$. This allows a [return](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineExecute.lean)
   without an input-length budget. The [scans](research/reports/2026-11-29-general-urm-treewidth/URMHeaderScan.lean)
   have no node-count argument. The linker still takes $N$.
4. **Supply both endpoint words to the linker.** The [edge case](research/reports/2026-11-29-general-urm-treewidth/URMEndpointEvents.lean)
   of a dispatch projects the same two name registers sent to
   the reversed outline. Assume fixed fan-out. [Push the bits](research/reports/2026-11-29-general-urm-treewidth/URMEndpointTape.lean)
   onto an empty fifth tape. For $s_E$ introductions this gives
   $E=2vs_E\le X$ bits in reverse order. [Read until empty](research/reports/2026-11-29-general-urm-treewidth/URMEndpointRead.lean),
   prepending within each record and then prepending each
   decoded pair. The [linker](research/reports/2026-11-29-general-urm-treewidth/URMHeaderPairLink.lean) receives
   the recovered preorder directly, preserving orientations.
   Its extra meter pays $2E$ each for writes and reads, $E$
   for decoding and $s_E+1$ for tests. Even the empty tape pays
   once. The [total](research/reports/2026-11-29-general-urm-treewidth/URMEndpointSupply.lean) is at most
   $6L+1$. The [motion](research/reports/2026-11-29-general-urm-treewidth/URMEndpointPath.lean) preserves all
   the stale cells through the last read.

Use the previous notation $P=b(1+v)$ for one bank, $Y$ for the
outline length and $r$ for the maximum pending-right depth.
With all scratch retained the [setup peak](research/reports/2026-11-29-general-urm-treewidth/URMHeaderBound.lean)
through the outline turn, [including the spent fifth tape](research/reports/2026-11-29-general-urm-treewidth/URMHeaderPairPeak.lean),
is
$$
P+Y+D+\max(X+b+q+1+f,Y)+\max(g,rP)+3b+H+U'+3v+E.
$$
This combines per-head observations. It excludes the registers
and typed list. With the earlier register allowance but before
the fifth tape, setup fits $14K+6+f+h+u+g$. Here
$K=\mathrm{ceiling}(d,t,L+B+2)$ covers earlier work, resident
space and the allocator reserve. [Include earlier observations](research/reports/2026-11-29-general-urm-treewidth/URMDecisionHeaderSpace.lean)
for $500K+30+2f+h+u+g$, then $E$ and a $2v$ field register for
at most $503K+32+2f+h+u+g$. Keep dirty writer allowances separate.

The [dense diagonal records](research/reports/2026-11-29-general-urm-treewidth/URMDecisionHeaderPrice.lean)
give $N+6q\le L\le K$. This reduces the charge before the
endpoint output to $479K+38$. Both [paired walks](research/reports/2026-11-29-general-urm-treewidth/URMDecisionPairs.lean)
retain the same halt state and $j+2N$ grouped steps for at most
$485K+39$ measured units. With $K\ge64$ and a factor of at
least eight per degree, [three extra degrees](research/reports/2026-11-29-general-urm-treewidth/URMDecisionHeaderDegree.lean)
suffice for [this route](research/reports/2026-11-29-general-urm-treewidth/URMDecisionHeader.lean) before
external free lengths. The [joint solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
keeps ten for all routes.

**Open.** Full uniform bit time and global peak storage remain
open. This route assumes well-formed fields, typed dimensions
and layouts, weight-width marks and query data. The projected
paths do not schedule wires or implement register sharing.
The decoded endpoint list is still typed. Physical list access,
label and callback stacks, other field decoders, grouped bank
and trial operations, frame interiors, filtering, guard and
consumer scratch, copy routing, generation of layouts, circuits
and controllers, and work behind a unit per visit remain.
The earlier retained-table sweep assumes supplied tables.

| Pushed checkpoints | Scope |
|---|---|
| `0865cfed12`, `22ec38e18d`, `4707f599f0`, `bb7d637924` | Pair induction, halving, alternating tapes and reachable prefixes |
| `f894fc792a`, `1d6e9d3ff1`, `4e6fe6b051` | Word turn, exact cost, input, linker and conversion replay |
| `974581668b`, `21bb81ef95`, `70a3be3377`, `cbc07bcce4` | Clocks, setup peak, both walks and solver |
| `cb1a744a3b`, `b7b3493c74`, `4587cd7ab4`, `46d393612f` | Autonomous stopping and progress checks |
| `bc7a694b00`, `02bef492be`, `7219e4275c`, `218a0ec782` | Paper, name resolution and both reports |
| `502e7be804`, `777e26ab32`, `feac4c53cf`, `c6ec823d14` | Endpoint tape, readback, motion and linker |
| `e53fd80e14`, `f78833e5c6`, `42a33c7444`, `9d6e992915` | Paired walks, replay, attained setup peak, paper and reports |

### Finite checks on nibbles

**All 102 Python programs in the final [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero with bytecode disabled.** The original hundred
ran in a batch with two workers. The two new replays ran
separately. I checked the final list against the run records.
The [controller check](research/reports/2026-11-29-general-urm-treewidth/urm-fine-audit.py) tested progress
on 621,000 steps of 9,252 synthetic cases. The [allocator](research/reports/2026-11-29-general-urm-treewidth/urm-preorder-audit.py)
checks the size decrease at each dispatch. The nested cases
covered 42,282 visits and 7,290 joins on 1,944 inputs. All
2,673 nested saves differed from the preceding pending bank.

The [conversion replay](research/reports/2026-11-29-general-urm-treewidth/urm-header-audit.py) checked 23,136
cases through $q=4097$, including 1,344 zero fields, 22,779
dirty cases and 17,088 returned words with stale cells. It
compared suffixes, work, bit weight and peak. The 76,560 passes
made 53,424 direction changes, 984,192 reads, 584,208 pushes
including 424,168 overwrites, and 23,136 final pops. The
loop cost 4,243,824 units and the turn 405,936. The three-head
peak was 6,180 cells.

The [endpoint replay](research/reports/2026-11-29-general-urm-treewidth/urm-endpoint-audit.py) captured
the actual input pops and compared them to a recursive parse.
On 166 normalized trees it recovered 550 pairs, including
310 in descending order. Ten trees had empty streams. The
fifth tape used 3,612 bits in total and at most 160 on one
tree. Its charge was 18,776. The five allocator heads peaked
at 1,517 cells. The replay substituted the decoded pairs for
the producer's list on all the downstream cases.

| Observation | 13 fixtures | 9 named builds |
|---|---:|---:|
| Conversion, clock and allocator units | 636 + 561 + 22,316 | 434 + 387 + 10,301 |
| Setup before the fifth tape | 23,513 | 11,122 |
| Retained setup cells before the fifth tape | 413 | 250 |
| Same cells plus registers | 461 | 284 |
| Fifth tape pairs and bits | 24 and 120 | 13 and 68 |
| Fifth tape units | 637 | 362 |
| Setup with fifth tape | 24,150 | 11,484 |
| Fifth tape peak | 24 | 12 |
| Five allocator heads alone | 413 | 241 |

The thirteen fixtures gave 8,065,437,533 modeled units before
the fifth tape, or 8,065,438,170 with it. On nine builds the
controller used 624 expanded steps. The interpreter took 140
transitions across 26 requests. Eleven round trips, forty
probes and four rejections agreed with enumeration. These
comparisons reuse the earlier Python circuits and interpreter.

### Static checks and coordinator handoff

The driver passed `bash -n`. Each of the 1,306 Lean modules
occurs once, with 1,835 local imports in dependency order.
There are 4,911 distinct axiom queries. The solver reaches
1,245 modules with 4,689 queries, including all 33 added
modules with 98 queries and two modified modules with four.
The dossier scan found no whole-word `sorry`, `sorryAx`,
`admit`, `native_decide` or `axiom`. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
self-test accepted seven synthetic fixtures and rejected 64.
Python syntax, local links in the reports and this section,
TeX braces, displays and environments and diff whitespace
were checked. None of these checks establishes elaboration
or the actual axiom dependencies.

**No fresh Lean log exists for this tranche.** The required
24 GiB cap exceeds half the 32,386,536 KiB of physical RAM
on nibbles. Available memory was also below 28 GiB. No
Lean build or installation was started. On bakkie run the
fresh dossier driver on the exact head with the repository's
`lean` directory as its argument. It uses
`lean --trust=0 -M 49152`. Preserve the commit, plain log
and exit code. Inspect diagnostics and kernel replay and run
`python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG` from the dossier.
Require every report to use only `propext`, `Classical.choice`
and `Quot.sound`. Inspect `walk_eq`, `roll_eq`, `checked`,
`fee_exact`, `drain_eq`, `finish_eq`, `scan_named`,
`capture_eq`, `read_eq`, `pairedLink_named`, `paired_peak`,
`header_named` and `decision_solver` in particular.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[optimization report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) are updated.
The [PDF](preprints/general-urm-treewidth/paper.pdf) awaits
regeneration on bakkie.

## Successor from 4a4d1264533a (math-formalize72-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
On nibbles I fetched the branch and PR refs, reset the designated
`math-formalize72-197` worktree to
`4a4d1264533a7368ca43339eb517668282e8c691` and confirmed a clean
start. Pushed the checkpoints below to
`research/general-urm-treewidth-ethtight`. The branch and PR refs
both reached `a37592a86771922892d70616102f9dac653b0549`.
GitHub showed [PR #197](https://github.com/derekblair/math-proofs/pull/197)
open and draft there.

### What the new drafts cover

- [Construct the unary prefix](research/reports/2026-11-29-general-urm-treewidth/URMDirectSourceTag.lean)
  from $t$ supplied marks and the bare named bits of length
  $L$. With $b=t+1$, the split returns the same bits with free
  length $h=\max(f,b)$ from initial free length $f$. Fork
  $q$ supplied vertex marks. Use one copy for fuel and
  [halve](research/reports/2026-11-29-general-urm-treewidth/URMDirectSourceBinary.lean) the other copy after
  appending a stop. The [parity pass](research/reports/2026-11-29-general-urm-treewidth/URMDirectSourceHalf.lean)
  reads one bit at a time. Each second mark triggers a separate
  push. From the initial quotient stop the [two heads](research/reports/2026-11-29-general-urm-treewidth/URMDirectSourceHalfSpace.lean)
  grow by at most $\lfloor n/2\rfloor$ on $n$ marks, with
  arbitrary suffix and free lists. For $k\ge n$ fuel marks,
  the halving loop and fuel disposal fit $3k+20n+4$. Reverse
  the parity bits for the endpoint word, with one zero at $q=0$. The [two sources](research/reports/2026-11-29-general-urm-treewidth/URMDirectSource.lean)
  use at most $64(t+q+1)$ units. Their [samples](research/reports/2026-11-29-general-urm-treewidth/URMDirectSourceSpace.lean)
  fit $L+f+2t+11q+5$ cells.
- [Scan the named preorder](research/reports/2026-11-29-general-urm-treewidth/URMPreorderStep.lean)
  with a head each for input, reversed output, active bank and
  pending banks. Put $P=b(1+v)$ for a [bank](research/reports/2026-11-29-general-urm-treewidth/URMPreorderBank.lean)
  of live flags and $v$-bit names, $v=1+\lfloor\log_2 q\rfloor$
  with $v=1$ at zero. [Emit addresses](research/reports/2026-11-29-general-urm-treewidth/URMPreorderBits.lean)
  before descending. Save the current bank at a join. Restore
  the top bank at a leaf or stop if none waits. The [prefix
  induction](research/reports/2026-11-29-general-urm-treewidth/URMPreorderPrefix.lean) includes the caller's
  return and the actual stale contents left by the first child.
  Reading the [active bank](research/reports/2026-11-29-general-urm-treewidth/URMPreorderDevice.lean) at each
  visit, decoding it and overwriting it costs $5P$ besides $2P$
  for initialization. A final [turn](research/reports/2026-11-29-general-urm-treewidth/URMPreorderTurn.lean)
  writes directly onto the spent input above the dense suffix.
- With $X$ named prefix bits, $Y$ outline bits, $D$ dense
  bits, $N$ nodes, $U$ joins, $G$ gates, $J$ probes and $C$
  addresses the work through delivery is
  $2X+N+G+4J+7Y+C+5UP+2P+5NP+1$. For initial saved free
  length $g$ the [four-head peak](research/reports/2026-11-29-general-urm-treewidth/URMPreorderFile.lean)
  is $P+Y+D+\max(X+h,Y)+\max(g,rP)$. Here $r$ is zero at
  leaves, unchanged at unary nodes and $\max(1+r_L,r_R)$
  at joins. The final stop attains the bound. The [dispatch
  cases](research/reports/2026-11-29-general-urm-treewidth/URMPreorderActions.lean) pay for [individual
  moves](research/reports/2026-11-29-general-urm-treewidth/URMPreorderMotion.lean) at two units each, with
  one [path per head](research/reports/2026-11-29-general-urm-treewidth/URMPreorderTracks.lean). At any
  [paid split](research/reports/2026-11-29-general-urm-treewidth/URMPreorderInterior.lean) of those paths the
  remaining moves cannot decrease extent. The [interior
  estimate](research/reports/2026-11-29-general-urm-treewidth/URMDirectFrontMotion.lean) uses the next
  boundary even for independent pauses on different heads.
- The [expanded controller](research/reports/2026-11-29-general-urm-treewidth/URMDirectFront.lean)
  uses the generated clock and the allocator output on the
  actual split remainder. [Link](research/reports/2026-11-29-general-urm-treewidth/URMDirectFrontLink.lean)
  the returned archive and suffix. Both [walks](research/reports/2026-11-29-general-urm-treewidth/URMDecisionFront.lean)
  preserve the halt state and grouped count $j+2N$. The
  allocator dispatches are already charged in delivery.
  Put $K=\mathrm{ceiling}(e,t,L+B+2)$. Choose $e$ to
  cover earlier time and space and the [reserve](research/reports/2026-11-29-general-urm-treewidth/URMPreorderNamed.lean)
  $F=NP+P+(3P+2b+2v)$ for saved and active heads, two banks,
  serialization, both buses and both names. Above allocation
  $A=X+G+J+Y$, delivery adds at most $7A+N+10F+1$. The total
  fits $455K+7K+K+10K+1+128K+18(K+1)+3=619K+22$.
  [Sum](research/reports/2026-11-29-general-urm-treewidth/URMDirectFrontSpace.lean) the source, split,
  allocator with registers and clock observations for at most
  $28K+9+3f+g$. [Keep the earlier observations](research/reports/2026-11-29-general-urm-treewidth/URMDecisionFrontSpace.lean)
  too for $513K+32+4f+g$, counting the input four times.
  [Ten additional degrees](research/reports/2026-11-29-general-urm-treewidth/URMDecisionCombined.lean)
  still suffice in the [solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
  before external free lengths. Allow $F_0$ separately for
  dirty writer heads.

**Open.** Full uniform bit time and global peak storage remain
open. This route assumes marker heads, typed dimensions and fixed
layouts. It does not derive markers from an external encoding.
Routing between successive quotient heads remains open. Bank
decoding, comparison and switch circuits still have grouped
charges. The per-head paths do not schedule the
internal wires. Label stacks, remaining field decoding, endpoint
lists, trial callbacks, other stacks, frame transfers, consumer,
guard and filter scratch, routing, circuit and controller
generation, fan-out and work behind a unit per visit remain.
The separate retained-table sweep assumes supplied tables.

| Pushed checkpoints | Scope |
|---|---|
| `46f287192b`, `1a3b03e253`, `7b7ecd0f49` | Bank frames, address emission, prefix induction, turn and initial replay |
| `db8fc57726`, `e34a66b720`, `dc8a4d55f0` | Marker conversion, active bank and connection to the controller |
| `47a2a1a27e`, `024b2f20a6`, `182a523a29` | Both walks, joint estimates, four projected paths and interior cuts |
| `bc301a3aaa`, `fd995e9923`, `5634d5b961` | Explicit reductions and qualification of the decoder, unary markers, initialization and cell count |
| `ad663b953e`, `8cef4222cd`, `dd0f3a9cb4` | Per-dispatch movement check, split observation, parity pass and halving replay |
| `eeeaace4ce`, `21503cd325`, `a37592a867` | Paper source and both reports |

### Finite checks on nibbles

**All 100 Python driver programs exited zero with bytecode
disabled.** The 97 unchanged programs ran in a batch of at
most two at a time. The three new replays ran separately.
The list of successful runs matches the final driver. Only the
module docstring of the marker replay changed after its run.

The [marker replay](research/reports/2026-11-29-general-urm-treewidth/urm-source-audit.py)
checked 17,577 placements and splits with 58,218 overwritten
cells across 17,298 dirty cases. For 267 counts through 2,049,
including zero, it used 1,907 halving passes, 46,654 pushes
and 1,519,256 units. The [halving replay](research/reports/2026-11-29-general-urm-treewidth/urm-halving-audit.py)
checked 57,411 passes including 57,156 with stale cells. It
followed 540,891 reads and 228,228 writes with 110,298
overwrites, for 2,079,129 units. It compared both free lists,
the quotient, parity, suffix and cost, checking extent and
work after each move. The [preorder replay](research/reports/2026-11-29-general-urm-treewidth/urm-preorder-audit.py)
checked 1,023 address buses and sampled extent after each
push and pop. It checked the charge per dispatch and the
movement count on each head.

| Preorder inputs | Nodes | Joins | Saved bits | Moves before turn, including load | Four-head peak |
|---|---:|---:|---:|---:|---:|
| 166 normalized trees | 2,188 | 4 | 64 | 113,238 | 1,357 |
| 1,944 nested cases | 42,282 | 7,290 | 71,280 | 1,303,506 | 1,140 |
| 13 producer fixtures | 129 | 4 | 36 | 4,098 | 388 |
| 9 named builds | 78 | 4 | 32 | 2,079 | 222 |

All 2,673 nested saves in the synthetic set differed from the
preceding pending bank. Maximum depth was eight. The peak
matched the formula, including 1,728 cases with initial stale
cells. Across the 13 fixtures, delivery through one turn cost
22,316 including 6,526 for the active bank. Add 1,997 for
the sources and 561 for the clock to get 24,874 instead of
19,019 for the two-turn setup. This brings the modeled sum to
8,065,438,894. On nine builds the corresponding cost was
$10{,}301+1{,}238+387=11{,}926$. The largest sums of source,
split, four-head, register and clock observations were
1,001 and 599 cells respectively.

The nine builds gave 624 expanded steps, 156 grouped dispatches,
18,831 description bits and 91,949 program bits. Across 26
requests the interpreter took 140 transitions. The 11 rank and
unrank round trips, 40 exclusion probes and four rejections
agreed with enumeration. These comparisons share earlier Python
circuits and the interpreter.

### Static checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed `bash -n`.
All 1,273 dossier modules occur once, with 1,786 local imports
in dependency order and 4,813 distinct axiom queries. The solver
reaches 1,212 modules and 4,591 queries. These include 26 new
modules with 97 queries and two modified modules with five.
The whole-word scan found no `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom`. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
self-test accepted seven synthetic fixtures and rejected 64.
Python syntax, local document links, TeX braces, displays and
environments and diff whitespace were checked.

**No fresh Lean log exists for this tranche.** On nibbles
the required 24 GiB cap exceeds half of the 32,386,536 KiB of
physical memory. Available memory was also below 28 GiB.
No Lean build or installation was started. On bakkie the
coordinator should run the fresh dossier driver with the
repository's `lean` directory as argument, using
`lean --trust=0 -M 49152`. Save the exact commit, plain log
and exit code. Check the diagnostics and kernel replay.
From the dossier run `python3 -B urm-repair-log.py LOG`
and `python3 -B urm-repair-log.py --all LOG`. Require every
axiom report to use only `propext`, `Classical.choice` and
`Quot.sound`. In particular inspect `run_prefix`, `cycle_eq`,
`file_peak`, `deliver_named`, `checked_input`, `walk_eq`, `pass_bound`,
`sweep_eq`, `generate_eq`, `scan_named`, `linked_named`, `front_named`,
`front_space` and `decision_solver`.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[optimization report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) are updated.
The [PDF](preprints/general-urm-treewidth/paper.pdf) awaits
a coordinator rebuild on bakkie.

## Successor from 02967471e858 (math-formalize71-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
Fetched the branch and PR refs on nibbles, reset the designated
worktree to `02967471e858e785ac4e56413ceb0ebeb308f577` and
confirmed a clean start. Pushed checkpoints to
`research/general-urm-treewidth-ethtight`. Both remote refs
matched `95a12f8626c8dc85787d014f908d06c8fcf524f3` after the
raw collector changes. GitHub showed [PR #197](https://github.com/derekblair/math-proofs/pull/197)
open and draft at that checkpoint.

### New draft statements

- [Address output](research/reports/2026-11-29-general-urm-treewidth/URMAllocationStamp.lean)
  inspects the slot bus through the first hit or exhaustion.
  The [stack writer](research/reports/2026-11-29-general-urm-treewidth/URMAllocationStack.lean)
  pushes header and endpoint bits on the same head,
  visiting the right child first at a join. It [agrees](research/reports/2026-11-29-general-urm-treewidth/URMAllocationStackCost.lean)
  with preorder translation above any suffix. For $G$ gates,
  $J$ probes, $Y$ outline bits and $C$ addresses it costs
  $G+4J+2Y+C$ after parsing, with $C\le Y$. At [pushes
  and address scans](research/reports/2026-11-29-general-urm-treewidth/URMAllocationStampTree.lean)
  reserve the initial live length plus the larger of $Y$ and
  the initial free length, plus $t+1$ for the current bus.
- [Fork the vertex count](research/reports/2026-11-29-general-urm-treewidth/URMDirectSetupClock.lean)
  from a supplied little-endian head of $v$ bits, including
  one at zero. Preserve the word and produce $v$ clock marks
  in $8v+3$ steps for $18v+3$ units and $4v$ cells.
  [Two turns](research/reports/2026-11-29-general-urm-treewidth/URMDirectSetupTape.lean)
  place the outline on the dense suffix of length $D$ in
  $4Y+2$ steps for $10Y+2$ units. The peak for source, scratch
  and destination free lengths $f,g,h$ is
  $Y+f+\max(g,Y)+D+\max(h,Y)$. Both peaks are attained.
- [Preparation](research/reports/2026-11-29-general-urm-treewidth/URMDirectSetup.lean)
  feeds these outputs into the [expanded controller](research/reports/2026-11-29-general-urm-treewidth/URMDirectSetupRun.lean).
  The linker reads the returned suffix and archive. The
  [prepared walks](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSetup.lean)
  agree on the halt state and grouped count $j+2N$. The
  $19I$ observation index remains external. Keeping input
  reads, the increment is $(3J+2Y+C)+(9Y+2)+(18v+3)$.
  With earlier joint ceiling $K$ and $v\le K+1$, the
  [joint estimate](research/reports/2026-11-29-general-urm-treewidth/URMDecisionCombined.lean)
  uses $455K+12K+18(K+1)+5=485K+23$, still within ten
  additional degrees.
- [Follow nested calls](research/reports/2026-11-29-general-urm-treewidth/URMDirectEmitGroups.lean)
  through trial skips, rows and group seals. Write five
  stops onto the old free sides and reuse the empty plain
  head for [both field reversals](research/reports/2026-11-29-general-urm-treewidth/URMDirectEmitFields.lean).
  A [row](research/reports/2026-11-29-general-urm-treewidth/URMDirectEmitPass.lean)
  with key and seed lengths $x,y$ uses $17x+13y+18$ units.
  Opening a group costs two and closing one with $i$ items
  costs $7i+9$. Bank work $Z$ plus initial free total $F$
  covers the [emission samples](research/reports/2026-11-29-general-urm-treewidth/URMDirectEmitPath.lean)
  outside the live archive and bounds the outgoing free total.
- The [five transfers](research/reports/2026-11-29-general-urm-treewidth/URMDirectSettlementChain.lean)
  return seven free lists. A [read path](research/reports/2026-11-29-general-urm-treewidth/URMFramePilePath.lean)
  pops the marker and each key bit according to the frame
  reader. Each step preserves the full head extent. The
  [pile run](research/reports/2026-11-29-general-urm-treewidth/URMFramePileRun.lean)
  returns the same table, slots and charges as the raw collector.
  After the stop, the spent bits are in reverse order on the
  free side. For archive length $A$, work $P$ and
  initial free total $F_0$, [maintain](research/reports/2026-11-29-general-urm-treewidth/URMDirectCarry.lean)
  $2A+F\le P+F_0$. The [close](research/reports/2026-11-29-general-urm-treewidth/URMDirectEmitClose.lean)
  restores the invariant. The running bound $P+A+F_0$ carries
  through [both children and the parent](research/reports/2026-11-29-general-urm-treewidth/URMDirectCarryTree.lean).
  The [last release](research/reports/2026-11-29-general-urm-treewidth/URMDirectCarryRelease.lean)
  uses the plain head again. The released bill plus $F_0$
  covers the path, including idle heads at marker tests.
- The [solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
  includes both runs, the slot bound and writer replay.
  The selected space estimate sums allocation plus $t+1$,
  both setup samples, the direct observation, the larger of
  the live settlement sum and writer bill, and the larger
  controller sample. Allow the incoming input free length
  separately and add $F_0$ for dirty writer heads.

**Open.** Full uniform bit time and global peak storage remain
open in Lean. Parsing the named tree, bank lookup and update,
keeping addresses and banks across recursive calls, the unary
prefix and obtaining the binary count still need implementations
or bounds. Typed dimensions, labels, endpoints, trial continuations
and grouped callbacks remain. The writer tracks input pops
during collection. The consumer's internal scratch, other
frame interiors, guards, filters, shared scratch,
routing, constant and circuit generation, wiring, fan-out and
the work behind a unit per candidate remain outside these bounds.

| Pushed checkpoints | Scope |
|---|---|
| `d34e75cc29`, `67161f6941`, `5e7ad7d013` | Returning writer heads, invariant through joins and release, clock and two turns |
| `39d992bb71`, `ecb7240585` | Qualify frame marks, serial duplication and sequential input reads in earlier dependencies |
| `c59920c09b`, `2c33450a38` | Prepared interpreter, joint bounds, nested writes and reuse of the plain head |
| `6e1db26aef`, `bc21a81d5c` | Writer and input replays through both walks |
| `51aa632d7b`, `8923c3dee3`, `58cd3bd449` | Slot writing, address pauses, solver integration, expanded audit and proof adjustments |
| `a58b54eec3`, `f1e3ba510f` | Paper source and both reports |
| `f6e65a1714`, `95a12f8626` | Interim receipt, raw collector pop paths and frame replay |

### Finite checks on nibbles

**All 97 Python driver programs exited zero with bytecode disabled.**
The 94 prior programs ran in a batch of at most two at a time.
Their names and the three additions below match the full driver
list. The earlier expanded controller replay again covered
621,000 synthetic steps and 1,206 allocated steps with maximum
local charge 15.

| New replay | Observations |
|---|---|
| [Writer](research/reports/2026-11-29-general-urm-treewidth/urm-carry-audit.py) | 8,192 synthetic trees with 32,768 closes and 917,504 marker tests per mode. The 13 fixtures gave 129 closes, 2,164 groups, 2,042 rows and 237,808 tests per mode |
| [Slot output](research/reports/2026-11-29-general-urm-treewidth/urm-stamp-audit.py) | 122,640 address cases including empty, absent and multiple hits. 166 translations with 2,188 nodes, 60 holes filled, four joins, 2,564 calls, 5,732 probes, 15,184 outline bits and 375,280 units after parsing |
| [Setup and both walks](research/reports/2026-11-29-general-urm-treewidth/urm-setup-audit.py) | 29,760 placements including 29,295 with stale cells, 435,840 steps and 75,840 overwrites. 617 dimensions through boundaries at $2^{128}$ with 215,475 fork steps, 232,134 placement steps and 115,450 expanded controller steps |

Loading completed banks, tracing nested writes and sharing
the plain head gave identical piles, descriptions and charges.
On 13 fixtures the three runs produced 152,043 description
bits for 5,287,671 writer units each. Nested writes changed
the stale item lists at 80 closes. Sharing the plain head
changed its stale list at 48. This version overwrote 289,597
stale cells in field transfers, 58,805 at settlement and
26,622 at release. The maximum sampled extent was 306,557.
The frame reader consumed 79,328 key bits and 2,171 markers,
including 129 stops, with constant extent at each pop. The
returned free lists matched. Another 1,533 piles with
externally supplied key lengths included empty keys.

On those fixtures the stack writer used 7,866 gates, 264 probes,
726 output bits and 132 calls for 10,506 units. Add 666 reads,
7,286 for the two turns and 561 for the clock. Setup rose
from 9,522 to 19,019, bringing the modeled sum to 8,065,433,039.
The maximum combined fork and two-turn sample was 483. On nine
named builds setup rose from 3,862 to 8,957. The corresponding
sample was 274. The 156 grouped dispatches produced 18,831
description bits and 91,949 program bits. Across 26 requests
and 140 interpreter transitions, enumeration agreed on eleven
rank and unrank round trips, 40 exclusion probes and four
rejections. These checks share earlier Python routines.

### Static checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed `bash -n`. All 1,247 Lean
modules appear once and all 1,745 local imports precede their
uses. There are 4,715 distinct axiom queries. The solver reaches
1,186 modules and 4,493 queries, including all 21 additions
with 75 queries and 26 modified modules with 93 queries.
The 25 earlier repairs retain their 363-module closure and
1,785 queries. The whole-word scan found no `sorry`, `sorryAx`,
`admit`, `native_decide` or `axiom`. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
accepted seven synthetic fixtures and rejected 64. Python
parsing, local document links, TeX braces, environments and
displays, and diff whitespace were checked.

**No fresh Lean log exists for this tranche.** The required
24 GiB cap exceeds half of the 32,386,536 KiB physical RAM
on nibbles. Available memory was also below 28 GiB. No Lean
build or installation was started. On bakkie run the fresh
dossier driver with the repository's `lean` directory as
argument and `lean --trust=0 -M 49152`. Save the commit,
plain log and exit status. Check diagnostics and kernel replay.
Run `python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG` from the dossier.
Require every axiom report to use only `propext`,
`Classical.choice` and `Quot.sound`. Inspect `writeTree_eq`,
`fits_root`, `prepare_named`, `linked_named`, `emit_path`,
`nested_paid`, `drains_pile`, `closing_paid`, `replay_input`,
`prepared_eq`, `controlled_named`,
`combined_le` and `decision_solver` in particular.

The [paper source](preprints/general-urm-treewidth/paper.tex),
[optimization report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
awaits a coordinator rebuild on bakkie.

## Successor from 7ff3e4875d32 (math-formalize70-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
Fetched the branch and PR on nibbles, reset the designated
worktree to `7ff3e4875d32091fa1d3012555b8836f614ce5c5` and
confirmed a clean start. All checkpoints were pushed to
`research/general-urm-treewidth-ethtight`. Both remote refs
matched `1242df24ab8006cb4e80432c1828aa381376a318` at the
source and documentation checkpoint. GitHub showed
[PR #197](https://github.com/derekblair/math-proofs/pull/197)
open and draft at that commit.

### New draft statements

- The [controller](research/reports/2026-11-29-general-urm-treewidth/URMDirectControl.lean)
  takes the actual slotted preorder stream from the allocator.
  Save unary tags including their terminators in marked segments.
  For edges, save the endpoint words in another segment with a
  [shuttled clock](research/reports/2026-11-29-general-urm-treewidth/URMDirectSave.lean).
  The five return codes handle the final stop, either side
  of a join, an edge and a single slot. [Restore](research/reports/2026-11-29-general-urm-treewidth/URMDirectPrefix.lean)
  the caller's stack and clock, leaving the exact input suffix.
  With the final stop an $N$-node outline takes $2N$ dispatches.
- [Callbacks](research/reports/2026-11-29-general-urm-treewidth/URMDirectCallbacks.lean)
  take the returned fields and handle arity writes, child
  production, parking, recovery and layer calls. The [fold](research/reports/2026-11-29-general-urm-treewidth/URMDirectReturn.lean)
  recovers the old archive including its cost, the packed
  table, clocks, waiting suffix and client bill. [Linking](research/reports/2026-11-29-general-urm-treewidth/URMDirectControlled.lean)
  reads the dense data at the returned suffix and preserves
  the full named result.
- The [expanded steps](research/reports/2026-11-29-general-urm-treewidth/URMDirectFine.lean)
  use at most 15 local units each, excluding callbacks. Count
  four units for the initial stop and six to remove it. With
  $T$ tag bits and endpoint width $v$, add six for a leaf, 26
  for a join, $14T+34$ for a single slot and $14T+38v+33$ for
  an edge. The [partial meter](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineSpace.lean)
  including initialization fits 19 times the slotted outline
  length. With $I$ the full slotted input length, sampling at
  $19I$ steps [agrees with dispatch](research/reports/2026-11-29-general-urm-treewidth/URMDirectFineResult.lean)
  on valid named inputs. The index is external. At every pause
  $2+3I+v$ covers stack, unread input, two clock sides, partial
  fields, saved names and reserves for return codes.
- [Reload the recovered tags](research/reports/2026-11-29-general-urm-treewidth/URMDirectTags.lean)
  per edge or forget row. Carry both reversal heads including
  stale bits and the preserved source. Each outer fork costs
  $18T+3$ with at most $4T$ cells at its elementary pauses.
  Keep the second fork for take and skip. The [combined charges](research/reports/2026-11-29-general-urm-treewidth/URMWireTree.lean)
  fit $252W+108$ per edge pair and $89W+30$ per forget, still
  within two frame payments.
- [Both waiting moves](research/reports/2026-11-29-general-urm-treewidth/URMDirectMoves.lean)
  now enter the [direct observation](research/reports/2026-11-29-general-urm-treewidth/URMDirectObserve.lean).
  Keep the spare slot tape, the old stack and, on recovery,
  the right result. The active allowance above the old stack
  still suffices. At [writer settlement](research/reports/2026-11-29-general-urm-treewidth/URMDirectSettlement.lean)
  count the incoming archive, five bank tapes, both seals,
  both successive archive outputs and the plain pile. For
  maximum $H$ and current archive length $A$ carry $2H\le11A$
  and $2A\le\mathrm{cost}$. Release on $L$ bits has $A=2L+1$
  and adds $7L+3$. Thus $H$ fits the [writer charge](research/reports/2026-11-29-general-urm-treewidth/URMDirectSettlementInput.lean).
  The [five transfers](research/reports/2026-11-29-general-urm-treewidth/URMDirectSettlementChain.lean)
  of one close also cover stale cells on seven heads at marker
  boundaries after adding their incoming free lengths.
- The [controlled interpreter](research/reports/2026-11-29-general-urm-treewidth/URMDecisionController.lean)
  keeps the grouped handoff and counts $2N$ more dispatches
  beside the old interpreter count. Either walk preserves its
  halt state. Slot allocation occurs in either branch of the
  invoice. Allocation, local control and dispatches add at
  most 22 times the earlier bill. The [joint estimate](research/reports/2026-11-29-general-urm-treewidth/URMDecisionCombined.lean)
  uses $433+22=455$ and ten extra degrees above the larger
  prior work and space degree. The [solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
  includes the expanded comparison, controlled result and a
  bound on the sum of the direct observation, $H$ and the
  larger of the grouped and expanded controller samples,
  with $|f|$ extra cells for the incoming free side.

**Open.** The input still has a unary prefix and typed dimensions.
Slot translation and endpoint clock initialization need physical
realizations. The controller still calls grouped clients. Typed
labels and their stack, slot and endpoint decoding, endpoint
lists, trial continuations, other transfers, routing, constant
and circuit generation, fan-out and a unit per candidate leave
bit work open. The live settlement maximum does not bound incoming
free lengths across nodes. Remaining frame interiors, guard and
filter scratch, writing before settlement, other stacks and
reuse across phases need bounds. The full uniform bit-time
proof and global peak storage remain open in Lean.

| Pushed checkpoints | Scope |
|---|---|
| `74b224887f`, `f9dc79927f` | Waiting transfers, saving fields, guard reloads and live settlement bounds |
| `c792925b1f`, `dc3f9f5d73`, `4f8c0371d7` | Controller, seven writer heads, callbacks, return stack and linker |
| `6ac097e97f`, `c5be34d3e6`, `d610afb8f4` | Both walks, step expansion, controller replay and joint observations |
| `a1746f3e0a`, `5d0ab09e6e`, `14d23eb60a` | Step replay, both reports and paper source |
| `a728b307a0`, `1242df24ab` | Path parameter correction, partial meter, stale-head checks and documentation |

### Finite checks on nibbles

**All 94 Python driver programs exited zero with bytecode disabled.**
The 91 prior driver names matched the recorded batch of at most
two concurrent programs. The three additions ran separately.
The direct harness accepts a controller callback and retains
the original traversal by default.

| New replay | Observations |
|---|---|
| [Dispatch](research/reports/2026-11-29-general-urm-treewidth/urm-control-audit.py) | 9,252 synthetic traversals with 129,528 dispatches, 338,616 consumed bits and 4,952,232 local units. The same controller drove the writer on 13 fixtures and both walks on nine named inputs |
| [Expanded steps](research/reports/2026-11-29-general-urm-treewidth/urm-fine-audit.py) | All callbacks, suffixes and final bills matched. Storage never increased in 621,000 synthetic steps and 1,206 steps on 13 allocated inputs. Maximum local charge 15 |
| [Transfers](research/reports/2026-11-29-general-urm-treewidth/urm-settlement-audit.py) | 837 synthetic two-level joins, 4,185 closes and 3,348 waiting passes including 1,116 empty. Seven heads on the 13 fixtures gave 645 transfers, 237,808 marker tests and 1,755 writes reusing stale cells. Archive, pile and work agreed at all 129 closes |

The 13 fixtures reproduced 79,774 packed and 152,043 description
bits. The controller consumed 726 outline bits, with maximum
stack length 169. Add 9,522 for allocation, 9,960 for control,
258 dispatches and 137,214 for 1,788 outer forks including
1,724 repeat uses to the previous 8,065,266,588. This gives
8,065,423,542 modeled units. The maximum waiting stack,
moving sample and live settlement sum were 439, 3,048 and
470,009 cells respectively. These maxima are independent.

On nine named inputs, 78 nodes yielded 18,831 description bits
and 91,949 program bits. The nine builds used 156 dispatches,
5,249 control units, 3,862 allocation units and 15,744 units for
298 outer forks. Each fixture reused its streams. Across 26
requests there were 156 channels, 62 solves and 140 interpreter
transitions. Enumeration agreed on 11 rank and unrank round
trips and all 40 probes. Four requests were rejected. The
checks share framing, trial, normalization, circuit and
interpreter routines. They are finite comparisons only.

### Static checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed `bash -n`. All 1,226 Lean
modules appear once and all 1,710 local imports precede their
uses. The 4,638 axiom queries are distinct. The solver reaches
1,165 modules and 4,416 queries, including all 27 new modules
with 83 queries and seven changed modules with 24 queries.
The 25 earlier repairs retain the same 363-module closure
and 1,785 queries. The whole-word source scan found no
`sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`.
The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py) accepted seven
synthetic fixtures and rejected 64. Python parsing, added local
links, TeX braces, displays and environments, and diff whitespace
were checked.

**No fresh Lean log exists for this tranche.** Nibbles has
32,386,536 KiB physical memory. The required 24 GiB cap exceeded
the half-RAM limit and available memory was below 28 GiB. No
Lean build or installation was started. On bakkie run the
fresh dossier driver with the repository's `lean` directory
as its argument and `lean --trust=0 -M 49152`. Save the exact
commit, plain log and exit status. Inspect kernel replay and
diagnostics. Run `python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG` in the dossier.
Require all axiom reports to be subsets of `propext`,
`Classical.choice` and `Quot.sound`. Check in particular
`tagPass_eq`, `settlement_chain`, `settlement_le`, `observe_named`,
`fold_writer`, `execute_named`, `outline_charge`, `agrees_named`,
`controlled_named`, `combined_le` and `decision_solver`.

The [paper source](preprints/general-urm-treewidth/paper.tex),
[optimization report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) are updated. The
[PDF](preprints/general-urm-treewidth/paper.pdf) awaits a
coordinator rebuild on bakkie.

## Successor from 9c22b08f837b (math-formalize69-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
Fetched the PR and branch on nibbles and reset the designated
worktree to `9c22b08f837b23d8d9dda89f8a84b896713bec89`.
The worktree was clean before editing. All checkpoints went to
`research/general-urm-treewidth-ethtight`. GitHub reported
[PR #197](https://github.com/derekblair/math-proofs/pull/197)
open and draft at Lean checkpoint
`e5285a1b6a38d5ba697eb3eef237d5f9c3b1d781`.
Both remote refs then matched the paper and report checkpoint
`5bb17a737b4508060bac2338cdffde27795ebf4b`.

### What the drafts now connect

The [direct producer](research/reports/2026-11-29-general-urm-treewidth/URMDirectInput.lean) takes typed dimensions
and the named input with the extra unary prefix. It builds its
own child tables. The [new execution](research/reports/2026-11-29-general-urm-treewidth/URMDecisionThrough.lean)
sends the resulting program to the six transfers and runs the
decision interpreter. The [solver statement](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
includes its halt state, transition count and a common upper bound
on the returned meter plus the count. The earlier sweep with
supplied tables remains a separate observation.

- On the [return pass](research/reports/2026-11-29-general-urm-treewidth/URMDirectBack.lean), read the deposited key
  to [recover the trial state](research/reports/2026-11-29-general-urm-treewidth/URMDirectKey.lean). Reuse the
  returned table and clock. The [nested passes](research/reports/2026-11-29-general-urm-treewidth/URMDirectPair.lean)
  preserve empty groups. Stamp the actual key, run the filter
  even at occupied insertion slots and [pop its admitted bits](research/reports/2026-11-29-general-urm-treewidth/URMDirectPop.lean)
  in the writer. [Child forks](research/reports/2026-11-29-general-urm-treewidth/URMReloadPorts.lean) keep the source
  and both reversal heads, including stale cells, from measurement
  through every proposal. The [sweep](research/reports/2026-11-29-general-urm-treewidth/URMReloadSweep.lean) retains
  its former tally. Fork work was already included.
- [Edge](research/reports/2026-11-29-general-urm-treewidth/URMWireEdge.lean) and [forget](research/reports/2026-11-29-general-urm-treewidth/URMWireForget.lean) guards
  read unary slot tags and payloads. Take and skip use distinct
  tag copies and the restored payload. The [charges](research/reports/2026-11-29-general-urm-treewidth/URMWireCost.lean)
  fit $234W+105$ per pair of edge decisions and $80W+27$ per
  forget for a payload of length $W$. [Typed continuations](research/reports/2026-11-29-general-urm-treewidth/URMWireSpool.lean)
  consume the new masks and decisions.
- [Settle each bank](research/reports/2026-11-29-general-urm-treewidth/URMDirectClose.lean) once. The raw pile
  supplies the next table via renewed frame pops and insertion
  probes. During the [tree traversal](research/reports/2026-11-29-general-urm-treewidth/URMDirectTree.lean) move
  left tables onto a [shared bit stack](research/reports/2026-11-29-general-urm-treewidth/URMDirectPark.lean)
  across right calls. Recover the left rows in order and
  return the old suffix. The [archive equality](research/reports/2026-11-29-general-urm-treewidth/URMDirectArchive.lean)
  includes work. The released archive enters the tape linker.
- [Allow](research/reports/2026-11-29-general-urm-treewidth/URMDirectBudget.lean) one frame account for the
  earlier scans and guards alongside admission, one for
  edge and forget scans and raw collection, and [two](research/reports/2026-11-29-general-urm-treewidth/URMDirectDelay.lean)
  for the waiting stack. One was already in the earlier
  estimate. The [combined factor](research/reports/2026-11-29-general-urm-treewidth/URMDecisionDirect.lean)
  is $1+34+(395+3)=433\le21^2$, still adding ten degrees.
  The substitution at delivery counts one transition for
  production. The meter adds traversal, writer, operand,
  job, table, terminal and handoff counters to the interpreter
  charges, including session arithmetic.
- Retain marked sources during [dimension setup](research/reports/2026-11-29-general-urm-treewidth/URMInsideSetup.lean)
  with $39b+6$ other cells. At [compatibility inspection](research/reports/2026-11-29-general-urm-treewidth/URMInsidePair.lean)
  allow $H_L+H_R+36b$ beyond the two deliveries. The previous
  $2U+1$ allowance still suffices. Use a maximum across setup
  and later observations. For the [direct estimate](research/reports/2026-11-29-general-urm-treewidth/URMDirectObserve.lean)
  include the [returned waiting maximum](research/reports/2026-11-29-general-urm-treewidth/URMDirectTrail.lean)
  beside the selected readers, with the frame and deposited
  key for edge and forget. For $d$ the maximum number of
  right descents through joins on a path, the result using
  the notation of tranche 68 is
  $|x|+|f|+d(1+S(K+1))+4b+2(F+U)+1$. The observer uses
  canonical table bits determined by the tree. Since $d\le D$,
  the solver can use the same storage degree.

**Open.** Production still uses grouped calls and typed dimensions.
A physical traversal controller, tag generation and countdown
reloads, list links, routing and reuse of delivered copies,
typed trial operations and complete controller and circuit
generation remain open. A unit per candidate leaves work
unmeasured. Other transfers, stack operations, constants,
wiring and fan-out still need bounds. The space estimates
omit parts of the frame operations, working storage of the
guards, filters and writer, scratch across stages and the
control stack. Global peak storage and a complete uniform
bit-time proof remain open in Lean.

| Pushed checkpoints | Scope |
|---|---|
| `afc13aaf7f`, `cc53462119`, `0689693411` | Key recovery, head reuse, nested storage, writer inputs, guards and component checks |
| `aad9a4044d`, `d14297d0e4`, `2c9f594fc8` | Setup storage, four nonleaf operations, generation of packed tables |
| `0e48201f6e`, `21f75574b5`, `4feca73371` | Archive and input, solver comparison, direct replay and source review |
| `8d0f41a170`, `ab7ebee2ef`, `9428ced88e`, `11e035e2f3` | Shared waiting stack, charges, replay, paper and reports |
| `4d855af522`, `011e525831`, `e5285a1b6a`, `5bb17a737b` | Full linker result, combined interpreter, inverse checks, direct storage bound and documentation |

### Finite checks on nibbles

**All 91 Python driver programs exited zero with bytecode disabled.**
The previous 86 scripts were unchanged. The first 48 ran in
order, with the remaining 38 run in a separate batch of at most
four concurrent scripts. The five additions ran separately.
The recorded program names matched the driver.

| New replay | Observations |
|---|---|
| [Head reuse](research/reports/2026-11-29-general-urm-treewidth/urm-reload-audit.py) | 5,760 synthetic forks and 66,382 producer forks on 570 sources. The latter included 65,812 repeated uses, 18,193,162 actions and 40,685,682 units already charged |
| [Reader space](research/reports/2026-11-29-general-urm-treewidth/urm-inside-audit.py) | 144 synthetic circuits, 355 producer setups, 1,741 halving passes and 215 compatibility circuits. The retained-table maximum with four-bit tails remained 46,838 cells |
| [Matching guards](research/reports/2026-11-29-general-urm-treewidth/urm-wire-audit.py) | 8,544 synthetic groups including 1,885 coincident pairs. On 13 trees, 988 pairs and 800 forget decisions used 4,953,615 units |
| [Direct writer](research/reports/2026-11-29-general-urm-treewidth/urm-direct-audit.py) | All 129 packed tables and 13 descriptions matched, covering 79,774 and 152,043 bits respectively. Another 567 nested cases exercised two waiting levels over all tails of length at most five |
| [Combined run](research/reports/2026-11-29-general-urm-treewidth/urm-through-audit.py) | Nine named inputs, 78 nodes, 18,831 description bits and 91,949 program bits. Enumeration agreed on 11 rank and unrank round trips and 40 exclusion probes. Four requests were rejected |

The direct writer used 461 admitted packets from 38,541 proposals
and handled 669 empty groups. There were 2,042 raw rows, 81,978
probes, 59 hits and 1,983 misses. Eight waiting passes moved 42
keys and the stack peaked at 439 live bits. The 13-fixture sum
was 1,497,854,347 for the earlier sweep, 4,953,615 for guards,
195,002,892 for the additional frame scans, 6,361,272,445 for
raw and probe frames, 895,618 for waiting and 5,287,671 for
the writer, totaling 8,065,266,588 modeled units.

On the separate nine inputs the interpreter ran 26 requests
over 156 channels, with 62 solves and 140 transitions. Its
483,610,788,378 units include session arithmetic and exclude
production. Each fixture reused its linked streams. These
checks share Python framing, circuits, trials, normalization
and interpreter routines. They do not check a complete
physical trace or Lean elaboration.

### Static checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed `bash -n`. Each of the 1,199 Lean
modules occurs once. All 1,671 local imports precede their
uses. The 4,550 axiom queries are distinct. All 39 new modules
and their 118 queries occur among the 1,138 modules and 4,328
queries reachable from the solver. Four older Lean files
changed. The 25 earlier repair queries have the same 363-module
closure and 1,785 queries. The source scan found zero whole-word
occurrences of `sorry`, `sorryAx`, `admit`, `native_decide`
or `axiom`. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py) accepted seven
synthetic fixtures and rejected 64. Added local links, TeX
balance and diff whitespace were checked.

**No fresh Lean log exists for this tranche.** Nibbles had
32,386,536 KiB of physical memory. The required 24 GiB cap
exceeds the half-RAM limit and available memory was below
28 GiB. No Lean build or installation was started. On bakkie,
run the fresh driver on the final head with
`lean --trust=0 -M 49152`. Save the exact commit, plain
log and exit status. Inspect kernel replay and diagnostics.
Run `python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG` in the dossier.
Require every axiom report to be a subset of `propext`,
`Classical.choice` and `Quot.sound`. Check in particular
`Reload.execute_eq`, `Wire.edge_eq`, `Wire.forget_eq`,
`Direct.build_eq`, `Direct.production_eq`, `Direct.observe_named`,
`direct_meter`, `through_named` and `decision_solver`.

The [paper source](preprints/general-urm-treewidth/paper.tex),
[optimization report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
awaits a coordinator rebuild on bakkie.

## Successor from 9b0a2e0fbd2c (math-formalize68-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
On nibbles, fetch of the branch and PR head followed by the
requested hard reset left the worktree clean at
[9b0a2e0fbd2c034e430420c6fb9a938516d5cd3e](https://github.com/derekblair/math-proofs/commit/9b0a2e0fbd2c034e430420c6fb9a938516d5cd3e).
Checkpoints went to `research/general-urm-treewidth-ethtight`.
GitHub reported [PR #197](https://github.com/derekblair/math-proofs/pull/197)
open and draft at the Lean checkpoint
`1e18ca83b9535a83ea6e7d1043c7533f3801672b`.

### Scope of the new drafts

- [Split](research/reports/2026-11-29-general-urm-treewidth/URMSlotMachine.lean) a single extra unary prefix
  $1^t0$ on the old named input $x$ into an isolated parameter and
  two slot tapes of length $b=t+1$. The [prefix result](research/reports/2026-11-29-general-urm-treewidth/URMSlotPrefix.lean)
  takes $5b$ actions, $10b$ work and $3b$ additional cells. Feed
  the actual suffix to the [decoder](research/reports/2026-11-29-general-urm-treewidth/URMSlotNamed.lean).
  The [postorder traversal](research/reports/2026-11-29-general-urm-treewidth/URMSlotSweep.lean) reuses both
  tapes across all insertion and join scans. The first leaf
  [funds the split](research/reports/2026-11-29-general-urm-treewidth/URMSlotBudget.lean) from the two raw
  passes even if the tree has no proposal groups.
- Recover the [occurrence count](research/reports/2026-11-29-general-urm-treewidth/URMAlignMeter.lean) by
  preserving the payload, saving the first $b$ activity bits,
  dropping another $b(1+w)$ bits and counting strides of $1+3w$.
  This uses the common width $w$ on good rows. [Extend](research/reports/2026-11-29-general-urm-treewidth/URMAlignStart.lean)
  the left activity for the initial counter. On each proposal
  [read masks and old ranks](research/reports/2026-11-29-general-urm-treewidth/URMAlignChild.lean) and
  [route the packet](research/reports/2026-11-29-general-urm-treewidth/URMOfferPorts.lean) from the fetched
  bits. The [serial record inputs](research/reports/2026-11-29-general-urm-treewidth/URMAlignMerge.lean) use
  the left enables for both folds and each side's own enables
  for its old comparison. Only density receives the new pin.
- [Fork the fetched packet](research/reports/2026-11-29-general-urm-treewidth/URMOfferCommit.lean) of $hd$ bits
  before testing. On success, two turns and a fresh marker put
  the retained copy onto the stack. On failure, drain it. The
  [pump](research/reports/2026-11-29-general-urm-treewidth/URMOfferFilter.lean) reserves $28hd+7$ for the fork
  and longer exit. The [filter equalities](research/reports/2026-11-29-general-urm-treewidth/URMAlignFilter.lean)
  preserve the admitted tape and original traffic and controls.
  The [writer comparison](research/reports/2026-11-29-general-urm-treewidth/URMAlignSpool.lean) still needs
  the typed trial context.
- The [combined sweep](research/reports/2026-11-29-general-urm-treewidth/URMAlignRun.lean) gives any sink the
  reference nested folds and returns the exact modeled tally of
  prefix, delivery and complete filters. It includes all rejects
  and occupied insertion slots. The [group factor](research/reports/2026-11-29-general-urm-treewidth/URMAlignCost.lean)
  is $132+43+16+32+1=224$ for loads and tests, dimensions and
  markers, measurement and seeding, routing with packet exits,
  and the original bank and gate charge. The [solver allowance](research/reports/2026-11-29-general-urm-treewidth/URMDecisionAdmission.lean)
  includes the original work, separate compatibility, prefix
  setup, inspection and groups. The factor
  $1+34+(1+5\cdot34+224)=430\le21^2$ adds ten to the work degree.
- The [marked load](research/reports/2026-11-29-general-urm-treewidth/URMPeakClock.lean) allows $2H+b+3w+5W$
  cells beyond its three incoming heads for header and payload
  lengths $H,W$. The [nested pass](research/reports/2026-11-29-general-urm-treewidth/URMPeakNest.lean) includes
  the live frame tapes, [copy interfaces](research/reports/2026-11-29-general-urm-treewidth/URMPeakFrame.lean),
  both sets of reader heads, spare payloads and a compatibility bit.
  Put $K=11b+2+10bw$, $S=(4b+2)^{15b+2}$,
  $F=2+S(K+1)+2b+K^2+14K$ and $U=7(K+1)+2b+4w$.
  [Keep every table](research/reports/2026-11-29-general-urm-treewidth/URMPeakNamed.lean) for $D$ nodes with
  tails of length at most $r$ and initial stale string $f$.
  The selected setup and reader observations fit
  $|x|+|f|+D(1+S(K+1)+r)+4b+2(r+F+U)+1$.
  [Separating](research/reports/2026-11-29-general-urm-treewidth/URMPeakGrowth.lean) $|f|+(D+2)r$ leaves the
  same bound form as measured work. The [solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
  takes the larger of the two degrees. The [statement](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSweep.lean)
  uses the same table supply for both conclusions.

**Open.** The prefix and correct packed tables are supplied.
The decoder retains typed dimensions. The sweep is a separate
observation on the decoded instance. Physical traversal, table
production and access, countdown reloads, list links, reuse of
preserved child words and the complete writer connection remain
open. Consumer work is separate. The selected space bound omits
interiors of frame operations, compatibility, dimension generation,
filtering, consumption and the traversal stack. The unit per visit,
other circuits and controllers, constants, wiring, fan-out, other
stack operations and buffers, remaining variable transfers and
global peak space still need uniform implementations or bounds.
The full bit-time proof remains written only.

| Pushed checkpoints | Scope |
|---|---|
| `b3a3cbbe43`, `f575ab5cda`, `592f1e3cd6` | Header and load storage, prefix, packet routing and payload decomposition |
| `974cc46bba`, `3a457c71cd` | Reusable slots, nested readers, aligned records, group charges and three replays |
| `3457095db4`, `a90e2269d3` | Measurement, generator start, bare payload filters and combined replay |
| `6e779726af`, `d962c7209c` | Exact sweep meter, retained tables and solver statement |
| `e058167afe`, `801786035a` | Raw writer comparison, replay totals and common growth bound |
| `1e6b7bef6a`, `1e18ca83b9`, `1d36d0f1f5` | Paper and reports, retained packet write or discard, updated totals |
| `c48beb9cd2`, `a8e79cd022`, `11a2127df6` | Verification notes, named input replay and polynomial coefficient checks |

### Finite checks on nibbles

**All 86 Python driver programs exited zero with bytecode disabled.**
The 81 earlier scripts ran sequentially in driver order. These
scripts and their helpers are unchanged from `9b0a2e0fbd2c`.
The five new checks ran separately. After switching to the named
inputs, the final prefix, storage and combined filter runs passed
again. GitHub reported the PR open and draft at the last audit
edit `11a2127df6a8a25ea6cb077f4e80ff284fca0623`.

| Replay | Observations |
|---|---|
| [Prefix](research/reports/2026-11-29-general-urm-treewidth/urm-slot-supply-audit.py) | 2,029 complete prefixes, 23 truncations, 13 trees, 129 nodes, 69 round trips, 752 frame calls and 355 groups |
| [Storage](research/reports/2026-11-29-general-urm-treewidth/urm-peak-audit.py) | Six synthetic schedules and 27 synthetic loads, 48 producer schedules, 570 loads, 2,196 stamps and 102,122 field actions |
| [Packets](research/reports/2026-11-29-general-urm-treewidth/urm-offer-audit.py) | 13,071 synthetic packets including 36 zero-width and four empty cases, 925,763 proposal bits on producer fixtures |
| [Combined](research/reports/2026-11-29-general-urm-treewidth/urm-align-audit.py) | 1,600 synthetic cases with 650 differing masks, 38,541 producer proposals with 2,350 differing masks, 424 insertion and 37 join admissions |

For four suffix bits per table the largest reader sample was
5,820 cells with two stale tag cells. With a fresh tag, retained
input and all supplied tables, the largest tree sample was 46,838.
The combined replay compared verdicts and each accepted record
in pop order, including the untouched suffix. All 38,080 discards
left the stack unchanged. The fork and exits used 19,664,029 of
26,191,151 reserved units. The full modeled tally was
$18{,}027{,}756+325{,}100{,}095+1{,}154{,}726{,}496=1{,}497{,}854{,}347$
for setup and delivery, insertion filters and join filters.
The earlier partial tally excluded the fork and exit reserve.

The [coefficient check](research/reports/2026-11-29-general-urm-treewidth/urm-align-bound-audit.py)
expands budget minus cost in exact integer arithmetic. In 12
cases, 156 differences had 2,040 positive coefficients and
101 zero coefficients. Splitting the bag and each occurrence count
into zero or one plus a variable matters here. Before the split
the quadratic price had too small a linear coefficient for
the test to certify the load inequality. This checks the
expressions independently of the executions.

The packet replay initially reversed a restored word in Python.
The combined oracle initially lacked count width for oversize
synthetic layouts. After correcting the restore order and using
a width that fits both the bag bound and the full synthetic
layout, both replays passed. The final prefix, storage and
combined runs start from the same named inputs and use the
same four-bit table suffix. The [translator](research/reports/2026-11-29-general-urm-treewidth/urm-allocation-audit.py)
consumed 666 tree bits and preserved 1,218 dense bits. All
726 slotted bits matched the bag maps. Translation is outside
the sweep tally. These comparisons share the translator, producer,
bank and serial word routines. They do not trace all head
movements in a single execution.

### Static checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed `bash -n`. The 1,160 Lean
modules occur once with 1,611 local imports in order and 4,432
distinct axiom queries. All 42 new modules and their 136 queried
theorems are among the 1,099 modules and 4,210 queries reachable
from the solver. Seven older Lean files changed. The whole-word
source scan found zero occurrences of `sorry`, `sorryAx`, `admit`,
`axiom` or `native_decide`. The 25 earlier repair queries and
their 363-module dependency set with 1,785 queries are unchanged.
The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py) accepted seven synthetic
fixtures and rejected 64. These are static and synthetic checks.

**No fresh Lean log exists for this tranche.** The required
24 GiB cap exceeds half of physical memory here, and available
memory was below the cap plus 4 GiB. No Lean process or install
was started. On bakkie run a fresh build of the final head with
the driver's `lean --trust=0 -M 49152`. Preserve the commit,
plain log and exit status. Inspect diagnostics and kernel replay.
Check every axiom report for a subset of `propext`,
`Classical.choice` and `Quot.sound`. From the dossier run
`python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG`. In particular check
`Slots.funded`, `Offer.screenPacket_eq`, `Offer.fetched_le`,
`Align.measure_eq`, `Align.insert_eq`, `Align.join_eq`,
`Align.execute_eq`, `routed_layers`, `Peak.loadCut_le`,
`Resident.uniform`, `tableSweep_spec` and `decision_solver`.

Both reports and the [paper source](preprints/general-urm-treewidth/paper.tex)
are updated. The diff passed whitespace checks, added local links
resolve, and TeX brace, environment and math delimiter balances
hold. The [PDF](preprints/general-urm-treewidth/paper.pdf)
awaits the coordinator rebuild on bakkie. Its unchanged SHA-256 is
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.

## Successor from e1bf79c81e06 (math-formalize67-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
On nibbles, fetch and the requested hard reset to
[e1bf79c81e0666fd3a6c65a3103c944c33faf71e](https://github.com/derekblair/math-proofs/commit/e1bf79c81e0666fd3a6c65a3103c944c33faf71e)
left the worktree clean. Checkpoints went to `research/general-urm-treewidth-ethtight`.
GitHub reported [PR #197](https://github.com/derekblair/math-proofs/pull/197)
open and draft at the last Lean edit `3e748b8e2eaccb7f367cf731f986cceed944abaa`.

### New proof drafts

- The [selector](research/reports/2026-11-29-general-urm-treewidth/URMStorageControlPick.lean) runs an [elementary
  interpreter](research/reports/2026-11-29-general-urm-treewidth/URMRelayRun.lean). Its [path expansion](research/reports/2026-11-29-general-urm-treewidth/URMRelayExpand.lean)
  preserves all heads and work. There are at most $s(32e+9)+3$
  elementary actions for $s$ choices and field width $e$.
  [All pauses](research/reports/2026-11-29-general-urm-treewidth/URMRelaySpace.lean) fit $J+2L+6e$ cells for $J$
  selector cells and a file of length $L$. The [five block scans](research/reports/2026-11-29-general-urm-treewidth/URMRelayBlock.lean)
  and two terminal scans are [counted through the same solve](research/reports/2026-11-29-general-urm-treewidth/URMRelaySolve.lean).
  For $r$ blocks from empty registers, $m$ edges, $A$ bank bits and
  cell width $c$, the bound is
  $32((3r+1)A+r^2c)+9((3r+1)m+r^2)+15r+6$.
- The [field](research/reports/2026-11-29-general-urm-treewidth/URMSpanReader.lean) and [selector](research/reports/2026-11-29-general-urm-treewidth/URMSpanPicks.lean)
  bounds allow independent pauses. Add the incoming boundary
  even when this counts repeated copies. With $T$ program bits,
  socket width $d$, $P=c+m+r$, $U=m+2A+6d$ and $V=r+2rc+6c$,
  the [extra allowance](research/reports/2026-11-29-general-urm-treewidth/URMSpanInterior.lean) is
  $7T+5(2+2P)+3U+2V$. Let $H$ include this and the old boundary
  allowance, or zero on rejection. The [solve](research/reports/2026-11-29-general-urm-treewidth/URMSpanRetain.lean)
  may retain one such sample per block and terminal plus the
  released files and answer. The [allowance](research/reports/2026-11-29-general-urm-treewidth/URMRoomReserve.lean)
  $(r+2)((m+1)H)$ for all calls fits the square of the session
  price. This concerns selected heads and samples.
- [Compatibility inspection](research/reports/2026-11-29-general-urm-treewidth/URMFeedPair.lean) starts at two marked
  child rows. It [restores live and stale cells](research/reports/2026-11-29-general-urm-treewidth/URMFeedRestore.lean)
  even with arbitrary tails. For $b=t+1$ and valid rows it takes
  at most $318b+83$ per pair. The [tree sum](research/reports/2026-11-29-general-urm-treewidth/URMFeedTree.lean)
  fits $D S_b^2(318b+83)$ and five times the previous compatibility sum.
- From the tagged unary parameter, [generate both dimensions](research/reports/2026-11-29-general-urm-treewidth/URMRosterDimensions.lean).
  The [reversed header](research/reports/2026-11-29-general-urm-treewidth/URMFeedClock.lean) supplies the number of
  occurrences to the timer writer. The [complete load](research/reports/2026-11-29-general-urm-treewidth/URMFeedLoad.lean)
  uses the tag stack as the [save head](research/reports/2026-11-29-general-urm-treewidth/URMFeedCollect.lean).
  It restores the marked source, paying at most $86W+11(3b+m+3)+67$
  for $W$ payload bits and $m$ occurrences. The [filters](research/reports/2026-11-29-general-urm-treewidth/URMRosterLoaded.lean)
  receive the delivered words on the earlier fixed ports.
- [Unary](research/reports/2026-11-29-general-urm-treewidth/URMFeedPass.lean)
  and [nested](research/reports/2026-11-29-general-urm-treewidth/URMFeedNest.lean)
  frame passes supply the marked keys from packed tables with
  arbitrary tails. Each repeated inner pass receives the preceding
  right table and slots. The [schedule](research/reports/2026-11-29-general-urm-treewidth/URMRosterSchedule.lean)
  delivers payloads and cached bits in right-fold order, restoring
  both tables. The [tree estimate](research/reports/2026-11-29-general-urm-treewidth/URMRosterRoute.lean)
  uses the frame account for the round trips and the new group
  allowances for the two or four units of marker writes per call.
- The [two-bit fold](research/reports/2026-11-29-general-urm-treewidth/URMRosterStep.lean) includes a failed fetch
  and handles truncated instructions. [Density](research/reports/2026-11-29-general-urm-treewidth/URMRosterDensity.lean)
  uses strict comparisons and widened increments, including zero
  pulses. Each [side test](research/reports/2026-11-29-general-urm-treewidth/URMRosterSide.lean) copies and compares
  both pairs of words. Both restrictions use the left activity
  mask for the folds and their own activity bits for old orders.
  The [join](research/reports/2026-11-29-general-urm-treewidth/URMRosterAdmission.lean) pays five units to deliver the
  cached bit on every proposal. The [raw writer](research/reports/2026-11-29-general-urm-treewidth/URMRosterSpool.lean)
  can use either screened tape with unchanged output.
- Per proposal the serial work fits 32 times the earlier gate
  price. Including [full loads](research/reports/2026-11-29-general-urm-treewidth/URMRosterLoadFee.lean) gives 160
  times the group charge. With dimensions and markers this gives 224.
  The [tree induction](research/reports/2026-11-29-general-urm-treewidth/URMRosterTree.lean) includes rejected
  proposals and reserves insertion work even at occupied slots.
  The [solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean) keeps all earlier charges
  and [adds](research/reports/2026-11-29-general-urm-treewidth/URMDecisionAdmission.lean) the separate compatibility
  sum, packed inspections and group allowances. Even counting
  compatibility twice gives $1+34+5\cdot34+224=429\le21^2$.
  Two applications of the earlier amplification inequality
  still add ten to the common degree.

**Open.** The full bit-time proof remains written only. Supply
the tagged unary parameter and the slot tapes for the frame passes.
Projection and alignment of proposal, rank and enable fields are
grouped. The accounting sums are observers. A unit per candidate
visit remains. Other circuits and controllers, constants, wiring,
fan-out, word and list transfers, other stacks and reader buffers,
calls and global peak storage still need uniform implementations
or bounds. The retained samples do not describe one complete
physical machine.

| Pushed checkpoints | Scope |
|---|---|
| `7f2fa64a2d`, `9ba372b0b7`, `77fccb46f4` | Joint reader and selector capacity, solve and session retention |
| `a66d750c2e`, `92411d82c8`, `70455b02b3` | Elementary selector, integration and solve action counts |
| `851d20a279`, `251932adf5`, `bb417ea3c3` | Two-bit instructions, tag reader, marked pairs and exact restoration |
| `63ada065f1`, `367aee5873`, `23113ab818`, `9989d98c95` | Side and density tests, both filters and initial solver estimate |
| `8d0d244d4e`, `5f696deb0d`, `8c67438182`, `32e4599125` | Mask controller, producer replay, raw writer, paper and forest report |
| `1e9103c95c`, `ad6f4e6e66`, `c5e9c4d3c6`, `80ccae3e00` | Full payloads, clocks, charged loads, dimension supply and replay |
| `2d4011daf1`, `051c9e1673` | Revised paper and both reports |
| `ea6296fa0b`, `1d3ca6fd32` | Verification notes and explicit payload port names |
| `4dd2875342`, `261bcb40a2` | Restored table passes, callback order, scheduled work and replay |
| `eca141b0ef`, `16a03bb84a`, `3e748b8e2e` | Reports, combined producer check and simplification of the pulse proof |
| `829808fc97` | Combined replay results in the paper and both reports |

### Finite checks on nibbles

**All 81 driver programs exited zero with Python bytecode disabled.**
The 76 earlier scripts ran sequentially in driver order and are
unchanged from `e1bf79c81e06`. The five new scripts ran in a
separate sequence. After connecting table delivery to the serial
filters, the final versions of the inspection, complete load and
serial filter scripts also passed separately. The last earlier
producer replay again counted 215 pairs, 27,271 proposal visits
and 107,748 units for compatibility from staged payloads.

| Replay | Observations |
|---|---|
| [Selector](research/reports/2026-11-29-general-urm-treewidth/urm-relay-audit.py) | 15,240 scans, 396,548 grouped steps, 821,852 elementary actions, 1,666,980 work |
| [Joint storage](research/reports/2026-11-29-general-urm-treewidth/urm-span-audit.py) | 315 programs, 945 blocks, 7,560 fields, 5,355 selections, 1,193,442 selector actions, largest retained sum 42,573 |
| [Packed compatibility](research/reports/2026-11-29-general-urm-treewidth/urm-feed-audit.py) | 215 pairs, 79 passing, 430 restored heads, 136,129 work |
| [Full reads](research/reports/2026-11-29-general-urm-treewidth/urm-feed-load-audit.py) | 392 synthetic loads and 570 producer loads, 14,426 producer payload bits, 637,890 load work plus 157,063 for dimensions |
| [Serial filters](research/reports/2026-11-29-general-urm-treewidth/urm-roster-audit.py) | 32,764 mask executions, 9,000 synthetic rows, 38,541 producer proposals, 461 admitted, 1,198,118,034 test work |

The complete reader also checked 69 round trips on the producer
tables, including 752 frame calls and 1,140 units of marker work.
Six additional schedules included empty tables. The combined replay
used the returned words and cached compatibility bits for the
serial tests. It matched group and visit counts, all verdicts and
retained code order against the producer and reference circuit.
After a stale right-child variable in the first combined run was
corrected, every group also passed the setup and test cost bound.
Callback and tape handoffs remain grouped.

The first integer oracle failed on oversize synthetic rows.
The corrected reference checks the circuit's $(d+1)$-bit count
modulo $2^{d+1}$, with a second ordinary integer check whenever
$h<2^d$. There were 37 wraparounds. Producer comparisons share
encodings and trial enumeration. The serial replay uses earlier
word cost formulas and checks against the circuit. See the
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) for coverage and the
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) for interface assumptions.

### Static checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed `bash -n`. All 1,118 Lean files occur once, with 1,542
local imports in order and 4,296 distinct axiom queries. The
solver reaches 1,056 modules with 4,069 queries, including all
43 new files. Each of the 155 theorem drafts in those files has
a query. Five earlier Lean files changed, adding four queries
in [the reserve](research/reports/2026-11-29-general-urm-treewidth/URMRoomReserve.lean).
The dossier whole-word scan found zero occurrences of `sorry`,
`sorryAx`, `admit`, `axiom` or `native_decide` in Lean files.
The nine files with 25 earlier repair queries and their joint
dependency set of 363 modules and 1,785 queries are unchanged
from `e1bf79c81e06`. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
accepted seven and rejected 64 synthetic fixtures as expected.
The diff passed `git diff --check`, added local links resolve,
and the TeX edits preserve brace, environment and math delimiter
balances. These checks establish neither elaboration nor rendering.

**No fresh Lean build log exists for this tranche.** No Lean
process, install or PDF render was launched here. The required
24 GiB cap exceeded the local half-RAM limit and available memory
was below the cap plus 4 GiB. On bakkie run one fresh build of
the final head with the driver's `lean --trust=0 -M 49152`.
Preserve the commit, plain log and exit status. Check diagnostics,
replay the kernel checks and inspect every axiom report for
subsets of `propext`, `Classical.choice` and `Quot.sound`.
From the dossier run `python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG`. Check in particular
`Relay.count_le`, `Span.full`, `Room.keep_all_le`, `rowClockRun_eq`,
`loadRow_eq`, `Roster.replay_eq`, `loadJoin_eq`, `generated_layers`,
`pairRun_eq`, `Roster.tree_bound`, `scheduled_le`, `admission_le`
and `decision_solver`.

Both reports and the [paper source](preprints/general-urm-treewidth/paper.tex)
are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
awaits the coordinator's rebuild on bakkie. Its unchanged SHA-256 is
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.

## Successor from 6cb37f7a0a64 (math-formalize66-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
On nibbles the fetch and requested hard reset to
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197)
head `6cb37f7a0a648a171da04c3947fe6b3683ff18f6` left the worktree
clean. Checkpoints went to `research/general-urm-treewidth-ethtight`.
GitHub reported the PR open and draft at the last Lean edit
`cb6cf32ee6d2c26d3c55f376f4cfca7bf43a099c`.

### New source and limits

- The [four-head fork](research/reports/2026-11-29-general-urm-treewidth/URMForkStepRun.lean) includes six
  settings and an explicit AND for the two masks. It restores
  the source including the free side. [One or two turns](research/reports/2026-11-29-general-urm-treewidth/URMForkStepTurnRun.lean)
  implement reversal and ordered prepend. Their [capacity proof](research/reports/2026-11-29-general-urm-treewidth/URMForkStepTurnSpace.lean)
  includes the vacated input after the role switch. The
  [comparison](research/reports/2026-11-29-general-urm-treewidth/URMDrainStepRun.lean) drains the difference on
  the subtraction head. The [walk cleanup](research/reports/2026-11-29-general-urm-treewidth/URMDrainStepClose.lean)
  separately clears the marker, permission and unused words.
- The [six-head interpreter](research/reports/2026-11-29-general-urm-treewidth/URMNeedleRun.lean) expands a field
  step into individual pops and pushes. Its [prefix bound](research/reports/2026-11-29-general-urm-treewidth/URMNeedleSpace.lean)
  permits $7b+2$ actions and $4b$ additional cells at width $b$.
  [Instruction and terminal parsing](research/reports/2026-11-29-general-urm-treewidth/URMStorageParser.lean),
  [score extraction](research/reports/2026-11-29-general-urm-treewidth/URMSpindleSplitRead.lean) and [mask staging](research/reports/2026-11-29-general-urm-treewidth/URMEmitStage.lean)
  use this reader. Subroutine calls still pass live lists.
- For file length $L$, row width $e$ and $J$ selector cells, the
  [nine-head selector](research/reports/2026-11-29-general-urm-treewidth/URMRoomPick.lean) fits $J+2L+6e$ cells
  at every prefix. With $A$ bank bits, socket width $d$ and cell
  width $c$, the [fourteen persistent heads](research/reports/2026-11-29-general-urm-treewidth/URMRoomDeck.lean)
  fit $F_j=2(A+jc)+5(d+c)$ after $j$ blocks, counting stale bits.
  The [solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean) includes [every call](research/reports/2026-11-29-general-urm-treewidth/URMRoomSession.lean)
  made by either walk. Its [boundary estimate](research/reports/2026-11-29-general-urm-treewidth/URMRoomSolve.lean)
  includes live program and parser words and the full mark head.
  The terminal files plus answer fit $F_r+c$ after $r$ blocks.
  These space inequalities add no time charge.
- A [generated program](research/reports/2026-11-29-general-urm-treewidth/URMEmitProgram.lean) checks agreement on
  activity and rules out double coverage. Four field reads, two rewinds,
  writing and [execution](research/reports/2026-11-29-general-urm-treewidth/URMEmitReplay.lean) cost at most
  $168b+12$ per child pair. The [join writer](research/reports/2026-11-29-general-urm-treewidth/URMEmitSpool.lean)
  can use the resulting admitted tape with unchanged output.
  The [scan sum](research/reports/2026-11-29-general-urm-treewidth/URMEmitStore.lean) includes rejected pairs.
  On a [decoded tree](research/reports/2026-11-29-general-urm-treewidth/URMEmitTree.lean) with $D$ nodes and at
  most $S_b$ states per table, it fits $D S_b^2(168b+12)$ and
  34 times the original producer gate tally. The [named estimate](research/reports/2026-11-29-general-urm-treewidth/URMDecisionJoin.lean)
  adds this component to the earlier account in full. Applying
  the existing amplification inequality twice adds ten to the
  common degree.

**Still open.** Full bit time remains written only. The compatibility
replacement starts from two separate payload heads and a unary width.
Supplying them from decoded dimensions, distributing the cached bit,
density and both side tests, the other circuits, controllers, constants
and port layouts, wiring and fan-out, remaining grouped operations,
reader buffers, list and call stack transfers and global peak storage
remain open. Production retains a separate unit per candidate visit.
The accounting sums are observers.

| Pushed checkpoints | Scope |
|---|---|
| `b5ed8c8652`, `c5e90fdaab`, `a437c15e2f` | Fork and drain controllers, comparisons, masks, clocks and cleanup |
| `41bd1e9eb0`, `66fe97dc85`, `ccc9db205e`, `b4e23a49d4`, `04470b419d` | File invariants, writes, solve boundaries, reserve and proof revisions |
| `9e86574f69`, `78389fea95`, `c03f9930c7` | Two turns, generated test, mask staging and join writer |
| `798aa0cc54`, `81a27bf36d`, `da577e6f3a`, `cb6cf32ee6` | Elementary field reader, parked heads, parser, score extraction and proof revisions |
| `49f8037a35`, `abd5c973b2` | Pair sums, decoded tree and enlarged solver estimate |
| `253383b118`, `9c78e4b360`, `13714aec4c` | Paper, both reports and producer replay |

### Finite checks on nibbles

All 76 Python programs in the driver exited zero on nibbles with
bytecode disabled. The 69 earlier programs ran serially in their
original driver order. The seven new audits ran separately. The
earlier programs are unchanged from `6cb37f7a0a64`. The last
combined replay again reported 30,404 selections in 92,266,812
transitions and 27,472 units for 40 filters.

| Audit | Coverage |
|---|---|
| [Forks and turns](research/reports/2026-11-29-general-urm-treewidth/urm-fork-step-audit.py) | 96,768 forks, 15,120 turns, 89,280 prepends, 5,217,744 actions |
| [Comparison and release](research/reports/2026-11-29-general-urm-treewidth/urm-drain-step-audit.py) | 11,907 comparisons and 29,791 cleanups, then 12,112 core comparisons and 22 walk cleanups |
| [Elementary fields](research/reports/2026-11-29-general-urm-treewidth/urm-needle-audit.py) | 36,792 fields, 763,388 actions, all eleven control points |
| [File capacity](research/reports/2026-11-29-general-urm-treewidth/urm-room-audit.py) | 396,548 short selector transitions, then 6,118 boundaries in 62 solves |
| [Generated compatibility](research/reports/2026-11-29-general-urm-treewidth/urm-emit-audit.py) | 69,905 mask quadruples, 1,555 acceptances, 4,096 cached pairs over 12,288 calls |
| [Staging](research/reports/2026-11-29-general-urm-treewidth/urm-emit-stage-audit.py) | 4,369 complete pairs, 280 padded pairs, 9,298 restored payloads |
| [Producer](research/reports/2026-11-29-general-urm-treewidth/urm-emit-tree-audit.py) | 13 inputs, 129 nodes, four joins, 215 pair calls, 27,271 visits, 107,748 units of work |

The larger file runs used grouped selections. The comparison replay
kept the previous filter. The producer replay shares row encoders,
trial generation and assembly references. It matched call order
and multiplicity against both child tables. The [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
gives the breakdown and the [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) describes
the interface assumptions.

### Static checks and coordinator handoff

The [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed `bash -n`. The dossier contains
1,075 Lean modules, 1,472 local imports in driver order and 4,137
distinct axiom queries. The solver reaches 1,013 modules with
3,910 queries, including all 50 additions. The 196 theorem drafts
in new modules and `insertBits_eq` in [the block evaluator](research/reports/2026-11-29-general-urm-treewidth/URMSieveDeck.lean)
all have queries. Sixteen earlier Lean files changed.
A whole-word scan found no `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom` in the dossier Lean files.
All 25 repair queries occur once in nine files. The 363 modules
with 1,785 queries in their joint dependency set are unchanged
from `6cb37f7a0a64` and `6b7887b84e00`. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
accepted seven and rejected 64 synthetic fixtures as expected.
The diff passed `git diff --check`. Added local links resolve in
the two reports and this record. The paper source preserves the
previous brace, math delimiter and environment balances. These
checks do not establish compilation or typesetting.

**No fresh Lean log exists for this tranche.** No Lean build,
install or PDF render ran on nibbles. The earlier repairs and all
new proof drafts remain UNVERIFIED. On bakkie after the priority
build, run one fresh build of the final head with the driver's
`lean --trust=0 -M 49152`. Preserve the commit, plain log and exit
status. Check diagnostics, kernel replay and each axiom report
for subsets of `propext`, `Classical.choice` and `Quot.sound`.
Run `python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG` from the dossier.
Check in particular `run_fork`, `prepend_room`, `compare_cost`,
`Needle.execute_eq`, `pick_prefix`, `prefix_limits`, `Room.named`,
`session_le`, `stage_prefix`, `staged_ready`, `tree_bound`,
`compatibility_le`, `include_join` and `decision_solver`.

The [paper source](preprints/general-urm-treewidth/paper.tex) and
both reports are updated. The coordinator's [PDF](preprints/general-urm-treewidth/paper.pdf)
rebuild remains pending. The unchanged PDF SHA-256 is
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.

## Successor from ecb23051d5b9 (math-formalize65-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
On xanthe the fetch and requested hard reset to
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197)
head `ecb23051d5b940767e896e1596bf622df217c332` left the worktree
clean. Checkpoints went to `research/general-urm-treewidth-ethtight`.
The last Lean edit was `e2feb5f50fc6cace5f6e2b617be1c01926fe48c8`.
There are 32 new modules with 99 theorem drafts and an additional
theorem in the [decision round](research/reports/2026-11-29-general-urm-treewidth/URMDecisionRound.lean).
All 100 additions have axiom queries. Eleven earlier Lean files
changed. The [solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
imports all the additions transitively.

### Arithmetic in the returned trace

- The [paired interpreter](research/reports/2026-11-29-general-urm-treewidth/URMShuttleRun.lean)
  dispatches, pops, pushes or evaluates one gate per action.
  For $a$ left bits, $b$ right bits and $g$ gates per position,
  its [path](research/reports/2026-11-29-general-urm-treewidth/URMShuttlePath.lean)
  has $(6+g)a+2$ actions costing $(14+g)a+2-2\max(0,a-b)$.
  All twelve settings share a list of 1,070 control occurrences,
  including duplicates and labels. The [prefix bound](research/reports/2026-11-29-general-urm-treewidth/URMShuttlePrefix.lean)
  includes the initial input capacities and the larger of $a$
  and the initial vacant scratch capacity.
- Write $s=n+1$, $w=m+1$ and $k=w^2$. The [four-head loop](research/reports/2026-11-29-general-urm-treewidth/URMSieveLoopRun.lean)
  alternates selector tests and enabled additions on the packed
  head. It preserves unread bits and reuses the same scratch.
  At width $w$, $j$ selectors take $j(13w+3)+1$ actions.
  A [fixed list](research/reports/2026-11-29-general-urm-treewidth/URMSieveLoopControl.lean)
  of 2,141 entries covers every prefix. The [space bound](research/reports/2026-11-29-general-urm-treewidth/URMSieveLoopSpace.lean)
  is $k+3w$ cells for a full scan on fresh heads, excluding
  initialization. The [filter](research/reports/2026-11-29-general-urm-treewidth/URMSieveFilter.lean)
  includes initialization, live test, both score comparisons,
  the tally and final mask. Its cost is $Q_{\rm filter}=82s+21k+45w+25$.
- The previous block cost $C=33k^2+164k+297s+83$ now accumulates
  during the [same traversal](research/reports/2026-11-29-general-urm-treewidth/URMSievePlay.lean)
  that returns the file and port results. The [outer interpreter](research/reports/2026-11-29-general-urm-treewidth/URMSieveRun.lean)
  adds the fourth charge to delivery and the three earlier counters.
  The [call sequence](research/reports/2026-11-29-general-urm-treewidth/URMSieveSession.lean)
  follows from screening and mark consumption. There is no bank
  list or event sequence supplied to this interpreter. Rejection
  has zero arithmetic charge. Acceptance with $r$ blocks costs
  $(m+1)rC+mQ_{\rm filter}$ for arithmetic, including the initial
  solve when $m=0$. This [fits twice the earlier serial invoice](research/reports/2026-11-29-general-urm-treewidth/URMSieveInvoice.lean).
  The uniform estimate keeps the invoice in full.

**Still open.** The full bit-time argument remains written only.
Forks, drains and other subroutines still group actions and hand
off lists. The local space bounds leave global storage open. Cost
sums are mathematical observers. Production retains a separate
partial account and one unit per candidate visit. Other stack and
buffer accesses, transfers, generation of controllers, layouts,
constants and circuits from decoded dimensions, wiring, fan-out
and other routing still need bit costs.

| Pushed checkpoints | Scope |
|---|---|
| `e92d0cdaa4` | Detect incomplete duplicate axiom reports |
| `e9f895ba35`, `f47a3d89e7`, `cf61343579` | Paired gate interpreter, switches, control, space and fields |
| `6499795d34`, `82a96d793a`, `cb7ccc3478` | Physical probe reply, call order and solver estimate |
| `fc5f0e98d8`, `f356537ad8` | Combined replay and single traversal per solve |
| `1a12c0946a`, `3be7f2279a`, `73786208d2`, `e2feb5f50f` | Four-head loop, control, space, replay and induction |
| `f8400608ef`, `3e5c0cf4e0` | Paper source and both reports |

### Finite checks on xanthe

All 69 Python audits in the [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero with bytecode disabled. The 68 predecessor audits
ran serially in their earlier driver order. The [combined replay](research/reports/2026-11-29-general-urm-treewidth/urm-shuttle-audit.py)
ran separately and again after integrating the selector pop into
the four-head loop.

| Short cases checked against integers | Cases | Coverage |
|---|---:|---|
| Paired words | 23,064 | 848,160 actions, all 1,070 control occurrences |
| Four-head scans | 3,375 | 2,436 padded, 582 with suffixes, 225 empty selectors |
| Filters | 3,232 | 5,792 fields, 1,616 absent cells, 240 overflowing sums |

On nine inputs, 26 named sessions included 11 inverse round trips
and four rejections. Stepping 30,404 file selections took 92,266,812
transitions. The replay checked both switches per block and 73,100
paired passes in 6,547,856 paired actions overall. The 62 solves
and 40 filters occurred in order. The arithmetic charge was
59,129,456 for 6,056 blocks plus 27,472 for 40 filters. Delivery
and the four charges totalled 483,610,788,378 before 140 outer
transitions and separate allowances. The replay shares the producer,
register and enumeration references. Long transfers use logical
addresses. See the [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
for the breakdown.

### Repair inspection and coordinator checks

The driver passed `bash -n`. Static checks found 1,025 Lean modules,
1,393 local imports in driver order and 3,940 distinct axiom
queries. The solver reaches 962 modules and 3,710 queries. A
whole-word source scan found no `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom` in the dossier Lean files.
All 25 repair queries occur once in nine files. All 363 modules
with 1,785 queries in their joint dependency set are unchanged
from `ecb23051d5b9` and `6b7887b84e00`.

- The [rank-loss proof](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
  counts smaller tokens over all of $T$, matching [indexRank](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean).
  All 39 modules with 220 queries match `4f1c64c3f` byte for byte.
- The [program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean)
  retains sorted attachment, both dimension comparisons and typed
  readout. In 39 modules with 228 queries the only changes from
  `7f1910082` are the added `enumerate` and `solve` queries.
- The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
  now rejects a truncated second header for a required declaration
  even if the first report was complete. Its synthetic tests
  accepted seven and rejected 64 fixtures as expected.

**There is no fresh Lean log. The earlier sorryAx repairs and this
increment are UNVERIFIED.** No Lean, build, installation or PDF
rendering ran on xanthe.

On bakkie run one fresh build per worktree for the final commit
using the driver's `lean --trust=0 -M 49152`. Retain the commit,
exit status and plain log. Check diagnostics, kernel replay and
all axiom reports for subsets of `propext`, `Classical.choice`
and `Quot.sound`. Run `python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG` from the dossier.
In particular check `pair_path`, `finite_control`, `pull_prefix`,
`Loop.scan`, `Loop.controls_mem`, `Loop.fresh_room`, `filterBits_eq`,
`play_eq`, `probe_eq`, `walk_events`, `named_events`, `tick_eq`,
`exact_run`, `session_split`, `uniform_decision` and `decision_solver`.

The [paper source](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md)
and counting report are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
still has SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`
from the render at `e37729abd600`. The coordinator rebuild is pending.

## Successor from 6b7887b84e00 (math-formalize64-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
On xanthe the fetch and requested hard reset to
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197)
head `6b7887b84e001e64b5c7f5da6858e73b6880cbe1` left the worktree
clean. Checkpoints went to `research/general-urm-treewidth-ethtight`.
The last Lean change was `167b8e5b293469c4abb10f2b4668009f5b1d26c6`.
The 26 new modules contain 91 theorem drafts and matching queries.
All are in the [solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
import closure. The three earlier modules changed are
[paired operations](research/reports/2026-11-29-general-urm-treewidth/URMDecisionMode.lean),
[block evaluation](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSwitch.lean)
and the [uniform estimate](research/reports/2026-11-29-general-urm-treewidth/URMDecisionUniform.lean).

### Arithmetic and storage

The [six-head controller](research/reports/2026-11-29-general-urm-treewidth/URMMillControl.lean)
reverses a $v$-bit multiplier, generates $u$ zeros from the
multiplicand and computes each high-first digit with two ripple
carries in one pass. The [elementary interpreter](research/reports/2026-11-29-general-urm-treewidth/URMMillInterpreter.lean)
uses one dispatch, pop, push or gate per step. It runs without
a supplied width, instruction list or step limit. The
[finite control argument](research/reports/2026-11-29-general-urm-treewidth/URMMillTable.lean)
covers every prefix with one list of 749 command occurrences
across 14 dispatch roots. The list includes duplicates and exits.

The [trace](research/reports/2026-11-29-general-urm-treewidth/URMMillTrace.lean)
charges $33uv+23u+14v+10$ including dispatch. Only the low $u$
bits of the product stay live. The [space bound](research/reports/2026-11-29-general-urm-treewidth/URMMillBounds.lean)
is the initial cells plus $3u+v$ even between individual actions,
including stale cells. Fresh heads use at most $4u+2v$.

For $s=n+1$ score bits and $k=(m+1)^2$ histogram bits, the
[core](research/reports/2026-11-29-general-urm-treewidth/URMMillCore.lean)
charges $C=33k^2+164k+297s+83$ for both outputs, including
when the bypass wins. The [deck sum](research/reports/2026-11-29-general-urm-treewidth/URMMillTotal.lean)
is $rC$ per evaluation of $r$ blocks for any bank. Its session
formula assumes the corresponding call count, $m+1$ on acceptance
and zero on rejection. The [additional charge](research/reports/2026-11-29-general-urm-treewidth/URMMillInvoice.lean)
fits twice the earlier serial invoice. The solver estimate
keeps that invoice in full. The three counters and delivery
still form the outer trace sum. The core charge is separate.

**Still open.** Other passes use grouped actions and hand off
live lists. There is no global physical space bound or elementary
trace through all subroutines. Production has a separate partial
account and retains one unit per candidate visit. Remaining
stack and buffer access, generating other controllers, layouts
and circuits from decoded dimensions, constant generation,
wire access, fan-out and other transfers still need bit costs.
The general bit-time argument remains written only.

| Pushed checkpoints | Scope |
|---|---|
| `43f449d5f8`, `68f7cdf1ea` | Controller, segment composition, product and termination |
| `a2818da4ba`, `cd4e265844` | Individual actions and space at every prefix |
| `c2c9003fa4`, `2cc365bb66` | Both outputs, evaluator, per-block costs and combined bound |
| `c606da90fe`, `52fec2610b`, `8200130b52` | Elementary interpreter, command list and table replay |
| `604933434f`, `bd968789a3`, `167b8e5b29` | Paper source, reports and induction arguments |

### Checks on xanthe

All 68 Python audits in the [driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero with bytecode disabled. The first 67 ran serially.
The new [multiplier audit](research/reports/2026-11-29-general-urm-treewidth/urm-mill-audit.py)
ran separately, including after switching to an explicit table
with 14 roots and 749 command occurrences. It checks products
against integers and the two cell outputs against the earlier
serial routine. The surrounding tests share the producer,
selection routines, register oracle and enumeration logic.

| Sample | Products | Elementary actions | Product work | Core work including product |
|---|---:|---:|---:|---:|
| Independent widths 0 through 6 | 16,129 | 10,447,414 | 16,779,460 | — |
| 630 arbitrary and eight assembled evaluations | 2,534 | 11,168,266 | 17,700,912 | 24,854,628 |
| 26 named sessions | 6,056 | 25,724,016 | 40,835,632 | 59,129,456 |

The first sample included 10,668 unequal widths, 253 empty
operand cases and 12,525 overflows. It checked the cell bound
at each action. The named sessions used the grouped selector,
with 22 acceptances, 40 probes and 11 round trips. Four
rejections made no core calls. The [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
gives the individual charges and limits.

### Source inspection and pending verification

The driver passed `bash -n`. Static checks found 993 modules,
1,355 local imports in driver order and 3,840 distinct axiom
queries. The decision solver reaches 930 modules and 3,610 queries.
No dossier Lean file contains a whole-word `sorry`, `sorryAx`,
`admit`, `native_decide` or `axiom` token. All 25 focused
queries occur once in nine files. The 363 modules with 1,785
queries in their joint closure are unchanged since `6b7887b84e00`.

- The [rank-loss proof](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
  still counts smaller tokens over the entire type, matching
  [indexRank](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean).
  All 39 modules and 220 queries agree with `4f1c64c3f`.
- The [program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean)
  retains both dimension comparisons, sorted attachment and
  the typed readout. In 39 modules with 228 queries only the
  queries for `enumerate` and `solve` were added since `7f1910082`.

The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
accepted six and rejected 58 synthetic fixtures as expected.
**There is no fresh Lean log. Both the earlier sorryAx repairs
and this increment are UNVERIFIED.** No Lean, build, installation
or PDF rendering ran on xanthe.

On bakkie use one fresh build per worktree for the final commit
with the driver's `lean --trust=0 -M 49152`. Retain the commit,
exit status and plain log. Check diagnostics, kernel replay
and all axiom reports for subsets of `propext`, `Classical.choice`
and `Quot.sound`. From the dossier run
`python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG`. Pay particular attention
to `row_path`, `product_path`, `execute_move`, `execute_atoms`,
`product_space`, `tick_drops`, `runAtoms_product`, `controller_bound`,
`compute_eq`, `selectArithmetic_eq`, `observe_eq`, `session_sum`,
`uniform_decision` and `decision_solver`.

The [paper source](preprints/general-urm-treewidth/paper.tex)
and [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md)
are updated alongside the counting report. The [PDF](preprints/general-urm-treewidth/paper.pdf)
still has SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`
from the earlier render at `e37729abd600`. Rebuilding is pending.

## Successor from a2c9d7ffed91 (math-formalize63-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
The xanthe worktree was clean after fetching
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197)
and resetting to `a2c9d7ffed914ca387ad0327d05790d6d3c08b1a`.
Checkpoints went to `research/general-urm-treewidth-ethtight`.
The last Lean change was `432c449d5d41ef340e7f186c7c0b630705f09f43`.
There are 27 new modules with 66 theorem drafts and matching
axiom queries. Four earlier Lean files changed, adding two
further theorems and queries. All 31 files belong to the
[decision solver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSolver.lean)
import closure of 904 modules and 3,519 queries.

### Scope of the increment

The [three-head pass](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTick.lean)
reads two bits per position, pads the right input on exhaustion
and turns the result onto the left head. The [prefix bound](research/reports/2026-11-29-general-urm-treewidth/URMDecisionCapacity.lean)
includes vacated cells. The [replay](research/reports/2026-11-29-general-urm-treewidth/URMDecisionReplay.lean)
takes two steps per left bit plus two stops.
[Register and bypass cleanup](research/reports/2026-11-29-general-urm-treewidth/URMStorageRetire.lean)
and [both cell switches](research/reports/2026-11-29-general-urm-treewidth/URMDecisionSwitch.lean)
now enter the second counter. The [local bound](research/reports/2026-11-29-general-urm-treewidth/URMStoragePortBill.lean)
is unchanged.

The [decision driver](research/reports/2026-11-29-general-urm-treewidth/URMDecisionDrive.lean)
threads the actual probe result and counters through each
round. A third counter measures startup, marker access, mask
staging and commitment, index arithmetic and disposal. On a
passing screen its exact value is $232m^2+112m+14$ for
[unranking](research/reports/2026-11-29-general-urm-treewidth/URMDecisionDown.lean)
and $197m^2+93m+16$ for
[ranking](research/reports/2026-11-29-general-urm-treewidth/URMDecisionUp.lean).
It vanishes on rejection. Both bounds fit the earlier session
price $p$.

The [interpreter](research/reports/2026-11-29-general-urm-treewidth/URMDecisionInterpret.lean)
moves through production, delivery, screening, the first solve
on acceptance and one round per decision mark. Its [termination
argument](research/reports/2026-11-29-general-urm-treewidth/URMDecisionOrder.lean)
uses the phase and remaining marks. The [trace](research/reports/2026-11-29-general-urm-treewidth/URMDecisionTransport.lean)
charges delivery and the three counters. The [uniform estimate](research/reports/2026-11-29-general-urm-treewidth/URMDecisionUniform.lean)
includes one unit per outer transition. With the earlier extra
routing allowance the counters and these units fit $20p+3$,
within the same amplification. Delivery, production, recovery
and the earlier serial invoice retain their separate terms.
The solver draft gives the interpreter return and bound alongside
the optimum, histogram and restricted inverse laws under the
earlier rooted decomposition, weight and mask hypotheses.

**Still open.** The outer trace calls entire subroutines.
Production contributes zero to its work field and has a
separate partial account. There is still a unit per candidate
visit. Generating and charging the remaining controllers,
port layouts, dimensions, constants, circuits and fan-out,
physical access to the other stacks, buffers and wires, and
a complete trace of elementary bit operations remain open.
The space results are local. The full bit-time proof remains
a written argument.

| Pushed checkpoints | Scope |
|---|---|
| `9fa0ae990c`, `f88bf93ba1`, `a23c26c5e6` | Marker, serial modes, register cleanup and paired passes |
| `504b43205c`, `237c597d39`, `3649621ec3` | Decision walks, uniform bound and the two block switches |
| `8900a6e878`, `5a5ee43a80`, `6aa7a3a145`, `432c449d5d` | Trace, termination, finite replay and paired head space |
| `547ca1de33`, `672bcbd7a4` | Paper source and both reports |

### Checks on xanthe

All 67 Python programs in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero with bytecode disabled. The first 64 ran serially.
The final three ran separately with the revised port meter.
The [decision replay](research/reports/2026-11-29-general-urm-treewidth/urm-decision-audit.py)
also passed after adding the stepped selector and checking the
phase sums. The driver passed `bash -n`. No Lean, installation,
build or PDF rendering ran on xanthe.

| Check | Observations |
|---|---|
| Seven paired settings | 13,454 independent-length passes, including 4,340 padded and 4,340 with a right suffix |
| Reused heads | 889 shifts, 9,362 mask updates, 5,461 subtractions and 10,922 masked additions |
| [Evaluator](research/reports/2026-11-29-general-urm-treewidth/urm-spindle-register-audit.py) | 630 arbitrary, eight assembled and 62 named evaluations. Named blocks made 12,112 switches costing 3,834,400. |
| [Selector](research/reports/2026-11-29-general-urm-treewidth/urm-spindle-control-audit.py) | 30,404 named passes and 92,266,812 transitions. Their 559,022,532 units enter the reader charge once. |

Nine inputs gave 22 accepted sessions, four rejections, 40
probes and eleven round trips against enumeration. The first
counter gave 589,314,516, the second 12,431,784 and the third
23,306. Adding delivery to their sum gave 483,551,631,450
before 140 outer transition units and the earlier separate
terms. This agrees with the check, round and stop charges plus
delivery. Tests share the producer, core arithmetic and
reference routines. Long transfers above 96 bits use logical
addresses. The [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
breaks down the totals.

### Earlier repairs and pending verification

Static inspection found 967 modules, 1,325 local imports in
driver order and 3,749 distinct axiom queries. No dossier Lean
source contains a whole-word `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom` token. All 25 focused queries occur
once in nine files. The 363 modules and 1,785 queries in their
combined closure are unchanged since `a2c9d7ffed91`.

| Repair | Source comparison |
|---|---|
| [Rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean) | All 39 modules and 220 queries agree with `4f1c64c3f`. The map counts strictly smaller tokens over the full type, matching [indexRank](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean). |
| [Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) | Among 39 modules with 228 queries only the `enumerate` and `solve` queries were added since `7f1910082`. Dimension decisions, sorted attachment and typed readout remain intact. |

The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
accepted six positive and rejected 58 negative synthetic cases.
**There is no fresh Lean log. The earlier sorryAx repairs and
the new statements are UNVERIFIED.**

On bakkie run a single fresh build of the final head per
worktree, using the driver with `lean --trust=0 -M 49152`.
Retain the commit, exit status and plain log. Check diagnostics,
kernel replay and every axiom report for subsets of `propext`,
`Classical.choice` and `Quot.sound`. From the dossier run
`python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG`. Pay particular
attention to `pin_ports`, `issue_ports`, `pairHeads_spec`,
`pair_path`, `prefix_space`, `pair_price`, `drive_down`,
`drive_up`, `receive_trace`, `interpret_input`,
`uniform_decision` and `decision_solver`.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md)
and counting report are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
still matches the render at `e37729abd600`. Its SHA-256 is
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.

## Successor from b4c819a647cc (math-formalize62-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
On xanthe the fetch and requested hard reset to
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197)
head `b4c819a647cc52483a5ca3311a04e301b8896450` left the
worktree clean before writing. Checkpoints went to
`research/general-urm-treewidth-ethtight`. The last Lean
change was `f3fd2c1a131be53535fca1a6631ab08bbe1e47c0`.
All 44 new modules are in the local import closure of
[uniform_storage](research/reports/2026-11-29-general-urm-treewidth/URMStorageUniform.lean).
They add 108 theorem drafts with matching axiom queries.
All earlier Lean modules are unchanged.

### Scope of the increment

The [controller](research/reports/2026-11-29-general-urm-treewidth/URMStorageControl.lean)
takes individual selector, field, rewind and output steps.
Its [termination proof](research/reports/2026-11-29-general-urm-treewidth/URMStorageControlRun.lean)
uses a decreasing pair of ranks. The [comparison](research/reports/2026-11-29-general-urm-treewidth/URMStorageControlPick.lean)
includes the returned heads, free cells, selection result
and work. The [evaluator](research/reports/2026-11-29-general-urm-treewidth/URMStoragePlay.lean)
keeps two seven-head files across all lookups and writes.
The [boundary](research/reports/2026-11-29-general-urm-treewidth/URMStoragePrefix.lean)
and [exit](research/reports/2026-11-29-general-urm-treewidth/URMStoragePrice.lean)
bounds cover the files and the final answer head at exit.

A [four-head fork](research/reports/2026-11-29-general-urm-treewidth/URMSpindleFork.lean)
and [score reader](research/reports/2026-11-29-general-urm-treewidth/URMSpindleSplit.lean)
support socket replacement, both [arithmetic assemblies](research/reports/2026-11-29-general-urm-treewidth/URMStorageArithmetic.lean)
and extraction of the target and probe scores. Each
[play](research/reports/2026-11-29-general-urm-treewidth/URMStorageLedger.lean)
returns the answer and two counters. The [query](research/reports/2026-11-29-general-urm-treewidth/URMStorageWalkSession.lean)
uses them once at startup on acceptance and once per probe.
The [delivered receipt](research/reports/2026-11-29-general-urm-treewidth/URMStorageWalkInput.lean)
agrees with the prior result. The [solver](research/reports/2026-11-29-general-urm-treewidth/URMStorageSolver.lean)
carries the optimum, histogram and restricted inverse statements
under the earlier rooted decomposition, weight and mask hypotheses.

For the previous session charge $p$, storage and score operations
have separate bounds $p$ and $8p$. Keeping the earlier extra
routing allowance, even where it overlaps, gives at most $18p$
within the previous factor of 21. The first counter includes
setup and branch allowances. The second counts a specified set
of copies, splits, drains and assemblies. Production, delivery
and arithmetic retain their separate terms.

**Still open.** Full bit time remains a written argument. The
selector has fixed control. Generating and charging controllers,
ports, constants and circuits for the other stages, routing
dimensions, implementing remaining stacks, buffers, wiring and
fan-out, and joining all stages into one costed solver trace
remain open. The file bounds give no global peak space claim.

| Pushed checkpoints | Scope |
|---|---|
| `4c0ed048bd`, `4c8d880b90`, `339b573987`, `433b7e2192` | Fork, split, file checks and shared evaluation |
| `de3d0abd6e`, `71c5abd7ce`, `34aa1ebb2b`, `12c12ebee0` | Persistent files, walk charges and target extraction |
| `8cc461c8ed`, `8fc4461dcb`, `f39babe05f`, `45f12a2b44` | Delivered input, parsing, probes and block boundaries |
| `7105b8f9a5`, `87ebb50efe`, `c0b15259ca`, `97da9fc135`, `54693c86ac` | Fork replay, evaluator return, decision copies and solver |
| `e7d28d42f5`, `7cde759bc7`, `62cfbbb1f7`, `a5cd34628c` | Selector transitions, replay, termination and path inductions |
| `60dbe95cd1`, `9d5313bd1b`, `558fff8ee2`, `11e720b894`, `f3fd2c1a13` | Physical port operations, two counters, replay and source review |
| `7d12dc26f2`, `bbc8689433` | Paper source and both reports |

### Checks on xanthe

All 66 Python programs listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero with bytecode disabled. The first 65 ran serially.
The three new checks also ran separately on the final Python
changes. The driver passed `bash -n`. No Lean invocation,
installation, build or PDF render ran on xanthe.

| Finite check | Observations |
|---|---|
| [Forks and splits](research/reports/2026-11-29-general-urm-treewidth/urm-spindle-split-audit.py) | All 16 Boolean maps in 8,176 stale-head cases. 64,897 splits with 4,568 padded positions. Named sessions exercised 282,269 forks and 16,126 splits. |
| [Persistent files](research/reports/2026-11-29-general-urm-treewidth/urm-spindle-register-audit.py) | 10,108 captures on 5,054 small files. Across 630 arbitrary, eight assembled and 62 named evaluations, 9,290 boundaries including the initial states and 700 terminal writes. |
| [Stepped selectors](research/reports/2026-11-29-general-urm-treewidth/urm-spindle-control-audit.py) | 15,240 captures on 7,620 reused files. On 26 named sessions the 30,404 selector passes took 92,266,812 transitions and charged 559,022,532 units, included in the reader sum. |

The named walks on nine inputs gave four rejections, 22 accepted
sessions, 40 probes and eleven round trips against enumeration.
The first counter totalled 589,314,516 and the second 8,159,402.
The combined 597,473,918 excludes earlier separate terms. Each
session satisfied both inequalities. The summed $p$ was
1,494,251,170. These checks share the assembler, arithmetic,
walks and reference routines. Transfers above 96 bits used
logical addresses. The [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
gives the detailed charges.

### Repair inspection and coordinator checks

Static inspection found 940 Lean modules, 1,290 local imports
in driver order and 3,681 distinct axiom queries. No dossier
Lean file contains a whole-word `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom` token. All 25 focused queries occur
once across nine files. Their combined local dependency set
has 363 modules and 1,785 queries, unchanged since `b4c819a647cc`.

| Repair | Source comparison |
|---|---|
| [Rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean) | The 39 modules with 220 queries agree with `4f1c64c3f`. The count ranges over all lower tokens as in [indexRank](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean). |
| [Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) | In the 39 modules with 228 queries only the `enumerate` and `solve` queries were added since `7f1910082`. Sorted attachment, dimension decisions and typed readout remain intact. |

The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
accepted six positive and rejected 58 negative synthetic fixtures.
**No fresh build log is available. The earlier sorryAx repairs
and the new statements remain UNVERIFIED.**

On bakkie run one fresh build of the final PR head per worktree
with `lean --trust=0 -M 49152` as in the driver. Record the
commit and exit status. Inspect diagnostics and kernel replay.
From the dossier run `python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG` against that plain log.
Check every axiom report for subsets of `propext`, `Classical.choice`
and `Quot.sound`. Inspect `forkHeads_spec`, `scoreHeads_spec`,
`stepped_eq`, `stepDeck_spec`, `terminal_space`, `play_spec`,
`measuredPlay_spec`, `cover_probe`, `runBits_spec`, `receive_spec`,
`storage_solver` and `uniform_storage` in particular.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md)
and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) are updated.
The [PDF](preprints/general-urm-treewidth/paper.pdf) is unchanged
from the coordinator's render at `e37729abd600`. Its SHA-256 is
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.

## Successor from 1335ecfea61f (math-formalize61-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
On xanthe the fetch and hard reset to the fetched
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197)
head `1335ecfea61f54b7635ec5fa82eeb82d162d1e96` left a clean
worktree before the edits. Checkpoints went to
`research/general-urm-treewidth-ethtight`. The last Lean change
was `5a933eba53c8bf999a2181389a102fb70c0c6a60`. The 56 new
modules contain 143 proof drafts. All earlier Lean files are
unchanged.

### From producer output to a single query

[Six generated transfers](research/reports/2026-11-29-general-urm-treewidth/URMRawInput.lean)
deliver the unary precision, program, guarded bank, two masks
and histogram selector. The [session](research/reports/2026-11-29-general-urm-treewidth/URMRawRequest.lean)
takes these bit strings and a tagged rank or unrank request.
It recovers dimensions, handles rejection and runs the
[evaluator](research/reports/2026-11-29-general-urm-treewidth/URMRawPlay.lean) and
[decision walks](research/reports/2026-11-29-general-urm-treewidth/URMRawSession.lean).
The [solver statement](research/reports/2026-11-29-general-urm-treewidth/URMRawSolver.lean)
retains the optimum, histogram and restricted inverse laws
under the rooted decomposition, weight and mask hypotheses.
The producer still receives dimensions. The request and input
words are assumed to have the specified shapes.

The [six-head reader](research/reports/2026-11-29-general-urm-treewidth/URMSpindleRead.lean)
returns the padded field and renewed timer. It saves four
units per missing bit and bounds space along every prefix.
Reusable heads perform [bank delivery](research/reports/2026-11-29-general-urm-treewidth/URMSpindleReplay.lean)
and [first-hit selection](research/reports/2026-11-29-general-urm-treewidth/URMRawFind.lean).
A separate bit distinguishes a zero-width hit from a miss.
The latter pass costs at most $j(32d+9)+3$ for $j$ rows
of width $d$, with at most $7jd$ additional cells at exit.
The [reader sum](research/reports/2026-11-29-general-urm-treewidth/URMRawBill.lean)
over actual block states includes program fields and entire
selection passes once. It fits $32A'+9O+29r+12$ for $A'$
read slots, $O$ offers and $r$ blocks. With the earlier terms,
the [common estimate](research/reports/2026-11-29-general-urm-treewidth/URMRawUniform.lean)
covers delivery and extra routing in both directions.

**Still open.** The per-operation interpretation of the
remaining allowances is written only. Full bit-time closure
requires a generated, costed trace spanning the producer,
transfers, evaluator and walks. Remaining work includes
generating ports, controllers, constants and circuits,
routing dimension words and implementing the remaining
physical stacks, buffers, wiring and fan-out.

| Pushed checkpoints | Scope |
|---|---|
| `b793c1377d`, `ea20989019`, `9a6ee2d62b` | Whole-word lookup, arithmetic, generated delivery |
| `e2ca978c7f`, `a8f5fbcd4a`, `ec47c813c2` | Head transitions, raw program and mask operations |
| `c021e36086`, `31a6ac034d`, `856d65c6bd` | Reusable heads, indexing, solver and probe bank |
| `c77493c230`, `b16fd8d993`, `57bee2e4fc` | Uniform bound, field sum, padding and paper |
| `b20be94627`, `5a933eba53`, `6c9e2a9fa5`, `955bfed9fb` | Physical selection, combined sum, named replay and reports |

### Checks on xanthe

All 63 Python programs in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero with bytecode disabled. The first 62 ran serially.
After adding the physical selection audit, it and the two
updated raw audits ran serially again. The shell driver
passed `bash -n`. No Lean invocation, installation, build
or PDF render ran on xanthe.

| Finite replay | Observations |
|---|---|
| [Delivery](research/reports/2026-11-29-general-urm-treewidth/urm-delivery-audit.py) | 1,022 small transfers, then 108 channels in 18 named sessions. The scanner ran on 96 short channels. Longer words used logical addresses and unary lengths. |
| [Evaluator](research/reports/2026-11-29-general-urm-treewidth/urm-raw-audit.py) | 7,154 field reads, 57,232 transitions, 10,108 selector cases, 630 arbitrary programs and eight assembled evaluations |
| [Indexing](research/reports/2026-11-29-general-urm-treewidth/urm-raw-index-audit.py) | 15,240 bank batches, 10,394 conditioning cases, four rejected and 22 accepted named sessions. All 40 probes and eleven round trips agreed with enumeration. |
| [Physical selection](research/reports/2026-11-29-general-urm-treewidth/urm-spindle-pick-audit.py) | 15,240 cases including 5,080 multi-hit and 2,794 zero-width hits. In 62 named evaluations, 6,056 blocks and 30,404 passes, the reader used 581,230,876 against 753,180,032. |

These replays share the assembler, arithmetic and reference
routines. The [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
gives the scope of the charges and additional tests.
Static inspection counted 896 modules, 1,236 local imports
in driver order and 3,573 distinct axiom queries, including
one for every new theorem. The dossier Lean files contain no
whole-word `sorry`, `sorryAx`, `admit`, `native_decide` or
`axiom` token.

### Repair inspection and coordinator checks

[Rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
matches `4f1c64c3f` and counts every lower token, as in
[indexRank](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean).
[Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean)
retains the sorted attachment, dimension comparisons and
typed readout from `7f1910082`. Only the `enumerate` and
`solve` queries differ. The 25 focused queries occur once
each across nine files. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
accepted six positive and rejected 58 negative synthetic
fixtures. **The earlier sorryAx repairs remain unconfirmed
until a fresh build log is available.**

On bakkie use one fresh trust-zero build of the final head
per worktree with `-M 49152`. Record the hash and exit
status and inspect diagnostics and kernel replay. From the
dossier run `python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG` on the plain log.
Check all 3,573 reports for subsets of `propext`,
`Classical.choice` and `Quot.sound`. In particular inspect
`uniform_delivery`, `exact_work`, `replay_spec`,
`capture_spec`, `playBits_eq`, `probeBits_eq`, `runBits_eq`,
`raw_solver`, `readerBill_paid` and `uniform_raw`.

The [TeX](preprints/general-urm-treewidth/paper.tex) and
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) are updated.
The [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`
pending the coordinator's rebuild.

## Successor from e8d8f64f549a (math-formalize60-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
The fetch and requested hard reset to the head of
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197)
at `e8d8f64f549a71e8a15cacd174f423c3f0012615` left a clean
worktree before writing. The pushes target
`research/general-urm-treewidth-ethtight`. The last Lean
change was `8e958f144449e9d662c7a8bb0751d4f29f347589`.
No pre-existing Lean file changed.

### Evaluator and indexing work

The 42 new modules contain 113 proof drafts. The
[session](research/reports/2026-11-29-general-urm-treewidth/URMRibbonSession.lean) takes the precision $B$
in unary, ordered force and permit masks, a histogram selector
and the program and input tapes. It measures the force mask,
derives the score width by repeated halving, and cancels the
bank length against the input length to find the guard.
[Rejection](research/reports/2026-11-29-general-urm-treewidth/URMRibbonReject.lean) constructs both disabled
copies. The accepted branch reuses instruction recovery.
These statements use the assembled lengths and assume fixed
ports. They do not validate syntax.

The [evaluator](research/reports/2026-11-29-general-urm-treewidth/URMRibbonPlay.lean) renews unary field
timers, consumes selector lists, uses past marks for register
counts and rewinds and releases by exhaustion. It retains
the earlier answer, tapes and counters even with short inputs.
The [bank update](research/reports/2026-11-29-general-urm-treewidth/URMRibbonPatch.lean) copies the score
under the socket timer. Both indexing walks pass returned
tapes to subsequent probes and retire the decision marker.
At each [instruction boundary](research/reports/2026-11-29-general-urm-treewidth/URMRibbonCapacity.lean)
on full tapes, the indicated program, bank, register file
and timers occupy at most $4T+2H$ bits for $T$ program and
$H$ bank bits. This excludes the surrounding walk and
arithmetic scratch.

The [solver](research/reports/2026-11-29-general-urm-treewidth/URMRibbonSolver.lean) retains the optimum,
size histogram and restricted inverse laws under the earlier
decomposition, weight and mask hypotheses. The extra
[allowance](research/reports/2026-11-29-general-urm-treewidth/URMRibbonPrice.lean) fits $204Z+32H+18$
for serial invoice $Z$. The [uniform estimate](research/reports/2026-11-29-general-urm-treewidth/URMRibbonUniform.lean)
increases the common degree by twenty and retains the earlier
frame, extent and serial charges. The operation account is
written in the [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md).
Full bit-time closure remains open. Remaining work includes
wiring producer data to the readers, physically realizing
the remaining stacks and buffers, generating ports, circuits,
constants and controllers, and generating and charging a
trace for the entire computation.

| Pushed checkpoints | Scope |
|---|---|
| `e7cfa59ba1`, `44b83c69aa`, `73062e7f6b` | Fields, pins, blocks, selector sweeps and replay |
| `5ba332992f`, `cb5b0ffaad`, `ecfd0d4d84`, `9c75af4b8b` | Returned timers, dimension and guard recovery, solver and common degree |
| `db35e5a715`, `f749e0a651`, `df32245518` | Finite replay, raw conditioning and marker retirement |
| `257ba859d8`, `0441c01c48`, `8e958f1444` | Storage at pauses, disabled copies and proof scope correction |
| `e57be987a5`, `4210df2847` | Paper source and reports |

### Checks on xanthe

All 59 Python entries of [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited
zero in a serial run with bytecode disabled. The shell driver
itself was syntax-checked only. No Lean, installation, build
or PDF render ran on xanthe.

| [Controller replay](research/reports/2026-11-29-general-urm-treewidth/urm-ribbon-audit.py) | Observations |
|---|---|
| Setup and rejection | 1,890 setups, 525 acceptances, 1,365 disabled outputs, 105 empty guards and 90 zero-edge cases |
| Reads and selection | 3,577 words including 1,358 padded cases, 5,050 selector cases and 21,731 conditioned banks |
| Arbitrary programs | 1,050 solves, 4,200 boundaries including 1,680 on full tapes, 420 short programs and 158 short banks |
| Four assembled trees | Seven round trips, 14 walks, 38 solves, 24 probes and 4,750 full boundaries. The loop work was 540,464,634 against 542,433,600 budgeted and 1,426,671,104 reserved |

The replay reuses the earlier assembler, arithmetic and
reference evaluator. It gives finite evidence only.
Static checks counted 840 Lean files, 1,166 local imports
in driver order and 3,430 distinct axiom queries, one for
every added theorem. The dossier Lean files contain no
whole-word `sorry`, `sorryAx`, `admit`, `native_decide`
or `axiom` token.

### Repair inspection and coordinator handoff

[Rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean) matches `4f1c64c3f`.
Its count includes all tokens below the reached value, as in
[indexRank](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean). [Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean)
differs from `7f1910082` only by the `enumerate` and `solve`
queries. The sorted attachment proof and both dimension
comparisons remain. Each of the 25 focused queries occurs
once across nine files. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
accepted six positive and rejected 58 negative synthetic
fixtures. **Absence of the earlier sorryAx dependencies
still requires a fresh build log.**

On bakkie run one fresh trust-zero build of the final head
per worktree with `-M 49152`. Record the hash, exit status,
diagnostics and kernel replay. In the dossier run
`python3 -B urm-repair-log.py LOG` and
`python3 -B urm-repair-log.py --all LOG` on the plain log.
Check all 3,430 queries for subsets of `propext`,
`Classical.choice` and `Quot.sound`. Inspect especially
`play_eq`, `bank_bits`, `patch_eq`, `disabled_eq`,
`session_eq`, `recovered_space`, `ribbon_solver`,
`price_le` and `uniform_ribbon`.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and counting report are
updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
remains at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`
pending the coordinator's rebuild.

## Successor from 8da1a19c05df (math-formalize59-197)

**PARTIAL. Lean UNVERIFIED. PDF rebuild pending on bakkie.**
The fetched head of [draft PR #197](https://github.com/derekblair/math-proofs/pull/197)
was `8da1a19c05df88c8f72b0fd25b58d99c79104f92`. The requested
hard reset to that head left the xanthe worktree clean before
writing. All pushes went to `research/general-urm-treewidth-ethtight`.
No pre-existing Lean file changed. The last Lean change was
`b020464029068b5bab6a6f9aafc78e399c845cfd`.

### Scope of the 127 proof drafts

The 25 frame modules contain 87 proof drafts. On a complete
bounded key and arbitrary suffix, the [reader](research/reports/2026-11-29-general-urm-treewidth/URMFrameReader.lean)
uses a unary slot tape, both tags and a depth calculated by
halving. The [generator](research/reports/2026-11-29-general-urm-treewidth/URMFrameTracks.lean) takes the
saved bits and produces blank cells and all commands for a
write pass followed by a read pass. The [transfer](research/reports/2026-11-29-general-urm-treewidth/URMFrameTransfer.lean)
returns memory and readback at cost $49\binom{h}{2}+123h+6$
for $h$ bits. The [tree sum](research/reports/2026-11-29-general-urm-treewidth/URMFrameTree.lean) includes
slot renewal, capture, restoration and transfer on raw pops,
counted description fields, both child passes and insertion
prefixes through the first hit. The [bound](research/reports/2026-11-29-general-urm-treewidth/URMFrameUniform.lean)
needs no supplied trace for those operations. All earlier
charges remain in the estimate.

The 19 extent modules contain 40 proof drafts. The [program scan](research/reports/2026-11-29-general-urm-treewidth/URMExtentRead.lean)
recovers the instruction count $r$ and restores all $T$ code
bits for $C_T\le39T+3$. It assumes unary score exponent and
edge count and uses the [length identity](research/reports/2026-11-29-general-urm-treewidth/URMExtentNamed.lean)
of the assembled program. It does not validate syntax.
The [guarded session](research/reports/2026-11-29-general-urm-treewidth/URMExtentThread.lean) splits the
$m$ edge marks once on success and transfers the returned
program, bank and block clock from each solve to the next.
The [final counters](research/reports/2026-11-29-general-urm-treewidth/URMExtentMeter.lean) add
$C_T+(m+1)(5r+1)+10m+2$ in either direction and zero on
rejection. The [combined estimate](research/reports/2026-11-29-general-urm-treewidth/URMExtentMetered.lean)
includes these counters, the row transfers and the earlier
serial invoice. The [solver statement](research/reports/2026-11-29-general-urm-treewidth/URMExtentSolver.lean)
retains the optimum and size histogram on a valid rooted nice
decomposition with absolute edge weights at most $2^B$. The
restricted inverse laws require both masks to be subsets of
the introduced edges.

Full bit-time closure remains open. The row loops are local
implementations with interface equalities and a sum over
producer data. The complete producer has yet to be wired to
them. Typed layouts still use natural positions, including
the number of past marks. Rewind and release still take
lengths. Remaining work includes supplying and routing unary
dimensions, constructing the other controllers, constants
and circuits, charging buffers, stacks and storage, and
generating a complete trace. The earlier general memory
estimate remains conditional.

| Pushed checkpoints | Work |
|---|---|
| `53f481f54`, `cc8c5ce22`, `6f207b51a` | Interval traces, command generation, transfer and replay |
| `b40f749cc`, `6cf0d2598`, `f447e721d` | Unary depth, bounded reader, prices and typed interfaces |
| `0a3b81477`, `9f6804a20`, `0e73a70c3`, `48f7f5c51` | Renewed slots, insertion, raw and child passes, counted groups, tree bound and name qualifications |
| `6ec7b3945`, `9105745da`, `92e13bd91`, `4851b7ba3`, `6aacd5002` | Length scan, block loop, session, bound, index replay and inspection fixes |
| `6d1e5d0e8`, `806acecb5` | Reports and paper |
| `c371fedd4`, `49afcd7ee`, `318c37be1`, `b02046402` | Both decision loops, returned tapes, solver, replay and final counter projections |

### Checks on xanthe

All 58 Python entries of [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited
zero in one serial run with bytecode disabled. The driver
itself was syntax-checked only. No Lean, installation, build
or PDF render ran on xanthe.

| Finite check | Observations |
|---|---|
| [Generated commands](research/reports/2026-11-29-general-urm-treewidth/urm-frame-audit.py) | 511 arbitrary words, 670 adjacent frames, seven larger frames and fourteen more halving cases |
| Frame calls on thirteen producer trees | 2,042 raw, 2,042 script, 4,328 child and 81,990 insertion calls including 59 hits. The 8,823,994 accesses cost 6,681,642,011 including reader and renewal against 325,120,447,805 allowed |
| [Program scan](research/reports/2026-11-29-general-urm-treewidth/urm-extent-audit.py) | 8,191 arbitrary words, 595 exact lengths and 1,190 adjacent lengths. On thirteen assembled programs it recovered 3,099 instructions and restored 2,535,957 bits for 50,690,289 against 98,902,362 allowed |
| Two nested loops | 34 round trips on four trees, 68 walks, 196 solves, 27,168 blocks and 128 probes. Recovery cost 35,845,712, block clocks 136,036, edge splits 964 and decision pops with stops 452 |

The frame check uses the earlier producer and caches equal
transfers, charging every invocation. The extent replay
passes optional position iterators to the forward evaluator
and serial index walk and requests the serial evaluator's
returned tapes. It reuses the serial arithmetic and family
comparisons. These tests are finite evidence only.

Static checks found 798 Lean files, 1,121 local imports in
driver order and 3,317 distinct axiom queries. Every added
theorem has a query. The dossier Lean files contain no
whole-word `sorry`, `sorryAx`, `admit`, `native_decide` or
`axiom` token. New Lean delimiters, Python and shell syntax,
TeX structure, added local links and whitespace were checked.
These checks cannot establish elaboration or kernel acceptance.

### Repair inspection and coordinator handoff

[Rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean) matches `4f1c64c3f`.
The count below a reached value uses all tokens, as in
[indexRank](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean). [Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean)
differs from `7f1910082` only by the `enumerate` and `solve`
axiom queries. It retains the sorted attachment proof and
both dimension comparisons before using the row order.
All 25 focused queries occur once across nine files. The
[log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py) accepted six positive
and rejected 58 negative synthetic fixtures. **The previously
reported sorryAx dependencies still need a fresh build log.**

On bakkie run one fresh trust-zero build of the final head per
worktree using `-M 49152`. Record the tested hash, exit status,
diagnostics and kernel replay. In the dossier apply
`python3 -B urm-repair-log.py LOG` to the plain log and
`python3 -B urm-repair-log.py --all LOG` to check all 3,317
queries. Allow only subsets of `propext`, `Classical.choice`
and `Quot.sound`. Inspect especially `schedule_trace`,
`transfer_eq`, `reduceWord_spec`, `read_eq`, `search_eq`,
`rawRun_eq`, `roundTrip_eq`, `group_eq`, `work_le`,
`recover_eq`, `threaded_eq`, `extent_solver`, `meter_eq`
and `Extent.uniform_metered`.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) are updated.
The [PDF](preprints/general-urm-treewidth/paper.pdf) remains
at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`
pending the coordinator's rebuild.

## Successor from 95c30ec55b53 (math-formalize58-197)

**PARTIAL. Lean UNVERIFIED. PDF pending.** The fetched head of
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197)
was `95c30ec55b5391804a2f5d44393fa40ce07126a8`. The xanthe
worktree still had 43 changed or untracked paths from the preceding
tranche. All 43 matched the fetched blobs before the requested hard
reset. The reset left a clean tree. All pushes went to
`research/general-urm-treewidth-ethtight`. No previous Lean
file changed.

### Scope of the 103 proof drafts

The 34 serial modules contain 90 proof drafts. The
[solver](research/reports/2026-11-29-general-urm-treewidth/URMSerialSolver.lean)
retains the optimum, size histogram and restricted inverse laws
on a valid nice decomposition with bounded weights. The
[measured estimate](research/reports/2026-11-29-general-urm-treewidth/URMSerialUniform.lean)
covers the shared initial evaluation and either sorted walk.
The extra charges fit fifteen times the old walk gates plus
twice the previous evaluator surcharge. The total grows by at
most a factor of sixteen. The [exact formula](research/reports/2026-11-29-general-urm-treewidth/URMSerialExact.lean)
adds nothing on guard rejection. On a passing guard, with $m$
introduced edges and $r$ instructions, it adds
$(m+1)rC+m(J+S+M)$.

* $C$ charges [both outputs](research/reports/2026-11-29-general-urm-treewidth/URMSerialCells.lean)
  on every instruction. The high-bit bias and zero words are
  generated from end tests or constants on a copy pass. The
  [product](research/reports/2026-11-29-general-urm-treewidth/URMSerialMultiply.lean)
  consumes the multiplier high bit first. The masked sum keeps
  both inputs on a tie. The [program](research/reports/2026-11-29-general-urm-treewidth/URMSerialReplay.lean)
  returns its code and bank after the last pin.
* $J$ is the [net bank charge](research/reports/2026-11-29-general-urm-treewidth/URMSerialChange.lean).
  It credits the previous write and movement per bit. $S$ covers
  [score comparison and counting](research/reports/2026-11-29-general-urm-treewidth/URMSerialScalar.lean).
  One accumulator delimits the [packed fields](research/reports/2026-11-29-general-urm-treewidth/URMSerialCount.lean)
  in order. $M$ covers the pending masks and the
  [serial index arithmetic](research/reports/2026-11-29-general-urm-treewidth/URMSerialIndex.lean)
  of the chosen direction.

The five memory modules contain 13 more proof drafts. The
[interpreter](research/reports/2026-11-29-general-urm-treewidth/URMMemoryScan.lean)
returns the old bit on each read or write. Its [total](research/reports/2026-11-29-general-urm-treewidth/URMMemoryPass.lean)
is $15D+31N+4H+2$ for $N$ valid accesses, address sum $D$ and
$H$ memory bits, including delivery and answer reversal.
[The uniform result](research/reports/2026-11-29-general-urm-treewidth/URMMemoryUniform.lean)
is conditional. The interpreter receives a trace. For each fixed
$p$ the estimate allows both $N$ and $H$ up to $(R+Z)^{p+1}$,
with $R$ the input factor and $Z$ the measured bill for that
direction. It does not generate a trace from a gate count.

| Pushed checkpoints | Work |
|---|---|
| `3961c83e6`, `659ff689f`, `1365c05b4`, `fbbc54169` | Word generation, arithmetic, both results and program execution |
| `502fc4bdc`, `8967e4b56`, `7a329369d` | Packed scan, trial filter and arithmetic replay |
| `9340c1130`, `7275dd636`, `1da297642`, `fa9be2ffe` | Copies, decisions, solver, measured bound and inspection fixes |
| `2a6dfcb7e`, `7034b3d31`, `3bbe81ee6` | Log checker, walk replay and bank transfers |
| `7248778c8`, `2e2307fae` | Bank checks, paper and reports |
| `023e1cc58`, `cb2c44571`, `373347c46`, `4f6f8f8dd`, `6b3312334` | Memory bound, exact increment, replay, documentation and final source inspection |

### Checks on xanthe

All 56 Python entries in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero with bytecode disabled. The first 54 ran in one loop
and the last two separately. No Lean command, build, installation
or PDF render ran on xanthe.

| Python replay | Observations |
|---|---|
| [Arithmetic](research/reports/2026-11-29-general-urm-treewidth/urm-serial-audit.py) | 3,969 products, 21,824 cell pairs, 525 arbitrary program runs and eight assembled solves on four trees |
| [Fields and masks](research/reports/2026-11-29-general-urm-treewidth/urm-serial-index-audit.py) | 21,731 bank changes with suffixes, 16,848 scalar probes, 2,400 arbitrary walks including 954 rank carries |
| Complete serial walks | 34 round trips against literal families on four trees, 196 solves, 27,168 blocks, 128 probes including four infeasible and twelve lower scores |
| [Supplied traces](research/reports/2026-11-29-general-urm-treewidth/urm-memory-audit.py) | 87,495 exhaustive traces and 600 longer ones, 294,472 accesses against a direct array |

The complete walks added 469,457,336 units, including 24,592
for the changed banks. They reuse the assembler, cursor and
switch implementations. The memory replay is independent of the
solver and does not test a compiler for the remaining accesses.

Static checks counted 754 Lean files, 1,062 local imports in driver
order and 3,190 distinct axiom queries. The earlier 3,087 queries
remain and each added proof has a query. No whole-word `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom` token was found
in the dossier Lean files. The new Lean delimiter check, Python
and shell syntax, TeX structure, added links and whitespace checks
passed. These checks do not establish elaboration or kernel acceptance.

### Earlier repairs and coordinator handoff

The [rank-loss source](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
matches `4f1c64c3f`. Its index map counts below the value on
the entire token type before restricting the image. The
[Program source](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean)
differs from `7f1910082` only by the axiom queries on `enumerate`
and `solve`. It retains the sorted attachment argument and the
two dimension tests before comparing rows. All 25 focused queries
occur once across nine modules. The [log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
now detects partially written dependency headings and prefixed
duplicate reports. Six positive and 58 negative synthetic fixtures
passed. **The earlier reported sorryAx dependencies still require
a fresh log.**

**Lean UNVERIFIED.** The last Lean change is
`6b33123349a1a858f464b59d58953a147b524a73`. On bakkie use one
fresh trust-zero build per worktree at `-M 49152`. Record the
tested head, exit status and log. Review all diagnostics and kernel
replay. In the dossier run `python3 -B urm-repair-log.py LOG` for
the focused reports and `python3 -B urm-repair-log.py --all LOG`
for all 3,190, allowing only subsets of `propext`,
`Classical.choice` and `Quot.sound`. Inspect in particular
`high_bit`, `operate_eq`, `consume_eq`, `sendAll_eq`, `trial_eq`,
`ascend_eq`, `serial_solver`, `invoice_exact`, `uniform_serial`,
`Memory.execute_eq` and `uniform_memory`.

The [paper source](preprints/general-urm-treewidth/paper.tex)
and both reports are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`
pending the coordinator render. Full bit-time closure remains
written only. Open costs include generating the remaining control,
circuits, constants and ordered ports, routing other inputs,
remaining stacks and buffers, storage and the construction and
size bounds of the required access traces.

## Successor from 94e1bd3ad166 (math-formalize57-197)

**PARTIAL. Lean UNVERIFIED. PDF pending.** The PR ref and source
branch both fetched at `94e1bd3ad16626b2b347c928f5f8ffe9105fd438`.
The hard reset to that commit left the xanthe worktree clean.
This checkout had no configured origin. Fetch used the repository
URL and pushes used a command-local origin for
`research/general-urm-treewidth-ethtight` on draft
[PR #197](https://github.com/derekblair/math-proofs/pull/197).
No existing Lean file changed.

### New source

The 36 new modules contain 104 proof drafts. The
[shared interface](research/reports/2026-11-29-general-urm-treewidth/URMPulseSession.lean) checks the outside
requirements and returns the initial answer. When the guard passes,
the two index functions use the score and restored tapes from that
same evaluation. The [solver](research/reports/2026-11-29-general-urm-treewidth/URMPulseResult.lean) states the optimum,
the size histogram and the restricted inverse laws on a valid nice
decomposition with bounded weights. The [measured bound](research/reports/2026-11-29-general-urm-treewidth/URMPulseUniform.lean)
uses the actual guard outcome in each direction. A failed guard leaves
the program unread and adds $3g+1+2c$ after preparation for $g$ outside
bits and a $c$-bit disabled answer.

* [First-set selection](research/reports/2026-11-29-general-urm-treewidth/URMHeadSweep.lean) replaces the recursive
  stack of pending switches. Each scan retains one candidate and
  one lock. Registers have a fresh lock after the bank pass.
  The [serial mux](research/reports/2026-11-29-general-urm-treewidth/URMHeadMux.lean) adds $18c+4$ to the original
  $3c$ gates, including the payload of a disabled cell.
* [Execution](research/reports/2026-11-29-general-urm-treewidth/URMHeadEval.lean) returns the program and bank,
  releases the registers and preserves the original answer bits and
  suffix. Each [probe](research/reports/2026-11-29-general-urm-treewidth/URMHeadQuery.lean) also restores the
  original bank and releases its conditioned copy. The
  [closed formula](research/reports/2026-11-29-general-urm-treewidth/URMHeadFormula.lean) includes all five block
  scans, both opcode switches and the final pin, even at zero blocks.
* [Forward rank](research/reports/2026-11-29-general-urm-treewidth/URMForwardRank.lean) preserves the accumulated
  sum modulo $2^{m+1}$. The general loops allow repeated
  decisions. For sorted order a [moving bit](research/reports/2026-11-29-general-urm-treewidth/URMPulseSource.lean)
  supplies each next position. The [two loops](research/reports/2026-11-29-general-urm-treewidth/URMPulseRun.lean)
  return empty marker and target tapes. Unranking adds
  $(11m+2)m+6m+4$ for $m$ introduced edges. Ranking adds another
  $4m$ for target delivery and consumption.

| Pushed checkpoints | Scope |
|---|---|
| `9692fec09`, `20b2e891e`, `9ae49c89d` | Forward accumulators, reversible reads, switches and block passes |
| `62a0376e4`, `2f1e457ac`, `1d24fbd14` | Program return, release, conditioned walks and replay |
| `df9b0eca3`, `390a9bb16` | Guard, loops, solver and closed charges |
| `dad62b096`, `d8b2a4675`, `e5d5dc8a6` | Marker, target, mask updates, replay and both bounds |
| `d636e0c19`, `9f5745a6a`, `257f62d84` | Paper, shared solve, branch costs and reports |

### Checks on xanthe

All 53 Python entries in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited zero
with bytecode disabled. The first 52 ran together and the last
one ran separately. No Lean command, build, install or render ran.

| Finite comparison | Observations |
|---|---|
| [Forward sweeps](research/reports/2026-11-29-general-urm-treewidth/urm-forward-audit.py) | 37,477 cases including 18,061 with multiple selectors, 43,690 serial mixes and 38,864 offset sequences |
| Serial evaluator | 1,764 register writes and 588 answers including short sources, 6,746,418 additional units plus 21,420 for 252 bank changes |
| Batched sweeps only | 1,056 logical solves on six trees, 94,861,494 offers, 3,341,508,680 swept bits and 23,864,868,230 additional units excluding serial switches |
| [Outside guard and decision positions](research/reports/2026-11-29-general-urm-treewidth/urm-pulse-audit.py) | 6,141 complete and 4,072 short guard cases, 7,980 arbitrary walks with 1,252 rank carries, 1,064 round trips on four routed programs |

The serial evaluator shares arithmetic with the list reference.
The marker comparison shares the routed probes and checks sorted
literal families. The [signed report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
gives the separate measurements and formulas.

Static checks counted 715 dossier Lean files, 1,009 local imports
in driver order and 3,087 distinct axiom queries. Each new proof
has its own query and the previous 2,983 remain. A whole-word scan
found no `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`
token in the dossier Lean files. The log filter accepted four
synthetic fixtures and rejected 48. New Lean delimiter checks,
Python and shell syntax, TeX structure, added local links and
whitespace checks passed. None of this checks Lean elaboration,
compiled dependencies or kernel acceptance.

### Coordinator handoff

**Lean UNVERIFIED.** The last Lean edit is
`9f5745a6abb75289aae8f180e4c648c27ae56066`.
On bakkie use a single fresh trust-zero build per worktree with
`-M 49152`. Record the tested head, exit status and log. Review
diagnostics, inspect the axiom reports and check kernel replay.
In the dossier run `python3 -B urm-repair-log.py LOG` for the
25 focused reports and `python3 -B urm-repair-log.py --all LOG`
for all 3,087. Require only subsets of `propext`, `Classical.choice`
and `Quot.sound`. Check especially `first_set`, `replay_eq`,
`eval_closed`, `trial_eq`, `uniform_head`, `ascend_eq`,
`session_solver` and `uniform_session`. Confirmation of earlier
`sorryAx` repairs in [rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
and [Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) still needs a fresh log.

The [paper source](preprints/general-urm-treewidth/paper.tex)
and both dossier reports are updated. The unchanged
[PDF](preprints/general-urm-treewidth/paper.pdf) has SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
The coordinator render is pending. The uniform bit-time theorem
remains written only. The measurements assume supplied extents,
ordered ports and fixed layouts. Generating the remaining controllers,
circuits and constants, wiring, fan-out, routing, other stack access,
buffers, loop implementations and storage still require bit bounds.

## Successor from b4ac9dde4ab8 (math-formalize56-197)

**PARTIAL. Lean UNVERIFIED.** On xanthe the fetched PR head
was `b4ac9dde4ab8b4dda2092b0b5ef944e85fd16aba`. Resetting to
that commit before editing left the worktree clean. The requested
remote lane did not exist. The PR ref and
`research/general-urm-treewidth-ethtight` agreed at that head.
Checkpoints were pushed to the requested `lane/math-formalize10-197`
and to the actual head branch of draft [PR #197](https://github.com/derekblair/math-proofs/pull/197).

### Scope of the source

The increment adds 91 proof drafts across 25 new modules and
the existing readers. The [combined estimate](research/reports/2026-11-29-general-urm-treewidth/URMWidthTotal.lean)
extends both named indexing bounds. It retains the earlier gate,
transfer and control counts. The extra sums follow the decoded
tree and the corresponding rows. They are structural charges,
so computing them does not require another pass by the solver.

* [Two bit paths](research/reports/2026-11-29-general-urm-treewidth/URMDispatchTree.lean) select the
  continuation before any fixed field is consumed. [Raw pops](research/reports/2026-11-29-general-urm-treewidth/URMTableRawFetch.lean)
  and [description reads](research/reports/2026-11-29-general-urm-treewidth/URMFusedPayload.lean) use one
  controller. [Child passes](research/reports/2026-11-29-general-urm-treewidth/URMTableRelay.lean) also
  save the fixed bits. Agreement with the buffered readout
  covers all strings. Exact copying of a record assumes a
  bounded complete frame. For $E$ emissions and $S$ child rows
  counted before doubling the passes, the [test count](research/reports/2026-11-29-general-urm-treewidth/URMDispatchCount.lean)
  is $4d(E+S)$. The [bound](research/reports/2026-11-29-general-urm-treewidth/URMDispatchTotal.lean)
  includes both trees' entry points and forks plus a read and
  advance per test and raw and child port traffic.
* [Serial addition](research/reports/2026-11-29-general-urm-treewidth/URMCounterReturn.lean) preserves the
  input and scratch tails and returns the sum in low-bit order.
  The [ordered port interface](research/reports/2026-11-29-general-urm-treewidth/URMCounterAdapter.lean)
  costs $26w+10$ beyond the gates for $w>0$ and bypasses width
  zero. [First-hit probes](research/reports/2026-11-29-general-urm-treewidth/URMCounterRows.lean), scans,
  raw and description reads and three tag writer reserves add
  [at most eight times the framed preparation gates](research/reports/2026-11-29-general-urm-treewidth/URMCounterInput.lean).
  The [next bound](research/reports/2026-11-29-general-urm-treewidth/URMCounterTotal.lean) includes this once.
* [Unary halving](research/reports/2026-11-29-general-urm-treewidth/URMWidthHalf.lean) produces the low
  $h$ bits of the [initial length and stride](research/reports/2026-11-29-general-urm-treewidth/URMWidthBank.lean).
  Charge both words at every read. There are $2(E+S)$ calls
  plus the actual [inspected records](research/reports/2026-11-29-general-urm-treewidth/URMWidthCalls.lean)
  in collection. With $U_h(n)=2(n+1)+h(5n+7)$ the
  [allowance](research/reports/2026-11-29-general-urm-treewidth/URMWidthBudget.lean) is
  $7D[U_h(b(2+d))+U_h(1+3d)]2^{2A}$.

| Pushed checkpoints | Change |
|---|---|
| `e1916ad32`, `95efd14f7`, `ad46c84c7` | Controller, direct and copying readers, finite replay |
| `5ebcf3dd4`, `bfe693060` | Suffixes, headers, site and transfer charges for both walks |
| `b4b6a8502`, `73ec426e7`, `2626fcfd6`, `d71b8c010` | Serial counter, reader integration, measured sum and inspection fixes |
| `58e8fb9df`, `94715d493` | Generate the width words and pay per call through both walks |
| `61d389d03`, `f8fd42e65`, `512cc1c9f` | Paper, reports and combined replay |

### Checks on xanthe

All 51 Python audits listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited
zero with bytecode disabled. They ran separately from the build.
The three new audits were also run in their final versions.

* The [dispatch comparison](research/reports/2026-11-29-general-urm-treewidth/urm-dispatch-audit.py)
  passed 10,578 cases including wrapped counts, short fields,
  excess input and repeated frames. Across 13 trees and 129
  nodes in gap order there were 2,042 raw and 2,042 description
  reads, 4,328 child reads and 81,990 probed records. All
  2,535,957 program bits matched. A separate empty-right join
  incurred two left reads and 16 tests.
* The [serial replay](research/reports/2026-11-29-general-urm-treewidth/urm-counter-tape-audit.py) passed
  47,050 cases covering all 43,690 operand and carry triples
  at widths zero through seven. It matched 56,034 additions
  on tag writes, 332 records and 332 probes.
* The [width replay](research/reports/2026-11-29-general-urm-treewidth/urm-width-bank-audit.py) passed
  1,950 literals at 71 capacities, including 964 nonempty final
  quotients. Generating the two words afresh for 952 rows cost
  615,014 against 2,487,342 allowed.

The combined dispatch replay charged identical cached traces
on every use. It shares the traversal, scan, insertion and
linking code with the reference. These figures exclude the
existing 173,345,450 adder gates.

| Extra charge | Observed units |
|---|---:|
| 44,006 sites, 83,216 tests with reads and moves, 455,358 port operations | 749,012 |
| 4,344,026 serial additions | 944,836,600 |
| 90,402 pairs of generated words | 47,166,729 |
| Total | 992,752,341 |

Static checks counted 679 Lean modules and 958 local imports in
driver order. All 2,892 previous axiom queries remain. Each
new proof has a query, giving 2,983 distinct queries. A whole-word
scan found no `sorry`, `sorryAx`, `admit`, `native_decide` or
`axiom` token in the Lean files. Changed Lean delimiters, Python
and shell syntax, local links, TeX structure and whitespace
checks passed. The log filter accepted four synthetic fixtures
and rejected 48. These checks cannot establish elaboration,
dependencies in the compiled proofs or kernel acceptance.

### Coordinator handoff

**Lean UNVERIFIED.** The last Lean edit is
`94715d4933cf761d13b87af673dacebae4b9e566`. No Lean command,
build, install or render ran on xanthe. On bakkie use a single
fresh trust-zero build per worktree with `-M 49152`. Record
the exact tested head, log and exit status, examine diagnostics
and check kernel replay separately. In the dossier use
`python3 -B urm-repair-log.py LOG` for the 25 focused reports and
`python3 -B urm-repair-log.py --all LOG` for all 2,983.
Require only subsets of `propext`, `Classical.choice` and
`Quot.sound`. In particular check `routeRow_eq`, `routeRelay_eq`,
`uniform_dispatch`, `execute_eq`, `uniform_counters`, `halve_eq`,
`uniform_width` and the downstream handoff solver. Earlier
`sorryAx` reports for [rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean) and
[Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) still need a fresh log.

The [TeX](preprints/general-urm-treewidth/paper.tex) and both
reports are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
Coordinator render pending. The uniform bit-time theorem remains
written only. The measured costs assume ordered ports, fixed
block extents and layouts. Controller and circuit generation,
routing, wiring and fan-out, remaining constants, other loops,
buffers, stack operations, variable transfers and storage remain open.

## Successor from 272ad5d5097a (math-formalize55-197)

**PARTIAL. Lean UNVERIFIED.** The worktree was clean at
`697c9a18b10a38701c01612e1b1b0af54d1ce33e`. Fetching
`research/general-urm-treewidth-ethtight` and merging with
`--ff-only` confirmed that it already matched the remote head.
This preserved 11 commits after `272ad5d5097a`. Checkpoints
went to the same draft [PR #197](https://github.com/derekblair/math-proofs/pull/197).

### Scope of the source

The 26 modules already on the fetched head add 76 proof drafts.
The [sign recount](research/reports/2026-11-29-general-urm-treewidth/URMForestRecountUnary.lean) includes
forget and edge trials as well as joins. The [plan comparison](research/reports/2026-11-29-general-urm-treewidth/URMForestRecountPlan.lean)
retains multiplicities and zero masses through the
[root results](research/reports/2026-11-29-general-urm-treewidth/URMForestRecountRoot.lean) and
[restricted probes](research/reports/2026-11-29-general-urm-treewidth/URMForestRecountIndex.lean).
It shares trial rows and success tests. The [field reader](research/reports/2026-11-29-general-urm-treewidth/URMFusedFold.lean)
feeds the [job stacks](research/reports/2026-11-29-general-urm-treewidth/URMFusedBank.lean) in two passes.
It agrees on [generated descriptions](research/reports/2026-11-29-general-urm-treewidth/URMFusedExecute.lean)
and charges [row and seed ports](research/reports/2026-11-29-general-urm-treewidth/URMFusedTotal.lean) once
before either walk. These changes still need Lean verification.

The new 24 modules add 64 proof drafts. The [job stop](research/reports/2026-11-29-general-urm-treewidth/URMHandoffStop.lean)
returns the insertion stack. Each parent requests one
[row](research/reports/2026-11-29-general-urm-treewidth/URMHandoffPop.lean) at a time. A [unary group](research/reports/2026-11-29-general-urm-treewidth/URMHandoffUnary.lean)
loads its word directly. At a join [save the left words and
stage the right words](research/reports/2026-11-29-general-urm-treewidth/URMHandoffBranches.lean).
[Restoration](research/reports/2026-11-29-general-urm-treewidth/URMHandoffRestore.lean) reverses the left words
onto a marked stack for the [outer loop](research/reports/2026-11-29-general-urm-treewidth/URMHandoffJoin.lean).
The [terminal probe](research/reports/2026-11-29-general-urm-treewidth/URMHandoffRoot.lean) can stop at the first
equality. The state needs no list of released entries.

The [transition comparison](research/reports/2026-11-29-general-urm-treewidth/URMHandoffStep.lean) projects
the live stack to a list for the proof. It extends to
[all observation lengths](research/reports/2026-11-29-general-urm-treewidth/URMHandoffSample.lean). The
[stack invariant](research/reports/2026-11-29-general-urm-treewidth/URMHandoffInvariant.lean) gives complete
rows. On a generated description with enough steps, the
[terminal bits](research/reports/2026-11-29-general-urm-treewidth/URMHandoffExact.lean) are the exact ordered
table encoding with its stop. The [reader](research/reports/2026-11-29-general-urm-treewidth/URMHandoffInput.lean)
and [solver](research/reports/2026-11-29-general-urm-treewidth/URMHandoffSolver.lean) preserve the suffix,
optimum, histogram and inverse maps under the previous hypotheses.

Allow $2W$ per output row. At a join with $l$ left operands
and $p$ pairs add $(6W+5)l+2W(l+p)$. The [local bounds](research/reports/2026-11-29-general-urm-treewidth/URMHandoffCost.lean)
and [subtree induction](research/reports/2026-11-29-general-urm-treewidth/URMHandoffTree.lean) give
$S_{\rm hand}+6E_{\rm out}\le8S_{\rm job}+S_{\rm attach}$.
[Both indexing directions](research/reports/2026-11-29-general-urm-treewidth/URMHandoffTotal.lean) include
this structural charge once with five more powers of the input factor.

| New checkpoints | Change |
|---|---|
| `0517a1e61`, `3c0f7c74b`, `a8093db05` | Pop, consume, retain the table and reserve its drain |
| `9f4be8843`, `9a68331a7`, `67d80a135` | Operand stacks, Python replay, transitions, input and solver |
| `c530713ac`, `c57e73636` | Space, transfers and both walks |
| `9277f9161` | Complete physical stacks and terminal encoding |
| `8f2b5212e`, `f750db252`, `4674141e9` | Source inspection fixes for names, induction and suffixes |
| `03157b040`, `62d73fcde` | TeX and both reports |

### Checks on xanthe

All 48 Python audits in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited zero with
bytecode disabled. The [handoff audit](research/reports/2026-11-29-general-urm-treewidth/urm-handoff-audit.py)
passed 1,600 nested cases and 11,200 root probes, including
2,744 early hits and 560 hits on repeated keys. Per order, 13
trees and 129 nodes yielded 1,983 pops, 1,928 unary groups,
21 left operands and 215 pairs. The register and probe traces
and all 2,535,957 program bits matched. The extra 3,180,569 units
give 805,822,536 before gates in array order and 805,960,374 in
gap order, retaining the full drain allowance. This audit shares
the producer, operand codec, insertion, right scan and root
comparison. It uses parsed groups and a job list.

The separate [field replay](research/reports/2026-11-29-general-urm-treewidth/urm-fused-audit.py) matched both
live job stacks and passed 4,032 port cases, including 1,464
truncations. Its 137,392 port bits and 152,043 input advances
cost 426,827. The [modular audit](research/reports/2026-11-29-general-urm-treewidth/urm-radix-audit.py) checked
2,134,929 coefficients, including 29,702 negative projections.

Static checks found 654 modules, 914 local imports in driver order
and 2,892 distinct axiom queries, retaining all 2,752 from the
requested head. Each of the 140 new proof drafts since that head
has a query. The Lean sources have no whole-word `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom` tokens.
New Lean delimiters, Python syntax, shell syntax, local links,
TeX structure, replay arithmetic and whitespace checks passed.
The log filter accepted four synthetic fixtures and rejected
48. These checks cannot establish Lean elaboration or kernel
acceptance.

### Coordinator handoff

**Lean UNVERIFIED.** The last Lean edit was
`4674141e9e8bb9487daab016b6467488c20adcfd`. No Lean command,
build, install or render ran on xanthe. On bakkie record the
actual tested head, fresh trust-zero build log and exit status,
using `-M 49152` and one build per worktree. Inspect diagnostics
and replay the kernel checks separately. From the dossier run
`python3 -B urm-repair-log.py LOG` for the 25 focused reports
and `python3 -B urm-repair-log.py --all LOG` for all queries.
Require only subsets of `propext`, `Classical.choice` and `Quot.sound`.
Check `recount_plan`, `recount_indices`, `uniform_delivery`,
`Handoff.sample_eq`, `root_bits`, `balance`, `handoff_solver`
and `uniform_handoff` in particular. The earlier `sorryAx`
reports for rank loss and Program await a fresh coordinator log.

The [TeX](preprints/general-urm-treewidth/paper.tex) and both
reports are current. The [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
Coordinator rebuild pending. The full bit-time theorem remains
written only. Remaining costs include dispatch on decoded
dimensions, circuit and constant construction, other buffers,
loops and stacks, wiring, fan-out and input routing.

## Successor from 18265741997b (math-formalize54-197)

**PARTIAL. Lean UNVERIFIED.** The xanthe worktree initially
reported HEAD `4373faf21719` with 14 modified files and 86
untracked files. After fetching the PR branch, every one of
these files matched a tracked file at the fetched head.
A separate Git index confirmed the complete worktree matched
`18265741997b96936f8074263ed907e386634295`. Advancing the
index and fast-forwarding the lane left a clean worktree.
The files were from the intervening PR commits. No predecessor
content was discarded or recommitted. The new commits went to
`research/general-urm-treewidth-ethtight` on the existing draft
[PR #197](https://github.com/derekblair/math-proofs/pull/197).

### Rank loss at circuit outputs

The [new check](research/reports/2026-11-29-general-urm-treewidth/URMForestRankCheck.lean)
uses [joinTrial_eq](research/reports/2026-11-29-general-urm-treewidth/URMForestJoin.lean)
and the [canonical pin bijection](research/reports/2026-11-29-general-urm-treewidth/URMPinTransport.lean)
to carry [rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
and the [labelled sum](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean)
to the final key. Recomputing the sign from the number of merged
classes and the live ranks in that key gives the whole ordered
join list over any commutative ring. This retains repeated keys
and all their coefficients. The earlier rank-loss and Program
repairs are unchanged. No fresh bakkie log was available to
resolve their reported `sorryAx` dependencies.

### Child attachment in the linker

* The [cursor](research/reports/2026-11-29-general-urm-treewidth/URMAttachFeed.lean)
  delivers pairs to the job stacks without building a task list.
  [Unary groups](research/reports/2026-11-29-general-urm-treewidth/URMAttachSeeds.lean)
  and restored left groups read one fixed operand each. At joins
  [stage](research/reports/2026-11-29-general-urm-treewidth/URMAttachStage.lean)
  the right operands once. The [inner scan](research/reports/2026-11-29-general-urm-treewidth/URMAttachScan.lean)
  rewinds only the matched prefix. The [outer loop](research/reports/2026-11-29-general-urm-treewidth/URMAttachJoin.lean)
  receives the original bits for each left operand. [Space](research/reports/2026-11-29-general-urm-treewidth/URMAttachSpace.lean)
  on the two right stacks fits the right table extent.
* On arbitrary streams the result agrees with the earlier
  paired prefix. The [key induction](research/reports/2026-11-29-general-urm-treewidth/URMAttachKeys.lean)
  and the [action counts](research/reports/2026-11-29-general-urm-treewidth/URMAttachGroups.lean)
  give a stronger [invariant](research/reports/2026-11-29-general-urm-treewidth/URMAttachFull.lean)
  for [generated descriptions](research/reports/2026-11-29-general-urm-treewidth/URMAttachAligned.lean).
  Every child stream has the right number of groups, every
  payload has a task, and every cursor ends empty. The
  [released bits](research/reports/2026-11-29-general-urm-treewidth/URMAttachReleased.lean)
  recover the producer's ordered keys with arbitrary trailing data.
* The [step](research/reports/2026-11-29-general-urm-treewidth/URMAttachStep.lean)
  and [run](research/reports/2026-11-29-general-urm-treewidth/URMAttachRun.lean)
  preserve all previous charges. The [new counter](research/reports/2026-11-29-general-urm-treewidth/URMAttachTrace.lean)
  uses [action headers](research/reports/2026-11-29-general-urm-treewidth/URMAttachAllowance.lean)
  and a [subtree reserve](research/reports/2026-11-29-general-urm-treewidth/URMAttachBound.lean).
  The draft inequality is
  $S_{\rm attach}+8E_{\rm out}\le(12+9W_{\rm op})L_{\rm desc}+8S_{\rm job}$.
  The [link](research/reports/2026-11-29-general-urm-treewidth/URMAttachLink.lean)
  and [reader](research/reports/2026-11-29-general-urm-treewidth/URMAttachInput.lean)
  feed the [solver](research/reports/2026-11-29-general-urm-treewidth/URMAttachSolver.lean)
  under the same hypotheses. The [extra allowance](research/reports/2026-11-29-general-urm-treewidth/URMAttachBudget.lean)
  is polynomial times $2^A$ for [both directions](research/reports/2026-11-29-general-urm-treewidth/URMAttachUniform.lean).

| Pushed checkpoints | Change |
|---|---|
| `0c23e4eac` | Canonical sign recount and focused log checks |
| `f650cbdf1`, `3db578d72`, `3d53312cb` | Cursor, right operand stack, scans and replay |
| `1845e7c57`, `39e23a9b7` | Subtree bound, measured traversal and head rewrite |
| `497c832d6`, `28e77b198` | Input, signed solver and both walks |
| `0e183ad05`, `8a56e6222` | Ordered keys, group lengths and exhaustion |
| `4e4f5c88f`, `c83005afd` | Recount replay, suffix on hits, fixed reads and space |
| `4ff6d5f36`, `5515de108` | TeX and both reports |

### Evidence from xanthe

All 46 Python audits listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero in separate Python 3.14.4 processes with bytecode
writes disabled. The [projection audit](research/reports/2026-11-29-general-urm-treewidth/urm-projection-audit.py)
was rerun after extending it. Its 338 synthetic child pairs
gave 2,450 distinct codes counted within pairs, 1,898 rejections
and 552 successes. There were 224 negative signs, 256 losses of
multiple values and 110 keys reached with both signs within a
pair. Both enumerators share the numbered scan. The 31,183
restricted images and the class audit's 82,018 cells also passed.

The [attachment replay](research/reports/2026-11-29-general-urm-treewidth/urm-attach-audit.py)
passed 3,175 synthetic cases including 590 partial passes.
Each order on 13 trees and 129 nodes matched 2,042 delivered
pairs, the register trace and all 2,535,957 program bits.
The replay shares the earlier producer and register routines.
There were 1,928 unary groups and four joins with 21 right
operands, 21 left operands and 215 pairs. Right storage peaked
at 9,170 bits.

| Order | Reads | Writes | Moves | Tests | Added | Total before gates |
|---|---:|---:|---:|---:|---:|---:|
| Array | 1,671,432 | 294,520 | 1,965,952 | 162,232 | 4,094,136 | 802,215,140 |
| Gap | 1,671,432 | 294,520 | 1,965,952 | 162,232 | 4,094,136 | 802,352,978 |

Static checks found 604 modules, 823 local imports in driver
order and 2,752 distinct axiom queries. The 22 new modules add
66 proof drafts with one query each. All 2,686 earlier queries
remain. No whole-word `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`
tokens were found in dossier Lean sources. New Lean delimiters,
Python syntax, shell syntax, TeX structure, added local links,
cost arithmetic and whitespace checks passed. The log filter
accepted four synthetic fixtures and rejected 40. None of these
checks establishes Lean elaboration or kernel acceptance.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** No Lean command, build, install
or render ran on xanthe. The last Lean edit was
`c83005afde318ffc91204fdef0845df31f2b54d6`. On bakkie record
the exact head and exit status of one fresh trust-zero build
per worktree with `-M 49152`. Check every diagnostic and replay
the kernel checks separately. From the dossier at the built head
use [the log filter](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py)
on the plain build log.

1. Run `python3 -B urm-repair-log.py LOG` for 17 focused reports.
   Six checks join the eleven predecessor queries. They cover
   resize, canonical counts, trial loss, trial
   mass, recount of one action and the full ordered join.
2. Run `python3 -B urm-repair-log.py --all LOG` and require only
   subsets of `propext`, `Classical.choice` and `Quot.sound`.
   In addition to the predecessor checks inspect
   `scan_eq`, `tree_balance`, `sample_eq`, `fee_prefix`, `link_bound`,
   `generated`, `released`, `named_bound`, `uniform_attach` and `attach_solver`.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md)
and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
Coordinator rebuild pending. The full bit-time proof remains
written only. Open costs include field delivery to ports,
materializing payloads and actions, storing released entries,
remaining readers, buffers and stacks, dispatch on dimensions,
constructing circuits and constants, wiring and fan-out.

## Successor from 47b2f5fa0145 (math-formalize53-197)

**PARTIAL. Lean UNVERIFIED.** The worktree was clean at
`47b2f5fa014525e7277febd164cbe7c1b3c5b503`. There was no configured
origin. Fetching the PR branch with a command-scoped origin for
[math-proofs](https://github.com/derekblair/math-proofs) and checking
the fast-forward found no newer head. All pushes target
`research/general-urm-treewidth-ethtight` on the existing draft
[PR #197](https://github.com/derekblair/math-proofs/pull/197).
The last Lean edit is `a5ccf14fa7e0d9ea12fb4bd0db79cdf91ec2968a`.

### Rank loss and earlier placeholders

I traced the two images in [indexed_count](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean),
the identification of the row values, the subset argument after
compression and the resize at a successful join. The rank index
counts all tokens even when the image skips or repeats tokens.
[projected_mass](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean) uses both parts of
the loss conclusion. The [program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) uses the
array order in the attached sort and the two dimension equality
decisions before the readout. This inspection found no new source
defect. No fresh bakkie log was available. Both rank loss and
the repairs after `verify-20261227a` remain **UNVERIFIED**.

The [log filter](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py) could accept a truncated
duplicate report after a complete one. It now checks the body of
each recognized report header, catches error diagnostics with
and without diagnostic codes, and rejects whole-word placeholders.
The self-test accepted four synthetic logs and rejected 23.
This is evidence about parsing only.

### Access to the linker table

* [The table](research/reports/2026-11-29-general-urm-treewidth/URMIndexFormat.lean) marks keys one bit at a time
  and stores operands at fixed width. [Probing](research/reports/2026-11-29-general-urm-treewidth/URMIndexProbe.lean)
  restores the compared query prefix. [Search](research/reports/2026-11-29-general-urm-treewidth/URMIndexSearch.lean)
  skips unequal rows, updates the first hit or appends at the stop,
  then restores the earlier rows. The suffix under the stop is
  arbitrary. The new [loop](research/reports/2026-11-29-general-urm-treewidth/URMIndexLoop.lean) keeps the table
  on the stack between jobs. Only the node stop [drains](research/reports/2026-11-29-general-urm-treewidth/URMIndexDrain.lean)
  it. [Gather](research/reports/2026-11-29-general-urm-treewidth/URMIndexGather.lean) recovers the old output
  and job price, including the order of competitions.
* The [extent](research/reports/2026-11-29-general-urm-treewidth/URMIndexExtent.lean) above the stop is bounded by
  the price of already processed pairs. [Setup, insertions and drain](research/reports/2026-11-29-general-urm-treewidth/URMIndexBound.lean)
  cost at most $15J^2$ for node job price $J$. The [transition](research/reports/2026-11-29-general-urm-treewidth/URMIndexStep.lean)
  and [traversal](research/reports/2026-11-29-general-urm-treewidth/URMIndexRun.lean) retain the old state and job
  counter. The [terminal probe](research/reports/2026-11-29-general-urm-treewidth/URMIndexLookup.lean) on delivered
  rows gives the [same catalog](research/reports/2026-11-29-general-urm-treewidth/URMIndexRoot.lean). The combined
  extra work is bounded by
  $15S_{\rm job}^2+11K_b+4+7S_{\rm job}$. Earlier comparison
  gates are counted once.
* The [reader](research/reports/2026-11-29-general-urm-treewidth/URMIndexInput.lean) produces the same program,
  guard and suffix. The [solver draft](research/reports/2026-11-29-general-urm-treewidth/URMIndexSolver.lean)
  retains the signed optimum, histogram and inverse maps with
  the previous hypotheses. The [allowance](research/reports/2026-11-29-general-urm-treewidth/URMIndexBudget.lean)
  absorbs the squared polynomial coefficient, using the existing
  $2^{2A}$ factor. [Both walks](research/reports/2026-11-29-general-urm-treewidth/URMIndexUniform.lean) include
  the new counters from this run.

| Pushed checkpoints | Change |
|---|---|
| `42d1d971d` | Axiom log diagnostics and malformed duplicate tests |
| `c96459d45`, `26eae1043` | Tape, prefix restoration, search and replay |
| `3b89a8ee1`, `b16d18134`, `c342554d9` | Job opcodes, extent, local bounds and traversal |
| `7403c880d`, `5dcc2821a` | Terminal scan, catalog, execution and replay |
| `cdcc1a0ad`, `a5ccf14fa` | Named input, solver, both walks and proof cleanup |
| `380989e62` | TeX and both reports |

### Checks on xanthe

All 45 Python audits in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited zero.
They ran sequentially in separate Python 3.14.4 processes with
`-B`. The [projection audit](research/reports/2026-11-29-general-urm-treewidth/urm-projection-audit.py) included
31,183 restricted rank images, 3,511 small masks and 180 boundary
masks. The [class replay](research/reports/2026-11-29-general-urm-treewidth/urm-class-audit.py) checked 82,018
cells and 81,706 local sums.

The [linker replay](research/reports/2026-11-29-general-urm-treewidth/urm-index-tape-audit.py) passed 2,793
independent insertion cases and 2,800 terminal queries. In each
order it checked 13 trees, 129 nodes, 2,042 pairs and 59
competitions. All 1,983 returned rows matched the list oracle,
as did the clock, instruction events and 2,535,957 program bits.
The replay uses the paired jobs in reverse order and shares
producer and register code with the earlier checks.

| Work | Probes | Reads | Writes | Moves | Tests | Sum |
|---|---:|---:|---:|---:|---:|---:|
| Node tables, array | 81,978 | 159,328,675 | 159,327,009 | 318,655,684 | 88,392,883 | 725,704,251 |
| Node tables, gap | 81,990 | 159,355,731 | 159,354,065 | 318,709,796 | 88,409,379 | 725,828,971 |
| Terminal, each order | 13 | 1,365 | 1,092 | 2,457 | 1,742 | 6,656 |

The separate table and scratch peaks were 204,493 and 204,492
bits. The replay checked the extent at every insertion and the
quadratic bound at every node. All 13 terminal queries hit on
the first row. The new modeled totals before gates are
798,121,004 in array order and 798,258,842 in gap order.

Static checks found 582 dossier modules, 790 local imports in
driver order and 2,686 distinct axiom queries. The 20 new
modules have 70 theorem drafts with one query each. All 2,616
predecessor queries remain. There are no whole-word `sorry`,
`admit`, `sorryAx`, `native_decide` or `axiom` tokens in the
dossier Lean files. The new Lean delimiters, Python syntax,
`bash -n`, TeX structure, added local links, access arithmetic
and `git diff --check` passed. Source checks cannot detect
elaborator-generated placeholders.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** No Lean command, build, install or
PDF render ran on xanthe. On bakkie record the exact head and
run one fresh trust-zero build per worktree with `-M 49152`.
Check the exit status and all diagnostics. From the dossier at
the built head run `python3 -B urm-repair-log.py --all LOG` on
the plain log. Require all axiom sets to be subsets of
`propext`, `Classical.choice` and `Quot.sound`. Replay the kernel
checks separately.

1. Check the eleven focused reports first using the filter without
   `--all`. They cover `indexed_count`, `row_count`, `entry_loss`,
   `combine_loss`, `projected_mass`, `sorted_attach`,
   `instDecidableEqState`, `enumerate`, `enumeration`, `solve` and
   `solve_spec`.
2. Include the predecessor checks below. For the new modules
   inspect `probe_eq`, `search_tape`, `drain_tape`, `run_task`,
   `resume_pair`, `gather_eq`, `cost_le`, `sample_agrees`, `lookup_eq`,
   `execute_tape`, `finish_terminal`, `named_bounds`, `access_le`,
   `uniform_index` and `index_solver` in the `IndexTape` namespace.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
Coordinator rebuild pending. The full bit-time proof remains
written only. Field delivery, materializing and storing lists,
attaching tasks to child rows, remaining buffers and stacks,
dimension routing and dispatch, circuit and constant construction,
wiring and fan-out remain open.

## Successor from 1bb880ab7f43 (math-formalize52-197)

**PARTIAL. Lean UNVERIFIED.** The worktree was clean at
`1bb880ab7f4330bd23cdacc4415f0fa00045c954`. It had no configured
origin. With a command-scoped origin for [math-proofs](https://github.com/derekblair/math-proofs),
the fetch and fast-forward check found the requested PR branch
already at that head. Checkpoints went to `research/general-urm-treewidth-ethtight`
on the existing draft [PR #197](https://github.com/derekblair/math-proofs/pull/197).
The last Lean edit is `08f10ebb338fb3e15b63a8b8e34054dcaaac802a`.

### Rank loss and the previous build failure

The first inspection covered [rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean),
[projection](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean) and the
[program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean). The lower count ranges over
all tokens. Only the witnesses for the two images are restricted.
The join removes the resize before applying the subset result to
the emitted entry. The program specializes the sort to the array
order and supplies equality for both dependent pairs before
readout. I found no further source defect at these sites. No fresh
bakkie log was available. The repairs for `verify-20261227a` and
the earlier rank-loss findings remain **UNVERIFIED**.

[The log checker](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py) retains the focused
check for `indexed_count`, `row_count`, `entry_loss`, `combine_loss`,
`projected_mass`, `sorted_attach`, `instDecidableEqState`, `enumerate`,
`enumeration`, `solve` and `solve_spec`. The new `--all` option
requires a report for every query in the checked-out dossier.
It expands the short queries in six early files by their file
namespace. Synthetic tests accepted three fixtures and rejected
eleven, including truncated, malformed, duplicate, missing and
nonstandard reports. This checks the filter only.

### Waiting operands and local jobs

* The [writer](research/reports/2026-11-29-general-urm-treewidth/URMOperandWrite.lean) and
  [reader](research/reports/2026-11-29-general-urm-treewidth/URMOperandRead.lean) implement a block with a
  leading zero and one marker after every fixed word. From field
  delivery, $P=j+1+jW_{\rm op}$ cells cost $4P+2(j+1)$ including
  head moves and tests. This replaces the earlier $2P+6(j+1)$.
  The [free cells](research/reports/2026-11-29-general-urm-treewidth/URMOperandSpace.lean) at return give
  the exact extent above the caller. The [path bound](research/reports/2026-11-29-general-urm-treewidth/URMOperandDepth.lean)
  uses the number of right descents at joins.
* The [dispatcher](research/reports/2026-11-29-general-urm-treewidth/URMOperandStep.lean) uses the recovered
  words and the job stacks. The [subtree proof](research/reports/2026-11-29-general-urm-treewidth/URMOperandRun.lean)
  and [first halt](research/reports/2026-11-29-general-urm-treewidth/URMOperandStop.lean) retain the caller's
  live contents, input suffix, program and other counters. The
  [solver](research/reports/2026-11-29-general-urm-treewidth/URMOperandSolver.lean) still gives the signed
  optimum, histogram and inverse maps under the same hypotheses.
* [Local assembly](research/reports/2026-11-29-general-urm-treewidth/URMJobPairs.lean) consumes the paired
  prefix and pushes code and marked keys. The [loop](research/reports/2026-11-29-general-urm-treewidth/URMJobLoop.lean)
  replays the jobs in reverse order. Each pair with $u$ key bits
  and $r$ operand words costs $22+11u+(17+4W_{\rm op})r$. Each
  node adds seven. There are [at most three words](research/reports/2026-11-29-general-urm-treewidth/URMJobArity.lean)
  per pair. The [two stacks](research/reports/2026-11-29-general-urm-treewidth/URMJobSpace.lean) use
  $4+2u+(3+W_{\rm op})r$ cells per pair and one node stop.
* The [meter](research/reports/2026-11-29-general-urm-treewidth/URMJobMeter.lean) returns the state and
  cumulative job work in one traversal. The [trace](research/reports/2026-11-29-general-urm-treewidth/URMJobTrace.lean)
  identifies this work on the released bits with the sum of local
  gather prices. The [bound](research/reports/2026-11-29-general-urm-treewidth/URMJobTree.lean) is
  $(80+11K_b+12W_{\rm op})D2^A$. The [two walk estimates](research/reports/2026-11-29-general-urm-treewidth/URMJobUniform.lean)
  include that charge alongside the earlier ledger with the
  waiting charge replaced and the writer charge retained.

| Pushed checkpoints | Change |
|---|---|
| `86309bc31` | Full coverage option for the axiom log |
| `274dd3994`, `b333951bd`, `f22e355e3` | Operand tape, traversal, replay and solver |
| `2221fa21b`, `688c6d62e`, `60389d63e` | Job code, local execution, replay and price |
| `deaa7e43e`, `77b72a14d` | Paper and both reports |
| `a4e0ca261` | Job meter and trace on the released description |
| `89e06ba0c`, `08f10ebb3` | Proof reductions and explicit multiplication order |

### Evidence on xanthe

All 44 Python audits listed by [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited
zero with Python 3.14.4 and `-B`. The first 43 ran sequentially
in separate processes and the new job audit ran separately.
The projection checks included 31,183 restricted rank images,
3,511 small masks and 180 boundary masks. The class replay
checked 82,018 cells and 81,706 local sums.

The [operand audit](research/reports/2026-11-29-general-urm-treewidth/urm-operand-audit.py) passed 10,479
nested cases. On 13 trees per order its four joins held 21
operands. The [job audit](research/reports/2026-11-29-general-urm-treewidth/urm-job-audit.py) passed 10,899
small examples. In both orders it checked 129 nodes, 2,042
pairs, 79,328 key bits, 4,098 operand words and 59 competitions.
The keys, operands, clocks, events and all 2,535,957 program
bits matched. These replays share producer and register code.

| Per order | Reads | Writes | Moves | Tests | Work | Peak cells |
|---|---:|---:|---:|---:|---:|---:|
| Waiting tape | 11,785 | 11,785 | 23,570 | 50 | 47,190 | 9,171 |
| Job stacks, including plain key output in work | 3,083,954 | 3,163,282 | 6,247,236 | 112,457 | 12,606,929 | 381,733 |

The job peak counts just the two stacks. The allowance using
observed key lengths and three words per pair was 18,399,837.
Replacing 23,720 in the preceding writer totals by 47,190 and
adding 12,606,929 gives 72,410,097 in array order and 72,423,215
in gap order before gates.

Static checks found 562 Lean modules, 757 local imports in driver
order and 2,616 distinct axiom queries. All 2,544 previous queries
remain. The 22 new modules contain 72 theorem drafts with one
query each. The dossier Lean files contain no whole-word `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom` tokens. Python syntax,
`bash -n`, new Lean delimiters, TeX structure, changed local links,
ledger arithmetic and `git diff --check` passed. These checks
cannot detect elaborator-generated placeholders.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** No Lean command, build, install or
PDF render ran on xanthe. On bakkie record the exact head and
run one fresh trust-zero build per worktree with `-M 49152`.
Check the exit status, all diagnostics, and every axiom set for
dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
From the dossier at the built head run `python3 -B urm-repair-log.py --all LOG`
on the plain log. The focused mode without `--all` can isolate the
eleven earlier queries. Perform kernel replay separately. In
addition to the pending predecessor checks inspect `restore_body`,
`peak_bound`, `play_task`, `resume_pair`, `gather_eq`, `march_prefix`,
`first_halt`, `tape_solver`, `fee_prefix`, `fee_release` and `uniform_jobs`.

The [paper source](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
Coordinator rebuild pending. Full bit time remains a written
argument. The current prices start with delivered fields and
paired streams. Open costs include producing those streams,
materializing lists, attaching tasks, accessing the insertion
table, remaining buffers and stacks, dimension routing and
dispatch, circuit and constant construction, wiring and fan-out.

## Successor from cefd50e0a811 (math-formalize51-197)

**PARTIAL. Lean UNVERIFIED.** The worktree was clean at
`cefd50e0a811cde53567e0df92fc92239ca1e222`. There was no configured
origin. A command-scoped origin for [math-proofs](https://github.com/derekblair/math-proofs)
fetched `research/general-urm-treewidth-ethtight`. The fast-forward
check found no newer commit. All pushes went to the same draft
[PR #197](https://github.com/derekblair/math-proofs/pull/197).
The final Lean edits in this increment are at
`2d32b4c1990ab0ffab85857683a817d56335c966`.

### Earlier diagnostics first

No new bakkie log was available. The `verify-20261227a` failure
and earlier rank-loss checks remain pending. The inspection found
no new source defect at those sites, so the following proofs are
unchanged.

* [Rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean) uses the lower count
  on the full token type, but compares images on the restricted
  witnesses. Check `indexed_count`, `row_count`, `entry_loss`,
  `combine_loss` and [projected_mass](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean).
* [Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) specializes the attached
  sort to the array order and gives the nested dependent pairs
  an explicit equality decision. Check `sorted_attach`,
  `instDecidableEqState`, `enumerate`, `enumeration`, `solve` and
  `solve_spec` for generated placeholders as well as errors.

The new [log filter](research/reports/2026-11-29-general-urm-treewidth/urm-repair-log.py) takes one
plain Lean log. From the dossier directory run
`python3 -B urm-repair-log.py LOG` after the fresh build. It requires
a complete report for each of those eleven fully qualified names,
rejects duplicates among them and flags nonstandard dependencies in
the reports it parses. `--self-test` accepted two good synthetic
fixtures and rejected six bad ones. This is only a diagnostic aid.
It cannot establish the head, successful exit, full query coverage
or kernel replay.

### Bit stacks for the raw pile and description

The new source is under `Forest.Stream.Spool`. It supplies one
implementation of the earlier paired writers, starting with the
bits delivered by a successful trial.

1. [Transfers](research/reports/2026-11-29-general-urm-treewidth/URMSpoolBits.lean) and the
   [five stacks](research/reports/2026-11-29-general-urm-treewidth/URMSpoolBank.lean) copy each arriving
   key bit in one pass to the pile and a field temporary. Two
   local bodies and two mark stacks retain the description fields.
   [Closing a nested group](research/reports/2026-11-29-general-urm-treewidth/URMSpoolGroups.lean)
   uses a stop on the action marks and preserves the flat raw list.
2. [Trial callbacks](research/reports/2026-11-29-general-urm-treewidth/URMSpoolTrials.lean), the
   [admitted stack](research/reports/2026-11-29-general-urm-treewidth/URMSpoolCodes.lean) and
   [child scans](research/reports/2026-11-29-general-urm-treewidth/URMSpoolScan.lean) feed this bank
   in reverse order. A take precedes the skip in the callback
   order. The final action list still has the skip first. An
   occupied slot can suppress a group before delivery.
3. [Node completion](research/reports/2026-11-29-general-urm-treewidth/URMSpoolArchive.lean) returns
   the reversed raw records with each field in its original bit
   order. [Collection](research/reports/2026-11-29-general-urm-treewidth/URMSpoolLayer.lean) uses the
   actual pile and the word reader. [Tree traversal](research/reports/2026-11-29-general-urm-treewidth/URMSpoolTree.lean)
   threads one archive through both children. Before release it has
   $2L_{\rm desc}+1$ live cells. The [two-head loop](research/reports/2026-11-29-general-urm-treewidth/URMSpoolHead.lean)
   and [first stop](research/reports/2026-11-29-general-urm-treewidth/URMSpoolExtent.lean) cover marked
   and plain destinations and unary headers with arbitrary dirty cells.
4. [Input comparison](research/reports/2026-11-29-general-urm-treewidth/URMSpoolInput.lean) and the
   [solver](research/reports/2026-11-29-general-urm-treewidth/URMSpoolSolver.lean) preserve the program,
   guard, unread suffix, signed optimum, histogram and inverse maps.
   [Both walks](research/reports/2026-11-29-general-urm-treewidth/URMSpoolUniform.lean) add the measured
   writer work to the earlier ledger, keeping overlapping write
   allowances. The draft gives $W_{\rm put}\le40L_{\rm desc}+5$.
   With earlier sum $Z\ge 2L_{\rm desc}$ this costs at most $21Z+5$
   altogether. Five extra powers of the input factor suffice.

| Pushed checkpoints | Work |
|---|---|
| `7d8de02f3` | Focused check of eleven axiom reports |
| `80f28b6b1`, `81bd26992` | Stack primitives, frames, trial callbacks and finite replay |
| `4106d1b5e`, `62c70bf99` | Archive, word collector, named input, solver and walk bounds |
| `5ce78eeb1`, `928271866` | Simultaneous key delivery, two heads and first stop |
| `5cb1f58a9`, `b6ad105ae` | Paper source and both reports |
| `2d32b4c19` | Explicit callback and exponent rewrites |

### Evidence on xanthe

All 42 Python audits in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited
zero in separate Python 3.14.4 processes with `-B`. The changed
[stack audit](research/reports/2026-11-29-general-urm-treewidth/urm-spool-audit.py) passed again after
single-pass delivery and the head tests. It shares the Python
producer and trial logic and reconstructs the two target strings
separately. These finite comparisons give no Lean verification.

* The [projection audit](research/reports/2026-11-29-general-urm-treewidth/urm-projection-audit.py)
  checked 31,183 restricted rank images, 3,511 small projection
  masks and 180 boundary masks. The [class replay](research/reports/2026-11-29-general-urm-treewidth/urm-class-audit.py)
  checked 82,018 cells and 81,706 local sums.
* The stack audit checked 4,032 nested cases with all suffixes
  through five bits. It also checked 27,783 plain reversals,
  27,783 tagged reversals and 2,646 unary transfers, varying the
  live tails and the cells beyond both heads.
* In each order, 13 trees with 129 nodes, 2,042 emissions and
  2,164 nested groups produced exactly the 81,499 raw pile bits
  and 152,043 description bits of the reference. Key and seed
  lengths summed to 79,328 and 63,787. Each tree met its bound.
  The aggregate writer allowance was $40(152043)+5(13)=6081785$.

| Order | Writer reads | Writes | Moves | Tests | Writer work | Earlier traffic, tests and operands plus writer |
|---|---:|---:|---:|---:|---:|---:|
| Array | 1,069,780 | 1,303,322 | 2,373,102 | 541,467 | 5,287,671 | 59,779,698 |
| Gap | 1,069,780 | 1,303,322 | 2,373,102 | 541,467 | 5,287,671 | 59,792,816 |

The table excludes gates. Static checks found 540 Lean modules,
718 local imports in order and 2,544 distinct axiom queries.
All 2,481 previous queries remain. The 14 new files add 63
theorem drafts, each with an axiom query. No whole-word `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom` tokens were found
in the dossier Lean files. Python syntax, `bash -n`, new Lean
delimiters, TeX structure, local links, ledger sums and
`git diff --check` passed.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** No Lean command, build, install or
PDF render ran on xanthe. On bakkie record the exact PR head and
run one fresh trust-zero build per worktree with `-M 49152`.
Check exit status and every axiom report, excluding placeholders
and requiring subsets of `propext`, `Classical.choice` and
`Quot.sound`. Replay the kernel checks. In addition to the
eleven declarations above and the preceding tranche, inspect
`copyKey_eq`, `enclose`, `feedCodes_eq`, `cross_spec`, `settle_spec`,
`collect_spec`, `visit_spec`, `generate_spec`, `release_head`,
`linkAt_spec`, `spool_solver` and `uniform_spooled`.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) are updated.
The [PDF](preprints/general-urm-treewidth/paper.pdf) still has SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
Its coordinator rebuild is pending. Full bit complexity remains
written only. The open costs include field delivery and control,
local linker lists, remaining stacks and buffers, dispatch on
decoded dimensions, circuit construction, wiring and fan-out.
The combined inequality prices the writer plus the earlier ledger.
It does not measure a complete sequential machine.

## Successor from fb7116e9b0ac (math-formalize50-197)

**PARTIAL. Lean UNVERIFIED.** The clean worktree started at
`fb7116e9b0ac1111481dc79009940bd817d2cf81`. It had no configured
origin. A command-scoped origin for [math-proofs](https://github.com/derekblair/math-proofs)
fetched the PR branch. The fast-forward check found no newer
commit. All pushes went to the existing draft [PR #197](https://github.com/derekblair/math-proofs/pull/197).
The last Lean source commit in this increment is
`463047b73f8a87b75cf496ae9158342ccf8b1b4d`.

### Description traversal and saved left operands

The [loop](research/reports/2026-11-29-general-urm-treewidth/URMStreamReturnStep.lean) reads an arity on descent
and a two-bit tag on return. The tags select the stop, unary
assembly, descent on the right or join assembly. The [head](research/reports/2026-11-29-general-urm-treewidth/URMStreamReturnTape.lean)
writes the second bit first and moves left before reading a bit.
A unary return leaves $10$ in physical order for pop code $01$.
The free cell order was corrected during the tranche.

* The [subtree proof](research/reports/2026-11-29-general-urm-treewidth/URMStreamReturnRun.lean) compares the
  machine after $2d-1$ transitions on a $d$-node subtree with the
  recursive assembler. The caller's tag, live prefix, waiting
  operands and input suffix survive. The [first halt](research/reports/2026-11-29-general-urm-treewidth/URMStreamReturnStop.lean)
  is at $2D$ transitions. The bounded observation needs the supplied
  count to cover all decoded nodes. Height alone sufficed for the
  previous recursive reader. The [named input proof](research/reports/2026-11-29-general-urm-treewidth/URMForestFramePrepare.lean)
  supplies the count even with an arbitrary suffix.
* For height $\delta$ counting the leaf, the [return tape](research/reports/2026-11-29-general-urm-treewidth/URMStreamReturnSpace.lean)
  ends with $\max(r,2\delta)$ free cells given $r$ initially.
  It adds $2D$ reads, $2D$ writes, $4D$ moves and $2D$ tests.
  The [linker](research/reports/2026-11-29-general-urm-treewidth/URMStreamReturnLink.lean) uses
  $C_{\rm desc}+H_{\rm desc}+2D\le L_{\rm desc}$. The main
  decision allowance is unchanged. Combined scratch traffic is
  at most $16D+24J_{\rm vis}\le40D2^A$ before waiting operands.
* The [waiting stack](research/reports/2026-11-29-general-urm-treewidth/URMStreamSavedFields.lean) stores only
  the left operands. The right child receives the register buffer
  directly. Blank keys preserve every attached job. For $j$ operands
  of width $W_{\rm op}$ the block has $P=j+1+jW_{\rm op}$ bits.
  Its [extra charge](research/reports/2026-11-29-general-urm-treewidth/URMStreamSavedCost.lean) is $2P+6(j+1)$
  for two transfers, scratch traffic and tests. Each table has at
  most as many entries as its raw list. The sum is bounded by
  $(16+2W_{\rm op})D2^A$. Gate annotations affect only accounting.
* The [operand meter](research/reports/2026-11-29-general-urm-treewidth/URMForestSavedInput.lean) is the second
  projection of the same run. It is separate from the three totals
  in `framedPrepare`. Both [uniform bounds](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  include it once. The operand coefficient is polynomial in the
  five dimensions. The exponent in the walk bound is unchanged.

| Pushed checkpoints | Work |
|---|---|
| `d19eaada7`, `8c7c9b269`, `2043af54d` | Tape extent, prefix execution, first halt and linker |
| `68e9d3fba`, `1b45e4176`, `8940668e4` | Named inputs, walk charges, individual tape moves and replay |
| `4dc8902ad`, `746ec7ef1`, `2c5f1ad30` | Operand codec, nested blocks, measured cost and uniform bounds |
| `ea9eba2e5`, `f57f1c314` | Operand replay, paper source and both reports |
| `463047b73` | Retain the span equality for the final decision total |

### Evidence on xanthe

All 41 Python audits listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed in
separate Python 3.14.4 processes using `-B`. The three other audits
importing the producer passed again after the operand changes.
No Lean command, build, installation or PDF render ran here.

* The [stream replay](research/reports/2026-11-29-general-urm-treewidth/urm-stream-audit.py) passed 13,608
  return cases on 216 ordered tree shapes with 63 suffixes each.
  It checked the entire returned tape with dirty cells. A chain
  and two combs, each of 4,097 nodes, passed as well. It checked
  64 three-block operand stacks, 11,592 nested list cases and
  4,032 paired writer cases.
* For each enumeration order the [producer](research/reports/2026-11-29-general-urm-treewidth/urm-producer-audit.py)
  and [trial replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) agreed with separate
  assembly on all 2,535,957 linked bits. The 13 trees had 129 nodes,
  2,042 emissions and 2,164 child occurrences. The return stack
  took 258 reads, writes and tests apiece and 516 moves. Its peak
  was 24 cells. The list counter peak was 211. Description decisions
  were $18735+75647+8670+258=103310$. Four joins saved 21 operands,
  costing $2(11785)+6(25)=23720$ in either order.
* The [projection audit](research/reports/2026-11-29-general-urm-treewidth/urm-projection-audit.py) checked 31,183
  restricted rank images, 3,511 small masks and 180 boundary masks.
  The [class audit](research/reports/2026-11-29-general-urm-treewidth/urm-class-audit.py) checked 82,018 cells
  and 81,706 local sums.

Traffic counts reads, writes and 17,856 scratch moves. The last
column adds traffic, tests and the separate waiting operand charge.
It omits gates. Outer gates exclude comparisons and normalization.

| Order | Outer gates | Reads | Writes | Tests | Traffic | With tests and operands |
|---|---:|---:|---:|---:|---:|---:|
| Array | 356,563,002 | 18,584,795 | 18,664,569 | 17,201,087 | 37,267,220 | 54,492,027 |
| Gap | 356,622,482 | 18,588,855 | 18,668,629 | 17,206,085 | 37,275,340 | 54,505,145 |

Static checks found 526 modules and 700 local imports in driver
order. All 2,442 previous axiom queries remain. The 39 new proofs
bring the total to 2,481 distinct queries. All 69 proofs in the
nine new and four edited modules have queries. The dossier Lean
files had no whole-word `sorry`, `sorryAx`, `admit`, `native_decide`
or `axiom` tokens. Python syntax, `bash -n`, edited Lean delimiters,
TeX braces, displays and environments, report links, ledger sums
and `git diff --check` passed.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** No new build log was available.
On bakkie record the exact head and run one fresh trust-zero
build per worktree with `-M 49152`. Check exit status, inspect
the actual axiom output for subsets of `propext`, `Classical.choice`
and `Quot.sound`, exclude generated placeholders and replay the
kernel checks. Source inspection cannot rule out `sorryAx`.

1. Recheck the earlier `verify-20261227a` failure. Inspect
   [Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) at `sorted_attach`,
   `instDecidableEqState`, `enumerate`, `enumeration`, `solve` and `solve_spec`.
2. Inspect [rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean) at `indexed_count`,
   `row_count`, `entry_loss`, `combine_loss` and [projection](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean)
   at `projected_mass`. No new source defect was found in these
   proofs or the earlier Program repairs.
3. Check `reload_eq`, `binary_unpack`, `assembled_rows`, `waiting_limit`,
   `run_prefix`, `run_tape`, `before_stop`, `measured_eq` and
   `Returns.link_script`. Follow both cost projections through
   `framedPrepare_bounds`, `savedPrepare_bound`, `scan_solver`,
   `uniform_scans` and `uniform_metered`.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
include the new loop and operand charges. Full bit complexity is
still written only. The inherited [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
The coordinator's PDF rebuild is pending.

## Successor from eefe359f057e (math-formalize49-197)

**PARTIAL. Lean UNVERIFIED.** After fetching the PR branch, the
active lane was clean at `eefe359f057ec8611d829b363cc778a7850a6cef`.
The fast-forward check needed no change. The last Lean source commit
is `0215723b9d1bf0cabff134cc0841e3f878b73cbb`.

### List counters in the description reader

The [linker](research/reports/2026-11-29-general-urm-treewidth/URMStreamFrameLink.lean)
now consumes the unary counts on one reusable bit tape. The
[head](research/reports/2026-11-29-general-urm-treewidth/URMStreamMarkHead.lean) writes a stop
and one mark per item, moving right after each write. It steps left
before reading a mark or the stop. The [nested reader](research/reports/2026-11-29-general-urm-treewidth/URMStreamMarkDevice.lean)
uses the cell just released for the next item and restores the caller's
live prefix and head. Free cells may contain old data. This covers
payload lists and all three levels of action lists. Correctness still
uses bounded row dimensions and sufficient recursion depth, supplied
on valid named inputs.

* The [header count](research/reports/2026-11-29-general-urm-treewidth/URMStreamMarkVisits.lean)
  is $H=2(D+E_s+U_s)$ for $D$ nodes, $E_s$ emissions before collection
  and $U_s$ child row occurrences across the scans. A join contributes
  $a+ac$ groups, including the $a$ empty groups when $c=0$.
* Each header bit adds one read, one write, two head moves and one pop
  test. The [disjoint charges](research/reports/2026-11-29-general-urm-treewidth/URMStreamMarkCost.lean)
  for carries and pop tests fit in one description length. Framing
  already charges for testing the header on the input stream. The two
  description transfers and measured decisions therefore still fit
  in $7J_{\rm vis}+P_{\rm tab}C_{\rm tab}+4T$. The extra tape traffic
  satisfies $4H\le 8D+24J_{\rm vis}\le 32D2^A$. Both
  [uniform bounds](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  add 32 to the coefficient of $D2^A$ and retain the exponent.
* The [space recurrence](research/reports/2026-11-29-general-urm-treewidth/URMStreamMarkSpace.lean)
  returns a free tape of length $\max(r,P)$ from $r$ previously
  allocated free cells and peak displacement $P$. A flat list of
  length $j$ needs $j+1$ cells. For nested lists, $P_f([])=1$ and
  $P_f(x::X)=\max(|X|+2,|X|+1+f(x),P_f(X))$. Successive fields
  reuse the same cells. The [maximum over the source](research/reports/2026-11-29-general-urm-treewidth/URMStreamMarkBudget.lean)
  is at most $5\cdot2^A+1$, independent of $D$. This bound covers
  the unary counters alone. Storage for the returned lists remains open.

| Pushed checkpoints | Work |
|---|---|
| `22fee2704` | Separate dependency queries for the enumeration and solver definitions |
| `5b880035c`, `262fbde19`, `415af1220` | Unary bit stack, field readers and replay |
| `da0f75b12`, `11da6eccb`, `c507af0ba` | Header and carry counts, scans, measured preparation and both walks |
| `8b134e558`, `662419d98`, `0315a33af`, `12af72b63` | Shared head, nested return, movement charges and replay |
| `d948d206a`, `32962af06`, `0215723b9`, `fc98afdf4` | Paper and reports, tape extent, width bound and independent peak checks |

### Evidence on xanthe

All 41 Python audits in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero in separate Python 3.14.4 processes with `-B`. The
edited audits also passed on rerun. No Lean command, build,
installation or PDF render ran on xanthe.

* The [stream audit](research/reports/2026-11-29-general-urm-treewidth/urm-stream-audit.py)
  passed 4,032 paired writer cases and 11,592 nested counter cases.
  Each of 183 small shapes and one stress shape ran with 63 suffixes.
  The stress shape included 1,024 empty lists and a list of 1,024
  items. Peak displacement reached 1,029 cells. The head, live
  prefix and suffix were preserved.
* In each order the [producer](research/reports/2026-11-29-general-urm-treewidth/urm-producer-audit.py)
  and [trial](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) replayed
  13 trees with 129 nodes, 2,042 emissions and 2,164 child occurrences.
  The 152,043 description bits included $2(129+2042+2164)=8670$
  header bits. Each order added 8,670 reads, writes and pop tests
  apiece and 17,340 head moves. Peaks from an independent parse
  matched observed displacement on every tree, reaching 211 cells.
  The reader used 3,122,135 gates and $18735+75647+8670=103052$
  decisions. All 2,535,957 linked bits agreed with the reference.
* The [projection audit](research/reports/2026-11-29-general-urm-treewidth/urm-projection-audit.py)
  checked 31,183 restricted rank images, 3,511 small masks and 180
  boundary masks. The [class audit](research/reports/2026-11-29-general-urm-treewidth/urm-class-audit.py)
  checked 82,018 cells and 81,706 local sums.

Outer gates exclude the separate comparison and normalization charges.
Traffic sums reads, writes and counter head moves.

| Order | Probes | Outer gates | Reads | Writes | Tests | Traffic |
|---|---:|---:|---:|---:|---:|---:|
| Array | 81,978 | 356,563,002 | 18,584,537 | 18,664,311 | 17,200,829 | 37,266,188 |
| Gap | 81,990 | 356,622,482 | 18,588,597 | 18,668,371 | 17,205,827 | 37,274,308 |

Static checks found 517 modules with 689 local imports in driver
order. All 2,399 prior axiom queries remain. The 41 new proofs
and two definitions bring the total to 2,442 distinct queries.
All 80 named proofs across the ten new and seven edited modules
have queries. A whole-word scan found no `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom` in the dossier Lean files. Python syntax,
`bash -n`, edited Lean delimiters, TeX braces, displays and environments,
local report links, ledger sums and `git diff --check` passed.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** The previous `verify-20261227a` failure
on `4373faf21719` still needs a fresh check. Inspection found no new
defect in the prior repairs or the four rank-loss proofs. No build
log for this revision was available. On bakkie record the exact head,
run one fresh `lean --trust=0 -M 49152` build per worktree, check the
exit status and exclude placeholders, including generated `sorryAx`.
Inspect actual axiom output for subsets of `propext`, `Classical.choice`
and `Quot.sound` and perform fresh kernel replay.

* Inspect [Program](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean) at
  `sorted_attach`, `instDecidableEqState`, `enumerate`, `enumeration`,
  `solve` and `solve_spec`. The two definition queries help locate a
  dependency if either theorem still reports `sorryAx`.
* Check [rank loss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean) at
  `indexed_count`, `row_count`, `entry_loss` and `combine_loss` and
  [projection](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean) at `projected_mass`.
* Inspect the ten counter modules, especially `pop_eq`, `runList_eq`,
  `nested_space`, `join_space`, `description_headers`, `header_motion`
  and `source_peak`. Follow `readNode_eq` and `link_script` through
  `framedPrepare_bounds`, `framedPrepare_total`, `scan_solver`,
  `uniform_scans` and `uniform_metered`.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
include the new charges and scratch bound. The inherited
[PDF](preprints/general-urm-treewidth/paper.pdf) is unchanged at SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
The coordinator's PDF rebuild is pending.

## Successor from e37729abd600 (math-formalize48-197)

**PARTIAL. Lean UNVERIFIED.** The clean worktree fast-forwarded
from `4373faf21719` to `e37729abd60023a39f3f8f3fb4e3104544e23864`.
Only the coordinator's PDF changed. The last Lean source commit
for this tranche is `aa79133c6e3c9e1ca66bc14c7affe5a133a8fd30`.

### First repair

The coordinator reported that bakkie run `verify-20261227a` on
`4373faf21719` exited 1 with 364 axiom lines, two occurrences of
`sorryAx` and a `DecidableEq` synthesis error near line 130 of
[URMProgram](research/reports/2026-11-29-general-urm-treewidth/URMProgram.lean).
The first push, `7f1910082`, addresses those diagnostics by inspection.

| Query under `URMForestLift.Reduction.Summary.Bits.Program` | Source change | Kernel status |
|---|---|---|
| `enumeration` | Specialize `sorted_attach` to the explicit array order. The membership variable has the attached subtype. | UNVERIFIED |
| `solve_spec` | Compare both dimensions, then use the row order for equality. Fix both types in the application of `URMChoice.readout`. | UNVERIFIED |

Neither theorem needs a new hypothesis. The driver retains both
queries and adds `sorted_attach` and `instDecidableEqState`. A clean
text scan alone cannot rule out an elaborator-generated placeholder.
The four pending [rank-loss proofs](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
and [projection](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean)
are unchanged. The coordinator's line count gives no individual
axiom reports for them.

### Description reader

* [Row lists](research/reports/2026-11-29-general-urm-treewidth/URMStreamFrameRows.lean)
  start immediately after the unary list count. The reader takes
  the two dimensions and fixed bits from `Raw.fetch`. The
  [tree traversal](research/reports/2026-11-29-general-urm-treewidth/URMStreamFrameNode.lean)
  preserves the suffix, assembled pool, inner gates and reads on
  bounded descriptions with sufficient depth.
* The [cost identity](research/reports/2026-11-29-general-urm-treewidth/URMStreamFrameCost.lean)
  uses the raw emissions before collection. Every row in the forward
  list also appears in the reverse raw stack. The gate and carry sums
  agree, including duplicates. The [linker](research/reports/2026-11-29-general-urm-treewidth/URMStreamFrameLink.lean)
  charges $k+1$ carries for $k$ fixed bits, including the last failed
  carry. Each of framing and carries costs at most one description length.
* [Preparation](research/reports/2026-11-29-general-urm-treewidth/URMForestFrameInput.lean)
  adds one raw gate allowance per visit. The
  [named input proof](research/reports/2026-11-29-general-urm-treewidth/URMForestFramePrepare.lean)
  supplies the depth condition even with an arbitrary suffix. On other
  inputs the comparison needs enough depth for the decoded description.
  With $J_{\rm vis}$ visits the additional gate bound is
  $J_{\rm vis}(\Gamma_b+\Xi_b+6\sigma_b+\theta_b)+D2^{2A}\rho_b$.
  All measured decisions together with the two description transfers
  cost at most $7J_{\rm vis}+P_{\rm tab}C_{\rm tab}+4T$.
  The [solver](research/reports/2026-11-29-general-urm-treewidth/URMForestSolver.lean)
  and [both uniform walk bounds](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  use `framedPrepare`. The exponent is unchanged.

| Pushed checkpoints | Work |
|---|---|
| `7f1910082` | Enumeration and solver equality |
| `5285ff558`, `df565fe4a`, `767d64346` | Payload lists, tree traversal and linker |
| `7689ab174` | Finite replay with the word reader |
| `a530cdf8b`, `002163d04`, `229b44871` | Measured preparation, named input, solver and bounds |
| `63088bf28`, `aa79133c6` | TeX and both reports, then explicit writer reduction |

### Evidence on xanthe

All 41 Python programs in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero in separate Python 3.14.4 processes with `-B`. Only
the Python portion ran. No Lean command, build, installation or
PDF render ran on xanthe.

* On 2,061 bounded tag pairs the [unmarked reader](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py)
  consumed 507,998 bits and preserved every suffix. It used
  23,799,370 gates, 42,894 tag tests and 467,165 carry tests.
* For each order the [producer](research/reports/2026-11-29-general-urm-treewidth/urm-producer-audit.py)
  and [linker](research/reports/2026-11-29-general-urm-treewidth/urm-stream-audit.py)
  replayed 13 trees, 129 nodes and 2,042 payloads. Of 152,043
  description bits, 79,328 belonged to the payloads. Each tree
  matched the stack charges. In total 40,875 dimension gates and
  3,081,260 length gates gave 3,122,135 gates. The 18,735 framing
  tests and 75,647 carries gave 94,382 decisions. The linked output
  matched separate parsing and assembly on all 2,535,957 bits.
* The [trial audit](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py)
  checked the revised allowance per tree. The outer counts below
  exclude the separately charged comparison and normalization gates.

| Order | Probes | Outer gates | Reads | Writes | Tests |
|---|---:|---:|---:|---:|---:|
| Array | 81,978 | 356,563,002 | 18,575,867 | 18,655,641 | 17,192,159 |
| Gap | 81,990 | 356,622,482 | 18,579,927 | 18,659,701 | 17,197,157 |

Static checks found 507 dossier modules and 670 local imports in
driver order. All 2,376 earlier axiom queries remain. The 23 new
queries give 2,399 distinct queries. All 48 named proofs in the
six new and three modified modules have queries. Whole-word scans
of the Lean sources found no `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom`. Python syntax, `bash -n`, edited Lean
delimiters, TeX braces and environments, local report links, replay
sums and `git diff --check` passed.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** On bakkie, record the precise head and
use one fresh trust-zero build per worktree with `-M 49152`. Check the
exit status, inspect the actual axiom output for only subsets of
`propext`, `Classical.choice` and `Quot.sound`, exclude placeholders
and perform kernel replay. Check both reported failures and the new
equality and ordering queries. Also inspect `indexed_count`, `row_count`,
`entry_loss`, `combine_loss`, `projected_mass`, all six new modules,
`scan_solver`, `uniform_scans` and `uniform_metered`.

The [paper source](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The coordinator's next PDF rebuild is pending.
The inherited PDF has SHA-256
`ccca7106de8f8721fef1ac83b13df87357154de1a9528b0515a5d1c56ca07233`.
Full bit complexity remains written only. The counts still leave
one unit per visit, including unpriced list-length arithmetic,
dispatch and routing of decoded dimensions, writer storage, stacks,
indexed buffers, circuit construction, wire access and other control.

## Successor from ec7390fee372 (math-formalize47-197)

**PARTIAL. Lean UNVERIFIED.** Fetch and fast-forward confirmed the
clean starting head `ec7390fee3726a1bd5ff77b3e72ebd02deb45bf4`.
The named cost addressed here is generation of unary dimensions
on output rows. The [rank-loss source](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
still has the direct image proof from `4f1c64c3f`. Its four checks
and `projected_mass` await the coordinator's bakkie run.

### Output dimensions

* The [writer](research/reports/2026-11-29-general-urm-treewidth/URMTableTagWriter.lean)
  prepends the two tags to arbitrary bits. Each addition of the
  all-ones word emits the carry, including a final zero. A word
  of value $x$ uses $x+1$ calls, at most $2^d$. For $s=u+v+2$
  the two tags take $s$ tests and $5ds$ gates. The
  [field implementation](research/reports/2026-11-29-general-urm-treewidth/URMTableTagFields.lean)
  keeps the normalization charge separate. The
  [column identity](research/reports/2026-11-29-general-urm-treewidth/URMTableTagColumns.lean)
  takes the low $d$ wires of each gathered size word. This
  identifies the inputs locally. Physical routing is still open.
* [Emission](research/reports/2026-11-29-general-urm-treewidth/URMStreamBlock.lean)
  shares one result between stack and description. The
  [insertion renderer](research/reports/2026-11-29-general-urm-treewidth/URMTableWordStack.lean)
  and [linker](research/reports/2026-11-29-general-urm-treewidth/URMStreamTagLink.lean) each use
  the same dimensions on normalized bits. The latter pairs
  payloads with tasks. Charging all payloads suffices even if
  the task list ends early. The [description sum](research/reports/2026-11-29-general-urm-treewidth/URMStreamTagReserve.lean)
  agrees with a single traversal of the emitted rows, including
  duplicates. The outer meter reserves three generations per row.
  The root lookup uses constant zero tags.
* The [reader](research/reports/2026-11-29-general-urm-treewidth/URMTableRelay.lean)
  saves each one in the same transition that increments the
  dimension word. On complete bounded records the copied tags
  and fixed buffer reproduce the consumed bits. Both
  [child passes](research/reports/2026-11-29-general-urm-treewidth/URMTableChildTurn.lean)
  use these bits. Repeated right scans at joins need no new tag
  generation. The old scan identities and charges are unchanged.
* The [collection bound](research/reports/2026-11-29-general-urm-treewidth/URMTableCollection.lean)
  covers $j+1+3s=4s+k+2\le4K_b+2$ tests per raw position for
  $j=1+s+k$. The [gate bound](research/reports/2026-11-29-general-urm-treewidth/URMTableTagPrice.lean)
  uses emissions before deduplication. With $\theta_b=15d(6b+2)$
  the [traversal](research/reports/2026-11-29-general-urm-treewidth/URMStreamWordTree.lean)
  and [preparation](research/reports/2026-11-29-general-urm-treewidth/URMForestWordInput.lean)
  now charge at most
  $J_{\rm vis}(\Gamma_b+\Xi_b+5\sigma_b+\theta_b)+D2^{2A}\rho_b$
  additional gates. The [uniform estimate](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  includes this term in both walks without changing the exponent,
  transfer allowance or decision allowance.

| Pushed checkpoints | Work |
|---|---|
| `6719bd0e5`, `91bb005bd`, `aefd12270` | Carry writer, normalized queries and shared raw output |
| `2d3744062`, `da859b027`, `134d5edab` | Linker fold, raw control reserve and visit bound |
| `0c3f64edc` | Traversal, preparation and both walk estimates |
| `a8c175779`, `47914c4b1` | Save tags during both child passes |
| `558dace21`, `3a8a146fe`, `0e934d55f` | Bounded frames, all subtrees and two trial orders |
| `0d5288cbd`, `ec5b864b1` | Linker reserve over the description and proof inspection |
| `ec72cd39d`, `6c6e96446` | Paper TeX and both reports |
| `5a63ef90d`, `80e2cac72`, `d17145e5a` | Length wires, replay and documentation |

### Evidence on xanthe

All 41 Python programs named in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero in separate Python 3.14.4 processes with `-B`. The
gather, compression and trial audits passed again after adding
the low-wire check. These are finite checks of the Python model.
No Lean command, build, installation or PDF render ran on xanthe.

* The [table audit](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py)
  checked 2,061 bounded tag pairs. One generation per pair
  took 1,264,720 gates and 42,894 tests. A further 1,022 cases
  used the general field width with first counts from 0 through
  510 and two suffixes. Across 370 stacks the 1,656 collection
  keys took 153,310 gates and 7,688 tag tests. All 3,213 child
  scans restored the input and suffix.
* The [gather audit](research/reports/2026-11-29-general-urm-treewidth/urm-gather-audit.py)
  checked both tags from the low wires on 1,110 small mask
  triples and 36 boundary cases. The independent test meter
  also runs on discarded trials. The producer charges emitted
  rows only.
* In each [trial order](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py)
  the [producer](research/reports/2026-11-29-general-urm-treewidth/urm-producer-audit.py) checked
  129 subtrees on 13 trees. The three uses each covered 2,042
  rows and took 141,865 gates and 5,723 tests. Together they
  added 425,595 gates and 17,169 tests. Each order reproduced
  its 152,043 description bits and 2,535,957 linked bits.
  The table below includes the description transfers. The
  normalization and comparison gates are separate.

| Order | Probes | Probe width gates | Outer gates | Reads | Writes | Tests |
|---|---:|---:|---:|---:|---:|---:|
| Array | 81,978 | 160,079,575 | 353,440,867 | 18,575,867 | 18,655,641 | 17,116,512 |
| Gap | 81,990 | 160,139,055 | 353,500,347 | 18,579,927 | 18,659,701 | 17,121,510 |

Static checks found 501 Lean modules, 661 local imports in driver
order and 2,376 distinct axiom queries. All 2,347 predecessor
queries remain. All 99 named proofs in seven new and fourteen
modified modules have queries. Whole-word scans found no `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom`. Python syntax,
`bash -n`, edited Lean delimiters, TeX braces and environments,
local Markdown links, replay totals and `git diff --check` passed.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** Record the exact head on bakkie.
Use one fresh trust-zero build per worktree with `-M 49152`.
Check exit statuses, inspect the actual axiom reports for only
subsets of `propext`, `Classical.choice` and `Quot.sound`, rule
out placeholders and `sorryAx`, then perform kernel replay.
Include `indexed_count`, `row_count`, `entry_loss`, `combine_loss`,
`projected_mass`, the 29 new queries, `fold_spec`, `send_eq`,
`move_eq`, `wordBoth_balance`, `collection_bound_raw`,
`build_all_carries`, `readerGates_total`, `wordProduce_bound`,
`wordRead_bound`, `wordPrepare_bounds`, `scan_solver`,
`uniform_scans` and `uniform_metered`.

The [paper TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) are updated.
The coordinator's PDF rebuild is pending. The inherited PDF
has SHA-256 `115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

Full bit complexity remains open. Outstanding costs include
arithmetic in the description reader, dimension dispatch and
routing, storage of writer contents, list and stack operations,
indexed buffers, circuit construction, wire access, fan-out and
other control. The bound retains one unit per visit.

## Successor from 4cbcae4fa3ab (math-formalize46-197)

**PARTIAL. Lean UNVERIFIED.** Fetch and fast-forward confirmed the
clean starting head `4cbcae4fa3abe9991c2c6baf47063f750c862305`.
The source scan found 487 modules, 633 local imports in driver
order and 2,318 distinct axiom queries, with no whole-word hits
for `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`.

### Inspection before the increment

The [two passes](research/reports/2026-11-29-general-urm-treewidth/URMTableRewind.lean)
over child tables still select the field width in naturals in
[turn](research/reports/2026-11-29-general-urm-treewidth/URMTableTurn.lean).
The [word reader](research/reports/2026-11-29-general-urm-treewidth/URMTableRawFetch.lean)
can replace that computation on the bounded tables produced by
the solver. A general prefix alone gives no bound on its tags.
The target includes both passes and all right scans inside joins,
including cases with no right rows.

The last change to rank loss, class projection and pin transport
is still `4f1c64c3f`. The four rank-loss checks and `projected_mass`
await fresh bakkie verification. No builds on xanthe.

### Dimension arithmetic for child-table scans

**PARTIAL. Lean UNVERIFIED.** The producer now uses word arithmetic
on both child passes, including repeated scans inside joins. The
unrestricted natural reader remains the specification.

* The [pass](research/reports/2026-11-29-general-urm-treewidth/URMTableChildTurn.lean)
  takes bits and a proof that the prefix consists of good rows.
  This gives $u,v\le 3b$ through each fetch. The
  [return pass](research/reports/2026-11-29-general-urm-treewidth/URMTableChildRewind.lean)
  uses the reversed tape, performs the right fold and restores
  the original bits above the exact suffix. Reversal preserves
  all charges. For $a$ rows and $L_X$ bits including the stop,
  both passes take $4L_X$ transfers, $2(L_X+a)$ decisions and twice
  the sum of the raw adder prices. Each pass adds $k+1$ carry
  tests per row of fixed width $k$. The stop has no arithmetic.
* The [group reader](research/reports/2026-11-29-general-urm-treewidth/URMStreamChildGroups.lean)
  returns the rebuilt store. The [nested fold](research/reports/2026-11-29-general-urm-treewidth/URMStreamChildPairs.lean)
  passes this store to the next left row. For any of the three
  costs, a join uses $F(X)+aF(Y)$. With $a,c$ rows on the two sides,
  twice the scan decisions equal the scan transfers plus $4(a+ac)$,
  after excluding the inner batches.
* The [row identity](research/reports/2026-11-29-general-urm-treewidth/URMTableChildVisits.lean)
  handles a join with no right rows and no local proposal visits.
  Count a row once per scan, combining the two directions. On a
  subtree, scanned rows plus the root size and the sizes of all
  right children equal all stored rows plus all ordered join pairs.
  Stored rows are bounded by emissions and hence visits. Each pair
  has at least the zero candidate. Thus at most $2J_{\rm vis}$ rows
  are scanned and the [child gates](research/reports/2026-11-29-general-urm-treewidth/URMTableChildPrice.lean)
  cost at most $4J_{\rm vis}\sigma_b$.
* The [position estimate](research/reports/2026-11-29-general-urm-treewidth/URMTableChildCost.lean),
  [nested reserve](research/reports/2026-11-29-general-urm-treewidth/URMTableStore.lean)
  and [producer](research/reports/2026-11-29-general-urm-treewidth/URMForestProducer.lean)
  cover both raw and child carries in the previous decision budget.
  The [node](research/reports/2026-11-29-general-urm-treewidth/URMStreamWordNode.lean)
  keeps collection separate from the repeated scans.
  The [word traversal](research/reports/2026-11-29-general-urm-treewidth/URMStreamWordTree.lean)
  runs the new readers at all unary and join nodes. The
  [input reader](research/reports/2026-11-29-general-urm-treewidth/URMForestWordInput.lean)
  preserves the linked value, suffix and transfers on any string.
  The additional preparation gates now satisfy
  $J_{\rm vis}(\Gamma_b+\Xi_b+5\sigma_b)+D2^{2A}\rho_b$ as an
  upper bound. The [solver](research/reports/2026-11-29-general-urm-treewidth/URMForestSolver.lean)
  keeps the same value laws. The [uniform bound](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  includes the new coefficient for both indexing walks without
  changing the exponent.

| Pushed checkpoints | Work |
|---|---|
| `9761415c9` | Initial inspection and verification boundary |
| `9a1fbf4e0`, `2e2d79fcf` | Bounded word pass, restoration and finite replays |
| `a6dbacc33`, `2771ddee4` | Row count, carry budget, gate prices and nested reader |
| `9f6f64ecf`, `6cd8c324b` | Traversal, preparation, both walk bounds and subtree checks |
| `066ff1bb0`, `2382bd028` | Paper TeX and both reports |
| `122268186` | Join decision identity, source inspection, documentation and replay |

### Evidence on xanthe

All 41 Python programs in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero in separate Python 3.14.4 processes with `-B`.
After adding the check from transfers and row counts, the
[producer](research/reports/2026-11-29-general-urm-treewidth/urm-producer-audit.py),
[table scan](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py)
and [trial](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py)
programs passed again. These are finite checks of the Python
model. The shell driver passed `bash -n`. No Lean command,
build, installation or PDF render ran on xanthe.

* All 3,213 scans of 5,481 rows with 63 suffixes restored the
  input. The 352,296 reads and as many writes came with 17,388
  marker, 55,188 tag and 290,682 carry tests, totaling 363,258.
  The arithmetic used 665,280 tag and 9,211,860 length gates,
  totaling 9,877,140. Among 1,008 table pairs with suffixes,
  252 had empty left tables. There were 441 stop-only right
  scans. A further 370 stack examples yielded 908 stored rows,
  1,487,040 child scan gates and 43,956 carry tests.
* In each order the 13 trees produced 129 tables and 2,535,957
  linked bits. The row identity, decision check and gate bounds
  held at all 129 subtrees. The aggregate identity was
  $2{,}164+13+21=1{,}983+215$. Four left scans triggered 21
  right scans. All 133 child scans together used 170,732 reads
  and as many writes. The 4,594 markers, 12,064 tag bits and
  158,402 carry tests gave 175,060 decisions. The 85,000 tag
  gates and 6,451,530 length gates gave 6,536,530 child gates.
  Add these and the probe width gates to 183,277,032 group
  gates and 3,122,135 raw gates. Rendering and comparison are
  charged separately.

| Order | Probes | Probe width gates | Outer gates | Reads | Writes | Tests |
|---|---:|---:|---:|---:|---:|---:|
| Array | 81,978 | 160,079,575 | 353,015,272 | 18,575,867 | 18,655,641 | 17,099,343 |
| Gap | 81,990 | 160,139,055 | 353,074,752 | 18,579,927 | 18,659,701 | 17,104,341 |

Static checks found 494 Lean modules, 646 local imports in driver
order and 2,347 distinct axiom queries. All predecessor queries
remain and 29 were added. The 75 named proofs in seven new and
seven modified modules all have queries. The placeholder scan
remained clear. Python syntax, edited Lean delimiters, TeX
environments and braces, local Markdown links, replay totals
across the three texts and `git diff --check` passed.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** On bakkie record the exact head
and use one fresh trust-zero build per worktree with `-M 49152`.
Check every exit status, inspect actual axiom reports for only
subsets of `propext`, `Classical.choice` and `Quot.sound`, exclude
placeholders and `sorryAx`, and perform kernel replay. Include
`indexed_count`, `row_count`, `entry_loss`, `combine_loss`,
`projected_mass`, all new queries, `move_eq`, `scan_eq`,
`scan_control`, `wordBoth_eq`, `wordBoth_balance`, `row_balance`,
`scans_visits`, `tree_gates`, `build_all_carries`, `readerGates_total`,
`wordProduce_bound`, `wordRead_bound`, `wordPrepare_bounds`,
`scan_solver`, `uniform_scans` and `uniform_metered`.

The [TeX](preprints/general-urm-treewidth/paper.tex), [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md)
and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The PDF awaits coordinator rebuild. Its inherited
SHA-256 is `115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

Full bit complexity remains open. The bound retains one unit
per visit. Costs still needed include interpreting the dimension
words, dispatch, indexed access to buffered fields, generating
unary tags on output, arithmetic in the description reader,
writer storage, physical stacks, linker lists, circuit construction,
wire access, fan-out and other control and routing.

## Successor from a96bb3fd3e29 (math-formalize45-197)

**PARTIAL. Lean UNVERIFIED.** The initial worktree was clean. Fetch
and fast-forward confirmed `a96bb3fd3e2975a1432b47b7bfa92c0c0bf19c07`.
The initial scan found 479 Lean modules, 618 local imports in driver
order and 2,282 distinct axiom queries. It found no whole-word
matches for `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`.

### Inspection before the increment

The [insertion reader](research/reports/2026-11-29-general-urm-treewidth/URMTableWordLoops.lean)
already uses a word for the fixed length. The [raw stack](research/reports/2026-11-29-general-urm-treewidth/URMTableStack.lean)
still uses [payloadField](research/reports/2026-11-29-general-urm-treewidth/URMLinkFields.lean)
to count both dimensions and choose the fixed read length in naturals.
Rendering needs both dimensions, even though only the second affects
the length on bounded records. The target is the arithmetic and loop
tests for these raw pops, before duplicate elimination.

The rank-loss, class projection and pin transport files are unchanged
from repair `4f1c64c3f`. The four rank-loss checks and `projected_mass`
still require fresh verification on bakkie. No builds on xanthe.

### Raw dimension and length arithmetic

**PARTIAL. Lean UNVERIFIED.** The new [reader](research/reports/2026-11-29-general-urm-treewidth/URMTableRawFetch.lean)
handles each row popped before duplicate elimination. It supplies
the renderer with both dimensions and the original fixed bits.
The [unary loop](research/reports/2026-11-29-general-urm-treewidth/URMTableRawTags.lean) uses two counters of
$d=1+\lfloor\log_2(7b+1)\rfloor$ bits each. Every one of the
second tag also adds $1+3d$ to an $h$-bit word that starts at
$b(2+d)$, with $h=1+\lfloor\log_2 K_b\rfloor$. The canonical
label preserves the dimensions $u,v\le3b$ of an emitted row.
The resulting length is $k=b(2+d)+v(1+3d)$.

* The [fixed loop](research/reports/2026-11-29-general-urm-treewidth/URMTableRawFixed.lean) adds the all-ones
  word to test and decrement the length. It returns $k$ bits
  and the exact suffix for any complete bounded frame. The
  [buffer](research/reports/2026-11-29-general-urm-treewidth/URMTableRawRoom.lean) contains at most $5b+10bd$
  bits. Even on short sources the fixed loop returns a prefix
  and charges one more adder and carry test than bits read.
* The [raw gate price](research/reports/2026-11-29-general-urm-treewidth/URMTableRawPrice.lean) per record is
  $5d(u+v)+5h(v+k+1)\le\sigma_b=5d(6b)+\rho_b$.
  Equality requires both tags maximal. The carry count $k+1$
  is maximal exactly at $v=3b$. These are statements about
  bounded frames. At zero capacity one failed carry still costs
  $5h$ gates. The raw stop uses no adder.
* [Draining](research/reports/2026-11-29-general-urm-treewidth/URMTableRawStack.lean) runs the word insertion
  on the recovered payload after rendering. It gives the same
  right fold, including duplicate keys. With $R$ raw bits
  including the stop and $r$ emissions, the raw reader uses
  [exactly $R+r$ decisions](research/reports/2026-11-29-general-urm-treewidth/URMTableRawTotals.lean). The
  collection identity is now
  $4J+4G+2R+5L'=3F+16p+20r+4a+2$ in the paper's notation.
  The [existing positions](research/reports/2026-11-29-general-urm-treewidth/URMTableCollection.lean) cover
  the extra tests because a marked record of length $j$ takes
  only $j+1$ raw decisions.
* The [visit bound](research/reports/2026-11-29-general-urm-treewidth/URMTableRawVisits.lean) counts all
  emissions before filtering out duplicates. Each candidate
  produces at most one. The [producer](research/reports/2026-11-29-general-urm-treewidth/URMForestProducer.lean)
  reserves the carry tests. The [node](research/reports/2026-11-29-general-urm-treewidth/URMStreamWordNode.lean)
  and [tree](research/reports/2026-11-29-general-urm-treewidth/URMStreamWordTree.lean) add the raw arithmetic
  and the insertion width gates once per collection. On any
  string [wordRead](research/reports/2026-11-29-general-urm-treewidth/URMForestWordInput.lean) preserves the
  linked value, suffix and transfers. It charges the gates and
  additional carry tests of the actual decoded tree.
* The [solver](research/reports/2026-11-29-general-urm-treewidth/URMForestSolver.lean) uses that reader. The
  preparation gate bound is
  $J_{\rm vis}(\Gamma_b+\Xi_b+\sigma_b)+D2^{2A}\rho_b$.
  The extra coefficient in the [uniform estimate](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  is $\sigma_b$ on $D2^A$. Both indexing walks retain the prior
  exponent and the transfer and control allowances.

| Pushed checkpoints | Work |
|---|---|
| `eebf81da7` | Starting inspection and verification boundary |
| `6b83c23fe`, `46b696154` | Tag counters, fixed loop and Python replays |
| `575ac3fad`, `94ab00f0e` | Payload recovery, stack fold, exact controls and position budget |
| `778038f77`, `f4e8596f5` | Traversal, solver, per-visit refinement and both walk bounds |
| `05f759221`, `1869593ba` | Paper TeX and both reports |
| `8fa7fb1c9` | Logical buffer size, truncated reads, replay and documentation |

### Evidence on xanthe

All 41 Python programs listed by [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited
zero under Python 3.14.4 with `-B` in separate processes. After
separating the fixed loop and adding short tapes, both the
[table audit](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py) and the [integrated
replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) passed again. These are finite
checks of Python implementations of the model. The driver was
checked with `bash -n` only. No Lean command, build, installation
or PDF render ran here.

* All 7,874 pairs of initial words of one to five bits and
  sources through six bits gave the right prefix and suffix.
  The 3,057 complete and 4,817 truncated cases used 30,686
  reads, 38,560 carry tests and 845,240 gates.
* On all 2,061 bounded pairs through eight slots the raw reader
  used 1,145,100 tag gates, 22,654,270 length gates and 467,165
  carry tests. Nine attained the gate limit and 117 attained
  the carry limit. Another 195 small frames varied fixed contents
  and suffixes. The 370 stacks used 1,351,240 raw gates and
  39,946 carry tests for 1,656 emitted rows.
* Each order on 13 trees produced 129 tables and 2,535,957
  linked bits. All 2,160 groups met the emission bound. The
  2,042 raw pops added 40,875 tag gates and 3,081,260 length
  gates to 183,277,032 group gates and the probe gates below.
  With 7,894 marker and tag decisions and 75,647 carry tests,
  raw reads cost $81{,}499+2{,}042=83{,}541$ decisions.
  Comparison and rendering are charged separately.

| Order | Probes | Probe width gates | Outer gates | Reads | Writes | Tests |
|---|---:|---:|---:|---:|---:|---:|
| Array | 81,978 | 160,079,575 | 346,478,742 | 18,575,867 | 18,655,641 | 16,940,941 |
| Gap | 81,990 | 160,139,055 | 346,538,222 | 18,579,927 | 18,659,701 | 16,945,939 |

Static checks found 487 Lean modules, 633 local imports in driver
order and 2,318 distinct axiom queries. All prior queries remain,
with 36 added. All 81 named proofs in the eight new and eight
modified modules have queries. The placeholder scan stayed clear.
Python syntax, source delimiters, TeX environments and braces,
local links, cross-report totals and `git diff --check` passed.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** On bakkie record the exact PR head
and run one fresh trust-zero build per worktree with `-M 49152`.
Check every exit status and axiom report. Require no placeholders
or `sorryAx` and only subsets of `propext`, `Classical.choice`
and `Quot.sound`. Include `indexed_count`, `row_count`,
`entry_loss`, `combine_loss`, `projected_mass`, the new queries,
`fetch_eq`, `fixed_room`, `stack_raw`, `stack_control`,
`incoming_visits`, `build_with_carries`, `readerGates_total`,
`wordProduce_bound`, `wordRead_bound`, `wordPrepare_bounds`,
`scan_solver`, `uniform_scans` and `uniform_metered`.
Kernel replay remains pending.

The [paper TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The PDF awaits the coordinator's rebuild. Its inherited
SHA-256 is `115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

Full bit complexity remains open. The bounds retain one unit per
candidate. Remaining costs include unsigned interpretation and
dispatch on the dimension words, indexed buffer access, child
and description reader arithmetic, physical stack and call storage,
captured writer values, linker lists, constant and circuit construction,
wire access, fan-out and other routing and control.

## Successor from e51da7ae3e3a (math-formalize44-197)

**PARTIAL. Lean UNVERIFIED.** The initial worktree was clean. Fetch
and fast-forward confirmed `e51da7ae3e3a9a6ff76f6dcb85cc322f5d5348c6`.
The source scan found 468 Lean modules, 597 local imports in driver
order and 2,235 distinct axiom queries. There were no whole-word
matches for `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`.

### Inspection before the increment

The previous [probe bound](research/reports/2026-11-29-general-urm-treewidth/URMTableProbeCounts.lean)
gives word capacity. Its reader still counts both tags in naturals,
computes a maximum and logarithm and counts down in naturals.
On stored keys the dimension bounds force the maximum to be
$7b+1$. This makes the fixed width affine in the second tag
alone. The target here is the bit cost of that reader's loop
arithmetic, including the terminating width test.

The four earlier [rank-loss findings](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
remain pending bakkie verification along with `projected_mass`.
No Lean or PDF build runs on xanthe.

The findings predate repair `4f1c64c3f`. The strict lower count
still uses all tokens before restriction to the image. The row
counts active bag pins and every occurrence. Only the edge image
shrinks in the entry proof. The two option maps at a join expose
the resize and the entry. The 39 modules through rank loss and
the larger set of 48 including class projection and pin transport
are unchanged from the repair, with 220 and 286 axiom queries
respectively. This is a source comparison.

### Insertion width arithmetic

**PARTIAL. Lean UNVERIFIED.** This draft covers one cost component
in the fixed-position gate model. For capacity $b$ write
$d=1+\lfloor\log_2(7b+1)\rfloor$ and $h=1+\lfloor\log_2 K_b\rfloor$.
Each stored key has dimensions $u,v\le 3b$. The [frame bound](research/reports/2026-11-29-general-urm-treewidth/URMKeyBitsRow.lean)
needs only these inequalities. The [fixed length](research/reports/2026-11-29-general-urm-treewidth/URMTableWordFrame.lean)
is $k=b(2+d)+v(1+3d)$.

* The [reader](research/reports/2026-11-29-general-urm-treewidth/URMTableWordLoops.lean)
  compares and saves the first tag without counting it. It starts
  one mutable word at $b(2+d)$ and adds $1+3d$ on each one of the
  second tag. The partial sums fit. At zero slots the step constant
  is unused. Adding an [all-ones bus](research/reports/2026-11-29-general-urm-treewidth/URMTableCounter.lean)
  tests for a positive remainder by carry and decrements it in
  the same call. A failed carry test costs an adder too.
* A marked length $j$ costs $5h(v+k+1)=5h(j-u-2)$ extra gates.
  The bound $\rho_b=5h(K_b-(3b+1))$ follows by extending the first
  tag to $3b$ ones without changing $k$. On bounded frames the
  cost equals $\rho_b$ exactly when $v=3b$. This does not require
  a valid endpoint encoding. The [probe](research/reports/2026-11-29-general-urm-treewidth/URMTableWordProbe.lean)
  agrees with the general reader on stored keys. Progress on
  malformed inputs only needs the marker and a nonexpanding suffix.
* [Insertion](research/reports/2026-11-29-general-urm-treewidth/URMTableWordSearch.lean)
  sums these charges up to and including the first hit. The stop
  adds none. The [shared drain](research/reports/2026-11-29-general-urm-treewidth/URMTableStack.lean)
  consumes the same raw stack in both implementations.
  [Collection](research/reports/2026-11-29-general-urm-treewidth/URMTableWordStack.lean)
  gives the original ordered table and inner tally. The additional
  [gate count](research/reports/2026-11-29-general-urm-treewidth/URMTableWordPrice.lean)
  is at most $p\rho_b\le 2^{2A}\rho_b$ at a node with $p$ probes.
* The [five cases](research/reports/2026-11-29-general-urm-treewidth/URMStreamWordBatch.lean)
  identify the raw stack at each [node](research/reports/2026-11-29-general-urm-treewidth/URMStreamWordNode.lean).
  The [traversal](research/reports/2026-11-29-general-urm-treewidth/URMStreamWordTree.lean)
  passes the resulting tapes to the parent and counts each child
  collection once. On any input [wordRead](research/reports/2026-11-29-general-urm-treewidth/URMForestWordInput.lean)
  adds precisely the width gates of the decoded tree to the outer
  gate meter. The program, suffix, other gates, transfers and
  decisions are preserved. The [solver](research/reports/2026-11-29-general-urm-treewidth/URMForestSolver.lean)
  and [uniform walk bounds](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  now use this reader. Only the coefficient of $D2^{2A}$ increases,
  by $\rho_b$. Both walks retain the same form of exponent.

| Pushed checkpoints | Work |
|---|---|
| `ef662f315` | Initial inspection |
| `9417af2fe`, `9dcf9b190` | Ripple word, loop and frame proofs |
| `7da0cae75`, `30feb4bf9` | Replay checks, probe and insertion refinement |
| `6279789f3`, `1f951f243` | Stack fold, per-probe maximum and collection bound |
| `7149e9aaf`, `229162e2b` | Tree traversal, named input, solver and uniform prices |
| `4e6978bb0`, `75a4c12a5` | TeX, combined gate checks and both reports |
| `8a9fa9662` | Equality case, source review and documentation |

### Evidence on xanthe

All 41 Python programs listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero in separate Python 3.14.4 processes with `-B`.
The final [integrated replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py)
also passed after adding the two outer gate totals. The driver
itself was checked with `bash -n` only. No Lean invocation,
installation, build or PDF rendering ran here.

The [table audit](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py)
tested 76,218 framed probes. Of these, 25,533 bounded cases ran
the word loop for 5,285,730 width gates. The other 50,685 deliberately
oversized frames used the general reader. A separate grid covered
all 2,061 bounded pairs at $0\le b\le 8$, including a nonempty
suffix. It charged 22,654,270 width gates, with 117 cases at the
gate bound and nine at maximum length. All 23,058 individual
insertions passed. The 370 stack examples used 1,418,440 width
gates in 1,852 probes.

Each order on 13 trees produced 129 tables and 2,535,957 linked
bits. The reference first-hit prefix sums agreed after each of
2,042 insertions. The outer gate count adds the width gates to
183,277,032 group gates. Rendering and comparison remain separate.

| Order | Probes | Comparison gates | Width gates | Outer gates | Reads | Writes | Tests |
|---|---:|---:|---:|---:|---:|---:|---:|
| Array | 81,978 | 7,337,904 | 160,079,575 | 343,356,607 | 18,575,867 | 18,655,641 | 16,865,294 |
| Gap | 81,990 | 7,339,044 | 160,139,055 | 343,416,087 | 18,579,927 | 18,659,701 | 16,870,292 |

The gate counts model the circuit. Python caches identical
transitions and charges each call. It buffers decoded rows for
comparison and may move suffix bytes internally.

Static checks found 479 modules and 618 local imports in driver
order. All 2,235 previous axiom queries remain, with 47 added
for 2,282 distinct queries. All 106 named proofs in the 11 new
and 10 modified Lean modules have queries. The placeholder scan
remained clear. Checks also covered delimiters, Python syntax,
local links, TeX braces and environments and `git diff --check`.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** Record the exact PR head on bakkie.
Use a single fresh trust-zero build per worktree with `-M 49152`.
Check the exit status and every axiom report. Require no placeholders
or `sorryAx` and only subsets of `propext`, `Classical.choice` and
`Quot.sound`. Include `indexed_count`, `row_count`, `entry_loss`,
`combine_loss`, `projected_mass`, all new queries, `gather_cons`,
`gather_prices`, `wordFixed_eq`, `wordFrame_max`, `wordSeek_eq`,
`wordStack_raw`, `wordProduce_eq`, `wordRead_eq`, `wordPrepare_bounds`,
`scan_solver`, `uniform_scans` and `uniform_metered`. Kernel replay
is pending.

The [paper TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
are updated. The coordinator's PDF rebuild remains pending.
The inherited PDF SHA-256 is
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

Full bit complexity remains open. The proof still budgets one
unit per visit. Missing costs include constant buses and circuit
construction, wiring and fan-out, physical stacks and call frames,
the composed writers and captured bits, linker lists, raw and
child reader buffers, dimension arithmetic in other readers,
other control, routing and storage.

## Successor from 5355c1beb152 (math-formalize43-197)

**PARTIAL. Lean UNVERIFIED.** The worktree was clean. Fetch and
fast-forward confirmed the draft head at
`5355c1beb1522863ac48251d4d673207bb8d2af3`.

### Inspection before the increment

The initial source check found 462 modules, 590 local imports in
driver order, 2,212 distinct axiom queries and no whole-word
`sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`.
I traced the four earlier [rank-loss findings](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
through their inputs. The strict lower count in `indexed_count`
ranges over the full token type even when the image is restricted.
`row_count` uses active bag pins and every edge pin. In `entry_loss`
the terminals are fixed and only the edge image can shrink.
`combine_loss` removes the resize and emission maps and uses
the length of the sorted union from `exposed_values`. The bound
and the sign are both needed in `projected_mass`. These four
findings remain pending fresh verification on bakkie.

At the starting head, [insertion](research/reports/2026-11-29-general-urm-treewidth/URMTableSearch.lean)
decoded a complete payload, re-encoded it as a local bit list,
compared that list with the query and then saved the marked list.
This increment targets the local record buffer on this path.

### Single-pass insertion probes

**PARTIAL. Lean UNVERIFIED.** The producer now compares and saves
each input bit as it arrives. It no longer materializes a second
copy of the probed record. The raw stack reader, the two child
passes and the linker's comparison path have separate costs.

* [One bit](research/reports/2026-11-29-general-urm-treewidth/URMTableProbeBit.lean)
  updates table scratch, the difference flag and the split query.
  The loop keeps reading after either a mismatch or query exhaustion.
  The [frame reader](research/reports/2026-11-29-general-urm-treewidth/URMTableProbeFrame.lean)
  feeds it both unary tags and exactly the indicated number of
  fixed bits. On complete frames the fixed bits may be arbitrary.
  The [split](research/reports/2026-11-29-general-urm-treewidth/URMTableProbeSplit.lean)
  is independent of the incoming stacks. Only progress and the
  prefix decomposition are needed on truncated input.
* [A probe](research/reports/2026-11-29-general-urm-treewidth/URMTableProbe.lean)
  returns the restored query and unread suffix. With $j$ marked
  bits and $m$ paired positions it uses $2m+1$ gates and, including
  the eventual table pops, $4j+4m$ transfers and $3j+m+3$ tests.
  [Loop counts](research/reports/2026-11-29-general-urm-treewidth/URMTableProbeCounts.lean)
  tie these meters to the actual paired prefix and the sum of
  the two tag lengths and fixed loop tests. On good keys each
  partial dimension and the remaining width fit in a word of
  $1+\lfloor\log_2 K_b\rfloor$ bits. This gives capacity only.
* [Space](research/reports/2026-11-29-general-urm-treewidth/URMTableProbeSpace.lean)
  covers the pending raw stack, saved and unread table bits,
  query scratch, remaining query and one reserved marker at
  every bit of a probe. The logical stack bound stays
  $2+W(1+K_b)$ bits. The width arithmetic and physical storage
  costs remain open.
* [Insertion](research/reports/2026-11-29-general-urm-treewidth/URMTableInsert.lean)
  uses $m\le j-1$ to allow $4(K_b+1)+2$ decisions per position.
  This also covers setup and termination and both child passes
  at their respective positions. The transfer allowance remains
  $8(K_b+1)$. The [walk bounds](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  use the new decision coefficient.
* [Exact insertion](research/reports/2026-11-29-general-urm-treewidth/URMTableProbePrice.lean)
  and [collection](research/reports/2026-11-29-general-urm-treewidth/URMTableTotals.lean)
  charges no longer need a sum over the probed tag lengths.
  The new `gather_control` also eliminates the probed lengths
  altogether given the transfer count. In the notation of the
  [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md),
  $4J+4G+6R+5L'=3F+4C_0+16p+16r+4a+2$ per collection.

| Pushed checkpoints | Work |
|---|---|
| `6f26b8999` | Initial inspection |
| `d62065202`, `bfcac5886`, `1a8993f94` | Reader, reference comparisons and probe charges |
| `743c1f92b`, `5dc8f999b`, `f72b3272f` | Integration, walk bounds, space and aggregate identities |
| `40b6e5dbe`, `9816d47db` | [Paper TeX](preprints/general-urm-treewidth/paper.tex) and both reports |
| `70154581c`, `4cf7c61fc` | Loop counts, register capacity, replay checks and documentation |

### Evidence on xanthe

All 41 Python programs in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero in separate Python 3.14.4 processes with `-B`.
Both affected programs passed again after adding the aggregate
cross-check and prefix and width checks. The shell driver itself
was checked with `bash -n` only. No Lean invocation, build,
installation or PDF rendering ran on xanthe.

The [table audit](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py)
checked 76,218 framed probes, with 762 zero-width fixed fields
and 582 hits. It covered all fixed bit patterns at four dimensions,
including invalid endpoints, varied queries, three suffixes and
three older scratch bits. Before popping table scratch it recorded
392,580 paired positions, 861,378 gates, 1,567,539 reads and as
many writes, and 2,185,992 tests. The separate query reference
passed all 16,129 short bit-string pairs. All 23,058 insertions
preserved the suffix, including 17,136 hits. The 370 stack examples
had 2,026 pop boundaries and 748 strict decreases.

The [integrated replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py)
checked 13 trees in each order. Both runs built 129 tables, made
2,042 queries, installed 1,983 keys and matched all 2,535,957
linked bits against their respective references. The three
collection identities held at each node. The totals include the
raw and admitted codes, child records, counter bank, child scans,
raw stack, insertion and description.

| Order | Probes | Comparison gates | Insertion tests | Total reads | Total writes | Total tests |
|---|---:|---:|---:|---:|---:|---:|
| Array | 81,978 | 7,337,904 | 16,704,858 | 18,575,867 | 18,655,641 | 16,865,294 |
| Gap | 81,990 | 7,339,044 | 16,709,856 | 18,579,927 | 18,659,701 | 16,870,292 |

On these fixtures the new reader saved 3,600,133 and 3,599,877
tests respectively against tranche 42. Reads, writes and gates
were unchanged. These are model charges. Python buffers rows and
trial results for comparison and may move suffix bytes internally.

The final static scan found 468 Lean modules, 597 local imports
in driver order and 2,235 distinct axiom queries. All previous
queries remain and 23 are new. The six new and eight modified
Lean files contain 70 named proofs, each with a query. The
placeholder scan above remained clear. Additional checks covered
delimiters, Python syntax, local document links, TeX braces and
environments, aggregate arithmetic and `git diff --check`.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** Record the exact head on bakkie.
Use one fresh trust-zero build per worktree with `-M 49152`.
Check the exit status, absence of placeholders and `sorryAx`,
and require all axiom reports to use only subsets of `propext`,
`Classical.choice` and `Quot.sound`. Include `indexed_count`,
`row_count`, `entry_loss`, `combine_loss`, `projected_mass`, all
new queries, `seek_under`, `place_row`, `place_bound`, `gather_prices`,
`gather_balance`, `collection_bound_raw`, `prepare_bounds`,
`scan_solver`, `uniform_scans` and `uniform_metered`. Kernel replay
and the coordinator's [PDF rebuild](preprints/general-urm-treewidth/paper.pdf)
are pending. The inherited PDF SHA-256 remains
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

Full bit complexity remains open. The estimate charges one unit per visit.
Outstanding costs include representing the composed writers
and their captured bits, linker lists, raw and child reader buffers,
physical stacks and call frames, computing and updating dimensions,
circuit construction, wiring, fan-out, routing, constant banks,
other control and storage.

## Successor from cba6248b6fbc (math-formalize42-197)

**PARTIAL. Lean UNVERIFIED.** The worktree was clean. Fetch and
fast-forward found the draft branch already at
`cba6248b6fbc0faa4c444160b6082525ddced5f1`.

### Inspection before the increment

The initial source scan found 458 Lean modules, 2,196 distinct
axiom queries and no whole-word `sorry`, `sorryAx`, `admit`,
`axiom` or `native_decide`. I checked the four earlier
[rank-loss findings](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
against the source. The map in `indexed_count` counts all tokens,
so order reflection applies even to a restricted image. The live
pin image in `row_count` uses `pin_values`. The inclusion in
`entry_loss` keeps the terminals fixed, and `combine_loss` unwraps
both option maps before applying the entry bound. The dependency
of `projected_mass` on this chain remains. All four findings
still need a fresh bakkie check.

In [table search](research/reports/2026-11-29-general-urm-treewidth/URMTableSearch.lean)
the comparator used the same query list at every probe. Its gates
were priced, but the reads and storage of that query were missing.
This increment targets the query buffer and its comparison loop.

### Insertion query storage

**PARTIAL. Lean UNVERIFIED.** The producer's table collector now
uses the restored query on every subsequent probe. The query input
comes from the renderer. The fetched table body remains local.
The linker has its own lists and comparison path.

* [Staging and termination](research/reports/2026-11-29-general-urm-treewidth/URMTableBuffer.lean)
  use bit shifts. For a query of $q$ unmarked bits, staging takes
  $3q$ transfers. A hit discards the query. A miss shifts it twice
  onto the fresh stop and adds a marker. The second shift writes
  the new body. Counting setup, the last table scratch test and
  any stop work, a hit takes $4q$ transfers and $3(q+1)+1$ tests,
  a miss $7q+3$ transfers and $4(q+1)+2$ tests, beyond the probes.
* [Comparison](research/reports/2026-11-29-general-urm-treewidth/URMTableQuery.lean)
  pairs $m=\min(q,j-1)$ bits with a marked record of length $j$.
  The loop accumulates differences and observes both ends. Popping
  the paired query prefix back above the untouched suffix restores
  the query. This costs $4m$ transfers and $3(m+1)$ decisions,
  with the original $2m+1$ gates. The [space bound](research/reports/2026-11-29-general-urm-treewidth/URMTableLive.lean)
  allows the saved prefix and the unread query to share the
  original reserve at every split.
* [Search](research/reports/2026-11-29-general-urm-treewidth/URMTableSearch.lean)
  charges the marked record and the paired query separately.
  [Insertion](research/reports/2026-11-29-general-urm-treewidth/URMTableInsert.lean)
  preserves the ordered table over any suffix and the same gate
  count. The [balance proof](research/reports/2026-11-29-general-urm-treewidth/URMTableBalance.lean)
  now includes all query reads. The allowance per table position
  is $8(K_b+1)$ transfers and $6b+5+5(K_b+1)$ decisions.
  The [uniform estimate](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  uses the new coefficients for both walks.
* [Single insertion](research/reports/2026-11-29-general-urm-treewidth/URMTableProbePrice.lean)
  and [whole collection](research/reports/2026-11-29-general-urm-treewidth/URMTableTotals.lean)
  have additional exact identities. They recover transfers and
  tests from lengths, framing, probed records and the reference
  comparison counts. The key equalities are $G=2\sum m+p$ for
  $p$ probes and $G$ gates, and preservation of both dimensions
  under canonicalization.

| Pushed checkpoints | Work |
|---|---|
| `96807ba2e` | Initial inspection |
| `37fd9477c`, `6c15b72ae` | Query loops, exact prices and Python replays |
| `9ae0a5f38`, `498b98abe` | Producer integration, walk bounds and aggregate checks |
| `d047bdbc3`, `c301025ed` | [TeX](preprints/general-urm-treewidth/paper.tex), [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) |
| `ee162e260`, `70b377cc0` | Query prefix space and explicit suffix in the collection induction |

### Evidence on xanthe

All 41 Python programs listed in [the driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero in separate Python 3.14.4 processes with `-B`.
Only `bash -n` was used on the driver itself. No Lean invocation,
build, installation or PDF rendering ran on xanthe.

[Table replay](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py)
checked all 16,129 ordered pairs of bit strings of lengths zero
through six. Every query returned intact, with 71,508 paired
positions, 143,016 reads, as many writes and 262,911 end tests.
All 23,058 insertions over suffixes passed, including 17,136 hits.
The 370 stack examples covered 2,026 boundaries, 748 strict
decreases and 35,036 paired positions.

[Integrated replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py)
ran 13 trees in each order. Each run made 2,042 queries with
79,328 bits. The 1,983 new keys accounted for 77,662 of those
bits. Each order had 35,857 unequal-length comparisons. The
81,978 array probes paired 3,627,963 bits. The 81,990 gap probes
paired 3,628,527. The formulas for the two collection totals
agreed at every node. All 2,535,957 linked bits per order matched
the corresponding reference.

| Model component per order | Reads | Writes | Control tests |
|---|---:|---:|---:|
| Codes, child records and counter bank | 2,341,912 | 2,341,912 | 117,149 |
| Child scans | 170,732 | 170,732 | 16,658 |
| Raw stacks | 81,499 | 81,499 | 7,894 |
| Insertion, array | 15,829,681 | 15,909,455 | 20,304,991 |
| Insertion, gap | 15,833,741 | 15,913,515 | 20,309,733 |
| Description | 152,043 | 152,043 | 18,735 |
| Total, array | 18,575,867 | 18,655,641 | 20,465,427 |
| Total, gap | 18,579,927 | 18,659,701 | 20,470,169 |

Each total uses its own insertion row. The 79,774 extra writes
match the length of the 129 stored tables. Python buffers rows
and trial outputs for comparison and may move suffix bytes.
These numbers count only the modeled operations.

Static inspection found 462 Lean modules, 590 local imports and
2,212 distinct axiom queries. The driver lists each module once
in dependency order. All previous queries remain, with 16 new
queries. All 57 named proofs across the four new and seven changed
Lean modules have queries. The source scan above remains clear.
Other checks covered delimiters, Python syntax, local links, TeX
braces and environments, replay totals and `git diff --check`.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** Log the exact head on bakkie and run
one fresh build per worktree at trust zero with `-M 49152`.
Check the exit status and the absence of placeholders and
`sorryAx`. Require only subsets of `propext`, `Classical.choice`
and `Quot.sound` in the axiom output. Include `indexed_count`,
`row_count`, `entry_loss`, `combine_loss`, `projected_mass`, all
new queries, `place_row`, `place_bound`, `gather_balance`,
`collection_bound_raw`, `prepare_bounds`, `scan_solver`,
`uniform_scans` and `uniform_metered`. Kernel replay and the
coordinator [PDF rebuild](preprints/general-urm-treewidth/paper.pdf)
are pending. The inherited PDF SHA-256 remains
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

Full bit complexity remains open. The estimate still charges a
unit per visit. Outstanding costs include representing the raw
and description writers and captured bits, linker lists, fetched
record buffers, physical stacks and call frames, circuit construction
for decoded dimensions, wiring, fan-out, routing, remaining constant
banks, storage and control.

## Successor from bf0510e68e06 (math-formalize41-197)

**PARTIAL. Lean UNVERIFIED.** The worktree was clean. Fetch and
fast-forward confirmed the draft branch was already at
`bf0510e68e06a72ac424b4d2d11ee8e98d06e1cd`.

### Inspection before the increment

The initial source scan found 452 Lean files, 2,169 axiom queries
and no whole-word `sorry`, `sorryAx`, `admit`, `axiom` or
`native_decide`. I checked the [rank-loss source](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
against its definitions. In `indexed_count` the restricted image
uses the full token count, so the two inequalities from
`indexRank_le` apply. In `row_count` the active terminals and
all occurrence indices are the domain of `pin_values`.
In `entry_loss` only the edge image shrinks. In `combine_loss`
the two option maps expose the resize and the entry, and the union
in `exposed_values` supplies the length needed by `projected_mass`.
The 39 local modules through rank loss have 220 queries. Including
class projection and pin transport gives 48 modules and 286 queries,
all unchanged since `4f1c64c3f`. All four earlier findings still
need fresh axiom output on bakkie.

The proposal writer, filter and final fold each had work pending
after a recursive call on the remaining proposals. The gate count
for a counter advance also left the storage of the next phase
unpriced. These are the targets of this increment.

### Counter storage and admission order

**PARTIAL. Lean UNVERIFIED.** Insertion and join groups now use
the new loop. The previous [two-stream sweep](research/reports/2026-11-29-general-urm-treewidth/URMCodeSweep.lean)
remains a reference. The new cost covers logical bank writes and
reads, including disabled positions and the last carry.

* [Counter bank](research/reports/2026-11-29-general-urm-treewidth/URMCodeBank.lean) encodes the shared top
  word, phase flag and each enable and digit. Its width is
  $B_d(h)=d+1+h(d+1)$. Reading over an arbitrary suffix gives
  the bank and the untouched suffix. The number of registers is
  invariant under an advance.
* [Generation and screening](research/reports/2026-11-29-general-urm-treewidth/URMCodePump.lean) use the
  fetched values. Each phase consumes one temporary raw record
  or the terminal zero. The stack begins with a stop. An admission
  pushes the entire marked record. [Induction on the counter trace](research/reports/2026-11-29-general-urm-treewidth/URMCodePumpTrace.lean)
  gives the reversed passing order and all three costs.
  [Initialization](research/reports/2026-11-29-general-urm-treewidth/URMCodeStack.lean) includes the first
  bank as well as the stack stop.
* [Draining the stack](research/reports/2026-11-29-general-urm-treewidth/URMCodeDrain.lean) applies the
  operation before the next pop. The result is the right fold
  on the original passing list, even when it is empty. Both
  the [list specialization](research/reports/2026-11-29-general-urm-treewidth/URMCodeSource.lean) and
  [trial fold](research/reports/2026-11-29-general-urm-treewidth/URMStreamCodes.lean) use this reader.
  The two loops are tail recursive in the draft definitions.
  This removes the pending return operations across proposals.
* For $N$ proposals, $M$ admissions and marked length $j=hd+1$,
  the [space argument](research/reports/2026-11-29-general-urm-treewidth/URMCodeRoom.lean) allows
  $1+\min\{Nj+1,Mj+j\}$ logical bits for the raw tape and
  stack together at each raw write, including the final stop.
  The separate bank uses $B_d(h)$ bits. Local values, captured
  outputs and machine storage are outside these lengths.
* [Arbitrary child payloads](research/reports/2026-11-29-general-urm-treewidth/URMCodeBitCost.lean) still have
  a fixed test price at given dimensions. The phase count is
  $N+1$ even when no records pass. Including $U$ bits of untagged
  child data, the [group charges](research/reports/2026-11-29-general-urm-treewidth/URMCodeAdmission.lean)
  are $U+(N+1)B_d(h)+(N+M)j+2$ reads and as many writes,
  with $3N+M+3$ decisions. The [allowance](research/reports/2026-11-29-general-urm-treewidth/URMCodeAllowance.lean)
  adds $4B_d(7b+1)$ transfers per visit. The [polynomial bound](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  includes this term in both directions. The gate and decision
  allowances are unchanged.

| Pushed checkpoints | Work |
|---|---|
| `be137b796` | Inspection before the increment |
| `a8f33e905`, `e71e18aea` | Bank serialization and single-record screening |
| `48c171c2e`, `4fb8c732a` | Python replays, phase trace and tail fold |
| `486237300`, `f305ad416` | Producer integration, both walk bounds and logical space |
| `ade3e6126`, `3cce792dc` | [TeX](preprints/general-urm-treewidth/paper.tex), [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) |
| `c1fd14c34` | Explicit recursive rewrite and separate reserve inequalities |

### Evidence on xanthe

All 41 Python programs in [the driver](research/reports/2026-11-29-general-urm-treewidth/check.sh) exited
successfully in separate Python 3.14.4 processes with `-B`.
I ran only `bash -n` on the driver itself. No Lean invocation,
build, installation or PDF rendering ran here.

[Code replay](research/reports/2026-11-29-general-urm-treewidth/urm-code-audit.py) checked 21,294 bank and
suffix fixtures with 156,366 bits each way. The 1,323 keep
patterns with suffixes included empty and zero-width records.
For 4,160 arbitrary child payloads the bank added 108,640 bits
each way. The 311 code sweeps tested 12,447 proposals with 120
admissions, 390,437 bank bits and 671,649 bits overall in each
direction. The temporary tape and stack together peaked at 351 bits.

[Integrated replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) ran 13 trees in
each order. In each run 355 groups made 38,541 proposals, with
461 admissions and 178 empty admission lists. The 38,896 phases
added 1,352,374 reads and the same number of writes. The maximum
bank used 36 bits, the maximum raw record 26 bits and the largest
combined temporary tape and stack 209 bits. Code generation,
screening and trials used 183,277,032 gates. All 2,535,957
linked bits agreed with the corresponding reference per order.

| Model component per order | Reads | Writes | Control tests |
|---|---:|---:|---:|
| Raw and admitted codes and untagged child records | 989,538 | 989,538 | 78,253 |
| Counter bank and phase tests | 1,352,374 | 1,352,374 | 38,896 |
| Child scans | 170,732 | 170,732 | 16,658 |
| Raw stacks | 81,499 | 81,499 | 7,894 |
| Insertion, array | 8,337,437 | 8,417,211 | 8,851,413 |
| Insertion, gap | 8,340,369 | 8,420,143 | 8,854,427 |
| Description | 152,043 | 152,043 | 18,735 |
| Total, array | 11,083,623 | 11,163,397 | 9,011,849 |
| Total, gap | 11,086,555 | 11,166,329 | 9,014,863 |

Use only the corresponding insertion row for each total. The
79,774 extra writes equal the combined length of the stored
tables. Python buffers decoded rows and trial outputs for the
forward comparison. The gap comparison also reorders the admitted
codes. These figures count the modeled operations only.

The driver lists all 458 local Lean modules once in an order
respecting 585 local imports. The 2,196 distinct axiom queries
retain all earlier names and add 27. All 79 named proofs in the
six new and six modified modules have queries. Static checks
covered the source scan above, delimiters in the changed modules,
Python syntax, local links, TeX braces and environments, the
reported totals and `git diff --check`.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** On bakkie log the exact head and
run one fresh build per worktree with trust zero and `-M 49152`.
Check the full exit status, absence of placeholders and `sorryAx`,
and only subsets of `propext`, `Classical.choice` and `Quot.sound`
in the axiom output. Include `indexed_count`, `row_count`,
`entry_loss`, `combine_loss`, `projected_mass`, all new queries,
`filterBits_cost`, `consume_eq`, `drive_eq`, `produce_eq`,
`prepare_bounds`, `scan_solver`, `uniform_scans` and `uniform_metered`.
Kernel replay and the coordinator [PDF rebuild](preprints/general-urm-treewidth/paper.pdf)
are pending. The inherited PDF SHA-256 remains
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

Full bit complexity remains open. The estimate retains a unit
per candidate visit. Outstanding costs include the raw and
description writers and captured bits, linker lists, physical
stacks, local record buffers and call frames, constructing
circuits for decoded dimensions, wiring and fan-out, other
constants, routing, storage and control.

## Successor from 1c50cd2c09e4 (math-formalize40-197)

**PARTIAL. Lean UNVERIFIED.** The initial worktree was clean. Fetch
and fast-forward found the draft branch already at
`1c50cd2c09e4774c58f090f1b82856d7c1e08916`.

### Inspection before the increment

I read the four repaired [rank-loss proofs](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
against the rank indexing, pin image and exposed union definitions.
The restricted image in `indexed_count` uses the count on the full
domain in both directions. In `row_count` the restriction includes
only live bag positions and all retained occurrences. The edge
inclusion in `entry_loss` gives both the bound and the sign. At a
join `combine_loss` transports these through the resize and
identifies the full exposed cardinality with the chain length.
Both conclusions feed `projected_mass`.

The 39 local modules through rank loss have 220 axiom queries.
Including projection and pin transport gives 48 modules and 286
queries. All 48 still agree with the repair at `4f1c64c3f`.
The initial dossier scan found no whole-word `sorry`, `sorryAx`,
`admit`, `native_decide` or `axiom`. I found no new source defect
in this chain. The four previous `sorryAx` findings still require
a fresh bakkie log.

### Representative tables and scan restarts

**PARTIAL. Lean UNVERIFIED.** The producer now carries the
restored right table between left rows. Insertion keeps the
examined prefix on a second bit stack, including a hit. The
ordered tables, visits, comparison gates and original description
are unchanged in the draft proofs. The additional transfers and
decisions enter preparation and both walk bounds.

* [Saving and popping bits](research/reports/2026-11-29-general-urm-treewidth/URMTableScratch.lean)
  and [search](research/reports/2026-11-29-general-urm-treewidth/URMTableSearch.lean)
  give four transfers per marked bit probed. Saving a record
  of length $j$ adds $j+1$ tests and popping it adds $j$. The
  final test occurs once per search. Only a miss consumes a
  stop and emits a fresh stop and record. The [insertion law](research/reports/2026-11-29-general-urm-treewidth/URMTableInsert.lean)
  preserves any suffix and the comparison bill.
* The [balance identity](research/reports/2026-11-29-general-urm-treewidth/URMTableBalance.lean)
  gives collection traffic equal to twice the reads plus the
  final table length. The [space argument](research/reports/2026-11-29-general-urm-treewidth/URMTableLive.lean)
  covers the raw stack, one marked query, scratch and the
  unread table together at each probe boundary. It uses the
  same $2+W(1+K_b)$ bound as the earlier pop boundaries.
* Each [record pass](research/reports/2026-11-29-general-urm-treewidth/URMTableTurn.lean)
  reverses the row sequence. The [return pass](research/reports/2026-11-29-general-urm-treewidth/URMTableRewind.lean)
  implements the right fold and restores the table over its
  original suffix. Both passes together take $4L_X$ transfers
  and $2C_X$ tests for a table of $L_X$ bits with $C_X$ markers
  and unary bits. The [join accumulator](research/reports/2026-11-29-general-urm-treewidth/URMStreamPairs.lean)
  uses the returned store at each step. It makes no right scans
  for an empty left side. An empty right side still costs two
  stop reads and two stop writes per left row.
* The [table budget](research/reports/2026-11-29-general-urm-treewidth/URMTableStore.lean)
  allows $4(K_b+1)$ transfers and $6b+5+2(K_b+1)$ tests per
  position. The number of positions is unchanged. The
  [uniform estimates](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  use the new polynomial coefficient for each direction.

| Pushed checkpoints | Work |
|---|---|
| `3f4537890` | Inspection before the increment |
| `63b7b60aa`, `da63227c9` | Scratch stack, insertion and per-position prices |
| `85ce41d37`, `d14d9e487`, `7520e4c3e` | Two passes, restored right state and preparation bounds |
| `fa975471f`, `bb33bc59a`, `2fb417f64` | Replays, live stack bounds and read/write balance |
| `622463c01`, `2422a2e58` | [TeX](preprints/general-urm-treewidth/paper.tex), [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) |
| `008cff3c9` | More explicit search and fold proofs |

### Evidence on xanthe

All 41 Python programs in [the driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed in separate Python 3.14.4 processes with `-B`. After adding
the probe and record boundary assertions I reran the two affected
programs. Both passed. I checked the shell driver with `bash -n`
only. No Lean, builds, installations or PDF rendering ran here.

[Table replay](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py)
checked 23,058 insertions with 17,136 hits, 370 stack examples
and 3,213 scans of 5,481 rows. All reversed tables and restored
inputs matched across the suffix fixtures, including 1,008
paired cases. Restoration scans used 352,296 reads, 352,296
writes and 72,576 decisions.

[Integrated replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py)
ran 13 trees in each order. There were 133 child scans of 2,164
rows, with 21 right scans for 21 left rows. The 129 tables kept
1,983 new keys from 2,042 emissions. The length decreased on
59 hits. The logical space assertion held at all 81,978 probes
in array order and 81,990 in gap order. Scratch received
4,167,727 and 4,169,193 bits respectively. In both orders the
excess of writes over reads was exactly the 79,774 stored bits.

| Model component per order | Reads | Writes | Control tests |
|---|---:|---:|---:|
| Code loops and untagged records | 989,538 | 989,538 | 117,149 |
| Child scans | 170,732 | 170,732 | 16,658 |
| Raw stacks | 81,499 | 81,499 | 7,894 |
| Insertion, array | 8,337,437 | 8,417,211 | 8,851,413 |
| Insertion, gap | 8,340,369 | 8,420,143 | 8,854,427 |
| Description | 152,043 | 152,043 | 18,735 |
| Total, array | 9,731,249 | 9,811,023 | 9,011,849 |
| Total, gap | 9,734,181 | 9,813,955 | 9,014,863 |

Each total uses the corresponding insertion row. The counters
cover these operations during preparation. Python buffers decoded
rows for forward enumeration and may move suffix bytes internally.
The two linking paths agreed on the 2,535,957 linked bits per
order. These finite comparisons give no kernel evidence.

The driver lists 452 local Lean modules once each in an order
respecting 577 local imports. There are 2,169 distinct axiom
queries, retaining all 2,143 earlier names. All 77 named proofs
in the seven new and eight modified modules have queries. Static
checks covered the source scan above, changed Lean delimiters,
Python syntax, local links, TeX braces and environment nesting,
the two reported totals and `git diff --check`.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** On bakkie record the exact head
and run one fresh build per worktree with trust zero and
`-M 49152`. Require successful exit, no placeholders, no
`sorryAx` dependencies and only subsets of `propext`,
`Classical.choice` and `Quot.sound`. Include the earlier four
rank-loss findings and `projected_mass`, all new queries,
`place_eq`, `place_bound`, `readStore_pair`, `produce_eq`,
`prepare_bounds`, `scan_solver`, `uniform_scans` and
`uniform_metered`. Fresh verification, kernel replay and the
coordinator [PDF rebuild](preprints/general-urm-treewidth/paper.pdf)
remain pending. The inherited PDF SHA-256 is unchanged at
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

Full bit complexity remains open. The stack bounds concern logical
contents at the indicated boundaries. Costs still to cover include
physical storage, local record buffers, pending writers and their
captured bits, local linker lists, call stacks, constructing circuits
for decoded dimensions, wiring, fan-out, constants, other routing
and control. The unit per candidate visit remains.

## Successor from 211587cf8486 (math-formalize39-197)

**PARTIAL. Lean UNVERIFIED.** The clean worktree and fetched draft
PR branch agreed at `211587cf84866518bb53e7f5168c9d2780f63df4`.
The fast-forward made no change.

### Rank-loss inspection before the increment

I compared the four [rank-loss proofs](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
and their imports with the repair in `4f1c64c3f`. The local closure
through this module has 39 files and 220 axiom queries. Including
[projection](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean)
and [pin transport](research/reports/2026-11-29-general-urm-treewidth/URMPinTransport.lean)
gives 48 and 286. No files in this union changed since the repair.
A source scan across the dossier found no whole-word `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom`.

* `indexed_count` uses witnesses in the restricted image for both
  directions of the bijection. The count below each witness ranges
  over the original token type. Applying `indexRank_le` twice rules
  out collisions between distinct reached values. The identity
  restriction in `image_count` also uses this argument.
* In `row_count`, the explicitly typed map includes the active mask
  subtype and all retained edge indices. The fifth row field applies
  the full index to exactly the ranks used by `pin_values`.
* In `entry_loss`, the two terminal images agree. The occurrence
  image inclusion gives both cardinal monotonicity and the
  subtraction formula for the exponent of the charge.
* For `combine_loss`, the map over `branch` transports the entry
  along `bag_card`. The map in `emit` supplies the compression with
  both terminal arguments equal. Sorting and mapping the union in
  `numeric` gives its cardinality, identified by `exposed_values`.
  The bound and sign then justify `cell_payment` in `projected_mass`.

I found no further source defect to repair. The four earlier
`sorryAx` findings remain pending a fresh bakkie axiom log.

### Writing the description and reading it into the register buffer

**PARTIAL. Lean UNVERIFIED.** The earlier producer and the separate
parser remain specifications. The new preparation path uses a fold
on compact code records, a pair of output destinations and a linker
that consumes the result directly.

* [The admitted-code fold](research/reports/2026-11-29-general-urm-treewidth/URMCodePassing.lean)
  recovers the list reader when its step is cons. The
  [trial reader](research/reports/2026-11-29-general-urm-treewidth/URMStreamCodes.lean)
  uses the same reads and control tests without constructing that
  list. Filtering a failed join or suppressing an occupied insertion
  retains the trial gates. Edge actions distinguish skip and take.
* [Writer composition](research/reports/2026-11-29-general-urm-treewidth/URMStreamWriter.lean)
  prepends bits without charging a suffix. [The group fold](research/reports/2026-11-29-general-urm-treewidth/URMStreamBlock.lean)
  reverses stack pushes while keeping the raw and nested action
  fields in order. Each empty group still contributes its delimiter.
  [Each node](research/reports/2026-11-29-general-urm-treewidth/URMStreamNode.lean)
  drains its stack into the representative tape for the parent.
  [The tree writer](research/reports/2026-11-29-general-urm-treewidth/URMStreamTree.lean)
  preserves the producer counters and writes the description once.
* [The linker](research/reports/2026-11-29-general-urm-treewidth/URMStreamLink.lean)
  passes the left buffer into the right child before reading the
  local fields. Its comparison with separate parsing and assembly
  includes arbitrary strings and the fallback at depth zero.
  [The round trip](research/reports/2026-11-29-general-urm-treewidth/URMStreamPrice.lean)
  specifies the assembled output, preserved suffix, transfers and
  exact tests on an encoding. On valid named inputs `prepare_tests`
  identifies the visits, both transfers and the extra decisions.
  `prepare_total` bounds the sum of the measured control counter
  and these two transfers by
  $7J_{\rm vis}+P_{\rm tab}(6b+4)+3T$.
* [The input budget](research/reports/2026-11-29-general-urm-treewidth/URMForestInput.lean)
  covers the tests on general strings by the actual transfers.
  [Both uniform estimates](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  use the other direction's transfer allowance in the sum of the
  two bounds. Each estimate still concerns a single walk.

| Pushed checkpoints | Work |
|---|---|
| `b7c1a2d5c` | First inspection of rank loss and dependencies |
| `9f7430ea5`, `c0dfd035b`, `1c27222a2` | Writers, trials, edge actions, nodes and tree |
| `c2f8bb255` | Compact reader folded into the trials |
| `fb5ade683`, `4bbae3018` | Field and linker readers, preparation and both walk estimates |
| `62eefe11e` | Writer, trial, stack and register replays |
| `62fd89d23`, `41d06ba52`, `b34609dc8` | Framing formula, round trip, named-input counters and combined estimate |
| `e70d71004`, `5fc86ad5a`, `b34609dc8` | [TeX](preprints/general-urm-treewidth/paper.tex), [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) |

### Evidence on xanthe

All 41 programs listed by [the driver](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed in separate Python 3.14.4 processes with `-B`. The shell
driver itself had a syntax check only. The
[writer cases](research/reports/2026-11-29-general-urm-treewidth/urm-stream-audit.py)
cover all 64 triples of group lengths from zero to three and all
63 suffixes through length five, for 4,032 comparisons.

The [integrated replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py)
checked 13 trees in each order. Each order had 38,541 proposed
codes and 461 admissions. The 129 tables received 2,042 raw rows,
with 1,983 new keys and 59 hits. All 152,043 description bits
matched the list writer in each order. The direct linker and the
separate parser and assembler agreed on register operations, clock,
gate counts and all 2,535,957 linked bits. An initial discrepancy
in the Python statistics for child groups was corrected before
the final runs. The two paths now also agree on 669 empty groups.

| Description decisions per order | Count |
|---|---:|
| Arity | 258 |
| Raw list lengths | 2,171 |
| Dimensions | 5,723 |
| Nested action lengths | 6,499 |
| Action flags | 4,084 |
| Total | 18,735 |

| Measured component | Reads | Writes | Control tests |
|---|---:|---:|---:|
| Array before description | 5,326,113 | 5,316,813 | 565,311 |
| Gap before description | 5,327,579 | 5,318,279 | 565,381 |
| Description in either order | 152,043 | 152,043 | 18,735 |
| Total, array | 5,478,156 | 5,468,856 | 584,046 |
| Total, gap | 5,479,622 | 5,470,322 | 584,116 |

These totals include code loops, child scans, raw stacks, insertion
and the description. They exclude the rest of a walk. Python
materializes shared tails and reuses canonicalization and register
operations. These checks provide no kernel evidence.

The driver lists all 445 local Lean files once, respecting 567
local imports. There are 2,143 distinct axiom queries, retaining
all 2,095 previous names. The ten new modules contribute 45 and
the three modified modules add three. All 71 named theorems and
lemmas in these 13 files have queries. The whole-word source
scan above remained clear. Static checks also covered Lean
delimiters, Python syntax, local links, TeX braces and environment
nesting, shell syntax and `git diff --check`.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** No Lean, build, installation or
PDF rendering ran on xanthe. On bakkie record the exact head
and use a single fresh build per worktree with trust zero and
`-M 49152`. Check successful exit, zero placeholders, zero
`sorryAx` dependencies and axiom sets contained in `propext`,
`Classical.choice` and `Quot.sound`. Include the four rank-loss
results and `projected_mass`, the new modules, `foldPassing_eq`,
`slotted_eq`, `prepare_bounds`, `scan_solver`, `uniform_scans` and
`uniform_metered`. Kernel replay and the coordinator
[PDF rebuild](preprints/general-urm-treewidth/paper.pdf) remain pending.
The inherited PDF SHA-256 is unchanged at
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

Full bit complexity remains open. Costs still needed include
representing the pending writers and their captured bits,
shared tails, restarts, local payload, action and job lists,
call stacks and other storage, generating circuits for decoded
dimensions, wiring, fan-out, constants, input routing and
remaining control. A unit per candidate visit remains.

## Successor from d2ef77e01c8f (math-formalize38-197)

**PARTIAL. Lean UNVERIFIED.** The initial clean HEAD and the fetched
PR branch were both `d2ef77e01c8fbc76ea19f8662251f65e010bed03`.
The fast-forward left HEAD there.

### Rank-loss inspection before new work

I traced the [four declarations](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
from the repair at `4f1c64c3f` through
[projected_mass](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean).
I found no further defect by inspection.

* In `indexed_count`, the source of `card_bij` after symmetry is
  the image of the original restricted values. The strict lower
  count still ranges over all tokens. Substituting witnesses
  gives `indexRank` definitionally, and reflecting both inequalities
  via `indexRank_le` proves injectivity on that image.
* In `row_count`, the mask subtype and indices of the retained
  occurrences are the two summands used by `pin_values`. The
  fifth row field indexes the same ranks on the whole token type.
* In `entry_loss`, terminal images coincide. Inclusion of the
  retained occurrence image in the full image justifies both the
  size inequality and the cardinal subtraction in the sign.
* In `combine_loss`, the sorted union in `numeric` has the size
  of the exposed set by `exposed_values`. The two successful maps
  give first the transport along `bag_card`, then the compression
  with the same old and new terminals. The resulting bound and
  sign supply the two hypotheses used to rewrite the cell payment.

The local import closure through `URMRankLoss` contains 39 modules
and 220 axiom queries. Including `URMClassProjection` gives 40 and
224. All 40 match the repair commit. A whole-word source scan for
`sorry`, `sorryAx`, `admit`, `native_decide` and `axiom` was clear.
The four earlier log findings remain open until a fresh bakkie
build reports the actual axiom sets.

### Collecting and reusing stored representatives

**PARTIAL. Lean UNVERIFIED.** The source and paper checkpoints
through `9a2d961af5f123a00066d91d1e2ba376caa3261a` are on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).

* [Insertion](research/reports/2026-11-29-general-urm-treewidth/URMTableInsert.lean)
  takes bits for both the query and the table. The first matching
  record and its suffix are shared. A miss at the stop writes the
  new marked record before it. Each skipped record is copied once.
  The result retains arbitrary trailing bits and the list version's
  exact comparison gate count.
* [The raw stack](research/reports/2026-11-29-general-urm-treewidth/URMTableStack.lean)
  receives marked records in emission order. Its drain renders a
  canonical key directly from each fetched payload. It implements
  the right fold even with earlier work still on the stack. The
  separate description for the linker retains every repetition.
* [Collection](research/reports/2026-11-29-general-urm-treewidth/URMTableCollection.lean)
  on $r$ raw records making $p$ comparisons uses at most
  $1+2r+p\le 4\cdot 2^{2A}$ positions. One covers the two initial
  stop writes and final raw stop read. A record gets a push and
  pop plus space for a possible end insertion. Each comparison
  gets a read and at most one rewrite. A position allows
  $2(K_b+1)$ transfers and $6b+4$ tests, including the equality
  decision. Canonicalization and comparison gates are already
  in the earlier producer cost.
* [At every boundary between pops](research/reports/2026-11-29-general-urm-treewidth/URMTableSpace.lean)
  the two logical lists together use at most $2+S^2C(1+K_b)$ bits.
  After processing a suffix the stack holds the reversed prefix.
  The table occupies at most the marked length of that suffix
  including a stop. The result excludes temporary copies during
  a probe, call frames and the linker script.
* [The child interface](research/reports/2026-11-29-general-urm-treewidth/URMTableStore.lean)
  passes the stored bits with a prefix proof. A parent reads those
  bits directly. A join reads the same right table once per left
  key. For reads or control tests the extra cost remains
  $F(X)+|X|F(Y)$. There is no fresh table write per parent scan.
* [The producer](research/reports/2026-11-29-general-urm-treewidth/URMForestProducer.lean)
  preserves the encoded representatives, description, gate charge
  and visits. The [input bound](research/reports/2026-11-29-general-urm-treewidth/URMForestInput.lean)
  uses $4D(2^A+2^{2A})$ positions for child scans and collection.
  It uses the actual decoded node count on general strings and
  the supplied node count on valid named inputs. The two factors
  enter the [uniform estimates](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  separately, within the same exponent for either walk.

| Pushed checkpoints | Work |
|---|---|
| `61f88a121` | First inspection of the rank-loss chain |
| `fe78e39ee`, `416f6b5d4` | Bit insertion, raw stack and collection costs |
| `0ca39fc3d` | Stored child interface, producer and both walk bounds |
| `28f1b9ca2` | Stack, insertion, stored child and linked program replay |
| `ec72c47e0`, `33ae99b2d` | [TeX](preprints/general-urm-treewidth/paper.tex), [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) |
| `9a2d961af` | Simultaneous length at pop boundaries, tests and corresponding text |

### Evidence on xanthe

All 40 Python programs in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually with Python 3.14.4 and `-B`. I repeated affected
replays after changing the producer and the boundary checks. The
shell driver received a syntax check only.

The [table audit](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py)
checked 23,058 insertions including 17,136 hits over all 63 suffixes
through length five. The expected first hit or stop determined
reads, writes, decisions and comparison gates. The 370 complete
stack examples checked 2,026 boundaries, including 748 strict
decreases. The earlier 3,213 scans of 5,481 rows and 1,008 paired
checks also passed.

The [combined replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py)
used the stored tables to drive the groups in both orders. All
129 tables per order agreed with list collection. The 2,042 raw
rows gave 1,983 new keys and 59 hits. Across 2,171 boundaries
the lengths fell on the hits and stayed constant on each other
pop. Each order made 133 child scans of 2,164 rows. The 21 left
rows at joins triggered 21 right scans.

| Model charge per order | Reads | Writes | Control tests |
|---|---:|---:|---:|
| Code loops and untagged records | 989,538 | 989,538 | 117,149 |
| Child scans | 85,366 | 0 | 8,329 |
| Raw stacks | 81,499 | 81,499 | 7,894 |
| Table insertion, array | 4,169,710 | 4,245,776 | 431,939 |
| Table insertion, gap | 4,171,176 | 4,247,242 | 432,009 |
| Total, array | 5,326,113 | 5,316,813 | 565,311 |
| Total, gap | 5,327,579 | 5,318,279 | 565,381 |

Only one insertion line enters each total. Array order made
81,978 comparisons for 7,337,904 gates. Gap order made 81,990
for 7,339,044. Each matched the list collector node by node.
Both used 183,277,032 generation, admission and trial gates.
All 66,436 trial price comparisons passed. All 2,535,957 linked
bits matched the respective reference. Canonicalization and linking
are shared. Python materializes suffixes that the model shares.

The driver lists all 435 local Lean modules exactly once in import
order. All 2,065 previous axiom query names remain among the 2,095
distinct names. The five new modules contribute 28 queries and
the modified files add two net names. The source scan above was
clear across the dossier. Static checks covered theorem queries
and delimiters in the ten changed Lean files, Python syntax,
relative links, whitespace, TeX braces and environment nesting.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** No Lean, builds, installations or
PDF rendering ran on xanthe. On bakkie record the exact head, use
one fresh build per worktree with trust zero and `-M 49152`, check
successful exit and zero `sorryAx`, and inspect every axiom set
for containment in `propext`, `Classical.choice` and `Quot.sound`.
Include the four rank-loss declarations, `projected_mass`,
`place_eq`, `gather_eq`, `gather_bound`, `boundary_space`,
`readStore_pair`, `close_bound`, `build_eq`, `build_bound`,
`prepare_bounds`, `scan_solver` and both uniform estimates.
Kernel replay and the coordinator [PDF rebuild](preprints/general-urm-treewidth/paper.pdf)
are pending. The inherited PDF SHA-256 is
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

The full bit-time theorem remains written only. Access to the raw
emissions before pushing, shared suffixes and restarts in memory,
other storage and call stacks, circuit construction for decoded
dimensions, wiring, fan-out, remaining constants, input routing
and other control still require bit implementations and bounds.
A unit per candidate visit remains.

## Successor from 483efbd1c9dc (math-formalize37-197)

**PARTIAL. Lean UNVERIFIED.** The clean worktree and the fetched
PR branch agreed at `483efbd1c9dcac3bf9fb78adcd49a6e204bbf87c`.
The fast-forward made no change.

### Rank-loss inspection before the increment

I compared [the four proofs](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
with `0ef35cf60596` and rechecked their local import closure and
the use of both conclusions in [projected_mass](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean).

| Declaration | Source check |
|---|---|
| `indexed_count` | After symmetry the bijection starts at the unindexed image. On a witness its strict lower count over all tokens reduces to `indexRank`. Order reflection in both directions proves injectivity, including repeated witnesses. |
| `row_count` | The active subtype and the emitted occurrence indices give exactly the domain used by `pin_values`. The last row projection uses the same rank function. |
| `entry_loss` | The old and final terminal images agree. The occurrence image lies in the full one, so the set difference in `charge` has the required cardinality and subtraction cannot underflow. |
| `combine_loss` | Sorting and mapping the union in `exposed_values` counts distinct values once. Elimination of the outer map gives the resize and the inner map supplies the compression to `entry_loss`. The resulting bound and sign feed `cell_payment` and `chain_mass`. |

The local closure has 39 files and 220 axiom queries through
`URMRankLoss`, or 40 and 224 including `URMClassProjection`. All
40 match `4f1c64c3f`. A whole-word scan for `sorry`, `sorryAx`,
`admit`, `native_decide` and `axiom` was clear. I found no further
source defect. The four earlier axiom reports remain pending a
fresh build and inspection of the actual axiom sets on bakkie.

### Scanning the child tables

**PARTIAL. Lean UNVERIFIED.** Source and paper checkpoints through
`e3fd00447a8dc53b5b0b2f8cb2d97ec9686725a9` are on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).

* [Table fields](research/reports/2026-11-29-general-urm-treewidth/URMTableFields.lean)
  recover typed endpoints, masks, flags and every rank from the
  parsed row bits. The proof of origin supplies bounds even for
  zero slots. Re-encoding the recovered state gives the payload.
* [The reader](research/reports/2026-11-29-general-urm-treewidth/URMTableTape.lean)
  folds directly over a marked string of tagged keys. It needs
  neither a row count nor a second list of decoded rows. The proof
  gives the original suffix and a unique split. Dimension tests
  equal the reads in the two unary tag loops.
* [The producer](research/reports/2026-11-29-general-urm-treewidth/URMForestProducer.lean)
  scans each unary child once. A join builds both subtrees once
  and writes and reads the right table anew for each left row.
  [The group fold](research/reports/2026-11-29-general-urm-treewidth/URMForestAcross.lean)
  preserves the nested actions including empty groups. For either
  transfers or decisions the [join charge](research/reports/2026-11-29-general-urm-treewidth/URMTablePairs.lean)
  over tables $X,Y$ is exactly $F(X)+|X|F(Y)$ in addition to the
  previous group costs. The untagged group records remain charged.
* [Counting stops](research/reports/2026-11-29-general-urm-treewidth/URMTableCost.lean)
  gives at most $(S+1)^2\le4\cdot2^A$ positions per node even
  when a child is empty. The [budget](research/reports/2026-11-29-general-urm-treewidth/URMTableBudget.lean)
  adds $2(K_b+1)$ transfers and $6b+3$ decisions per allowed
  position. The gate and visit bounds are unchanged.
  [The input proof](research/reports/2026-11-29-general-urm-treewidth/URMForestInput.lean)
  uses the decoded outline size on general input. On valid named
  input it recovers the supplied node count. The additional
  charges fit the same [uniform bound for both walks](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean).

| Pushed checkpoints | Work |
|---|---|
| `caf9f4e84` | First inspection of the four declarations |
| `dbfbc3e8b`, `ec4a482bb` | Field recovery, table reader, scan costs and finite replay |
| `70e96c507`, `abcb8991c` | Producer, input and walk bounds, direct fold and streamed Python replay |
| `02a436dc7`, `bc945896b` | Separate inequalities, [paper source](preprints/general-urm-treewidth/paper.tex), [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) |
| `d2c1fc9b2`, `e3fd00447` | Unique boundary, exact nested costs, adjacent tables and corresponding text |

### Evidence on xanthe

All 40 Python programs listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed under Python 3.14.4 with `-B`. I ran the Python entries
directly and repeated the affected programs after changing the
producer callback and the pair checks. The shell driver itself
received a syntax check only.

| Replay | Observations |
|---|---|
| [Child tables](research/reports/2026-11-29-general-urm-treewidth/urm-table-scan-audit.py) | All 63 suffixes through length five. The 3,213 scans recovered 5,481 rows, including duplicate, mixed-size and zero-slot cases. There were 176,148 bits each way, 8,694 markers and 27,594 tag tests. |
| Pairs | All 1,008 pairs with suffixes passed two back-to-back reads without a separator. Separate nested scans matched the predicted traffic, decisions and marker counts, including empty sides. |
| [Combined replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) per order | 13 trees, 129 nodes, 2,160 groups including 669 empty groups. 133 table scans recovered 2,164 rows. The 21 rows in four left scans caused 21 right scans covering 215 rows. |
| Per-order totals for the table and code loops | 85,366 tagged table bits plus 989,538 untagged group and stream bits give 1,074,904 reads and as many writes. 2,297 markers and 6,032 tag tests plus 117,149 earlier observations give 125,478 control tests. |
| Gates and outputs per order | 183,277,032 generation, admission and trial gates. All 66,436 trial price comparisons passed. All 2,535,957 linked bits matched the respective reference. The two orders used 81,978 and 81,990 key comparisons. The checks share canonicalization and linking. |

The driver covers 430 local Lean modules once each in dependency
order. The 2,065 distinct axiom queries retain all 2,028 previous
names. Five new modules contribute 27 and four existing modules
add ten. The whole-word scan above was clear across all 430.
Static checks covered theorem queries and delimiters in the nine
changed Lean sources, Python syntax, relative links, whitespace,
TeX braces and environment nesting.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** No Lean, builds, installs or PDF
rendering ran on xanthe. On bakkie record the exact head and use
one fresh build per worktree with trust zero and `-M 49152`.
Check successful exit, zero `sorryAx` and axiom sets contained in
`propext`, `Classical.choice` and `Quot.sound`. Include the four
rank-loss results and `projected_mass`, all new queries, `scan_eq`,
`prefix_unique`, `pair_scan`, `build_eq`, `build_bound`,
`prepare_bounds`, `scan_solver` and both uniform estimates.
Kernel replay and the coordinator [PDF rebuild](preprints/general-urm-treewidth/paper.pdf)
are pending. The inherited PDF SHA-256 is
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

The full bit-time theorem remains written only. The measured
reader locates rows within the written table. Source-list access
when writing it, implementing the fold and stack in storage,
circuit construction for decoded dimensions, other control,
constant banks, input routing, wiring and fan-out still need a
bit implementation and bound. A unit per visit remains.

## Successor from ad2a924b35a9 (math-formalize36-197)

**PARTIAL. Lean UNVERIFIED.** The initial clean checkout and the
fetched PR branch agreed at `ad2a924b35a96886f89683edc419b24826f336b0`.
The fast-forward made no change.

### First check of the four rank-loss repairs

I compared [URMRankLoss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
against `0ef35cf60596` and followed the dependencies through
[projected_mass](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean).

| Result | What the inspection checked |
|---|---|
| `indexed_count` | The bijection counts strict predecessors over the entire token type. Repeated witnesses give the same count, and `indexRank_le` in both directions reflects equality on the image. |
| `row_count` | The map has the exact domain of `pin_values`, the active subtype plus the occurrences indexed by the emitted tree's edge count. Its composite with the indexed rank is the last field of `row` on those pins. |
| `entry_loss` | Both terminal sets equal the filtered bag. The occurrence subset gives inclusion of the union of images. This justifies both the cardinality bound and subtraction in the exponent of `charge`. |
| `combine_loss` | The length of `numeric` counts each element of the union in `exposed_values` once. The two successful maps reveal the bag resize first and the compression second. The resulting bound and sign are exactly the two inputs used by `projected_mass`. |

The 39 local modules through `URMRankLoss` have 220 axiom queries.
Including `URMClassProjection` gives 40 modules and 224 queries.
All 40 files are unchanged since the repair at `4f1c64c3f`.
No whole-word `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`
was found in these sources. I found no further defect to repair.
Only a fresh build and axiom output can resolve the earlier
`sorryAx` reports.

### Admission on padded positions and child payloads

**PARTIAL. Lean UNVERIFIED.** The code, paper source and reports
through `f40aadad3ecbe7996f2c73cedd682d265fd09362` are on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).

* The [guards](research/reports/2026-11-29-general-urm-treewidth/URMCodeMasked.lean) and
  [rank counters](research/reports/2026-11-29-general-urm-treewidth/URMCodePadded.lean)
  operate on the whole proposal. Enabled positions are in
  bijection with the pins. Only they contribute to a count.
  Each enabled target must agree with its count.
* Both axes of each [child comparison](research/reports/2026-11-29-general-urm-treewidth/URMCodeSides.lean)
  use the first child's enables. The comparison of the old words
  uses the tested child's own mask. The [circuits](research/reports/2026-11-29-general-urm-treewidth/URMCodeGates.lean)
  take the full untagged child payloads and have prices determined
  by dimensions alone. No active list is built for admission.
  The earlier tests over pin lists remain as references.
* For encoded children and arbitrary proposal bits,
  [the acceptance equivalences](research/reports/2026-11-29-general-urm-treewidth/URMCodeAccepted.lean)
  give a unique admitted code on the live words, including when
  inactive padding is nonzero. The rank check excludes out-of-range
  live words. The actual generator fixes blank words to zero.
* [The temporary record](research/reports/2026-11-29-general-urm-treewidth/URMCodeSource.lean)
  contains one payload at insertion or both children at a join.
  A single read supplies the [mask and tests](research/reports/2026-11-29-general-urm-treewidth/URMCodePayload.lean).
  Even for malformed child fields [the cost up to the last filter write](research/reports/2026-11-29-general-urm-treewidth/URMCodeBitCost.lean)
  covers every proposal. The output is no longer than the raw
  stream. The cost statement assigns no matching semantics to
  malformed children.
* [The producer's code lists](research/reports/2026-11-29-general-urm-treewidth/URMCodeAdmission.lean)
  recover the original order and multiplicity. A reached row
  with $m$ occurrences costs $2b+m+(b+3m)d$ bits each way.
  [The allowance](research/reports/2026-11-29-general-urm-treewidth/URMCodeAllowance.lean)
  for child and stream transfers is $4(5b+10bd)+4((7b+1)d+2)$
  per visit. [Both walks](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  use the new gate and transfer bounds with the original seven
  control observations per visit. The solver hypotheses are unchanged.

| Pushed checkpoints | Work |
|---|---|
| `7a5507516` | Initial rank-loss inspection |
| `5be75010e`, `676235992`, `b54099711` | Fixed positions, child comparisons, gate prices and walk bounds |
| `3a9854a8a` | Unique code on the live words and explicit target for the capacity bound |
| `429fa0cfc`, `8e700611b`, `286dfe3e9` | Child payloads, producer integration and transfer bounds |
| `eed32f6a0`, `36431ffe6` | Padded circuit and child-record replays |
| `0e9bdac78`, `b907deb84` | [TeX](preprints/general-urm-treewidth/paper.tex), [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) |
| `ef3f4d41d`, `2f0a1d1b0` | Arbitrary child payload costs, exhaustive one-slot replay and documentation |
| `f40aadad3` | Explicit word projection and rank congruence in the density proof |

### Evidence on xanthe

All 39 Python programs in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed under Python 3.14.4 with `-B`. The first batch passed
programs 1 through 37 and encountered an argument mismatch in
program 38 during an edit. After aligning the calls with the
new child fields, both affected programs passed again on the
final sources. Only shell syntax was checked for the driver.

| Finite replay | Observations |
|---|---|
| [Masked tests](research/reports/2026-11-29-general-urm-treewidth/urm-code-audit.py) | 638 vectors including 462 with nonzero padding. All 66,641 child tests agreed with the oracle, including 58,133 with mismatched masks. The separate 7,936-vector test retained 315 fixed points. |
| Untagged child records | 378 suffix tests, 567 rows and 9,639 bits each way. All 4,160 one-slot payloads and pairs without occurrences gave 6,496 proposals and 12,992 output bits, including 4,088 inputs with out-of-range ranks. |
| 311 groups | 12,447 proposals, 120 passing codes, 38,909,158 admission gates, 38,394 control observations and 281,212 bits each way including 7,401 child bits. |
| [Combined replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) per order | 13 trees, 129 nodes, 2,160 groups. Of 38,541 proposals in 140 insertion and 215 join groups, 424 insertions and 37 joins passed. Compact output matched the independently padded reference bit for bit. |
| Gates per order | 33,935 mask, 10,368,854 advance, 131,967,490 admission and 40,906,753 trial gates total 183,277,032. The tests charged 40,178 disabled targets and 453,368 pairs with a disabled endpoint. All 66,436 trial price checks passed. |
| Transfers and control per order | 355 fetches over 570 child rows. In each direction the 14,426 child bits, 964,659 raw bits and 10,453 filtered bits total 989,538. Control stayed at 117,149 observations. |
| Linked script | All 2,535,957 bits matched the respective references. Array order took 81,978 key comparisons, the older order 81,990. Canonicalization and linking routines are shared. |

The driver lists all 425 local Lean modules exactly once in
dependency order. There are 2,028 distinct axiom queries.
The previous 1,990 names remain, eight new modules add 33
and existing files add five. The whole-word scan described
above was clear across all 425 sources. Static checks included
changed Lean delimiters and query coverage, Python syntax,
whitespace, TeX nesting and relative links.

### Coordinator handoff

**PARTIAL. Lean UNVERIFIED.** No Lean, builds, installs or PDF
rendering ran on xanthe. On bakkie record the exact head and run
one fresh build per worktree with `-M 49152` and trust zero.
Check successful exit, zero `sorryAx` and axiom sets contained
in `propext`, `Classical.choice` and `Quot.sound`, then replay
the kernel checks. Include all four rank-loss declarations,
the new queries, `insertList_eq`, `joinList_eq`, `prepare_bounds`
and both uniform estimates. The [PDF](preprints/general-urm-treewidth/paper.pdf)
still awaits coordinator rebuild. Its inherited SHA-256 is
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

The full bit-time theorem remains written only. The new record
starts with the child fields and dimensions available. Row
location, dimension dispatch, production of the remaining
inputs and constants, free wiring and fan-out, other control,
list and stack operations and physical storage remain outside
the measured bound. The unit per visit remains.

## Successor from 7013066484ab (math-formalize35-197)

**PARTIAL. Lean UNVERIFIED.** The clean checkout on xanthe and
the fetched PR branch both pointed to `7013066484ab7c9b953997498df7e1b17c606ca1`.
The fast-forward made no change.

### Rank-loss inspection before the increment

I compared the [four proofs](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
with the failed version at `0ef35cf60596`, checked their imported
definitions and traced both conclusions into
[`projected_mass`](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean).

* `indexed_count` uses all tokens in the strict lower count.
  On the image of the supplied map, `indexRank_le` in both
  directions recovers the original value. Surjectivity uses
  the very same witness as membership in the index image.
* `row_count` restricts this argument to the active subtype
  and the occurrence block. These are precisely the arguments
  of the composition in `pin_values`.
* `entry_loss` retains the same terminals and takes a subset
  of the original occurrences. The two rewrites of the pin
  count and the subset difference in `charge` give the
  cardinality inequality and its corresponding exponent.
* `combine_loss` takes the length of the sorted union from
  `exposed_values`. It strips the outer resize before extracting
  the successful compression from `emit`, with both terminal
  arguments equal as required by `entry_loss`.

No further source defect was apparent. The 39 local modules
in this import closure are unchanged since `4f1c64c3f`. The
scan found 220 axiom queries and no whole-word `sorry`, `sorryAx`,
`admit`, `native_decide` or `axiom`. All four results still
require compilation and axiom inspection on bakkie.

### Control of the proposal and admission loops

The code, checks, paper and reports through
`989f555264e1eb763421c5299972c5a484f91b50` are on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
These Lean results are **UNVERIFIED**.

* [The writer](research/reports/2026-11-29-general-urm-treewidth/URMCodeWriter.lean)
  checks the carry flag at each phase. The [trace](research/reports/2026-11-29-general-urm-treewidth/URMCodeRaw.lean)
  supplies a decreasing measure used only in the termination proof.
  The earlier generator with an explicit ceiling remains a reference.
* [One fetch](research/reports/2026-11-29-general-urm-treewidth/URMCodePacket.lean)
  feeds [the pin wires](research/reports/2026-11-29-general-urm-treewidth/URMCodeWires.lean)
  and the [conditional copy](research/reports/2026-11-29-general-urm-treewidth/URMCodeFilter.lean).
  The [density test](research/reports/2026-11-29-general-urm-treewidth/URMCodeDensity.lean)
  uses a high zero for the wider count. The
  [child tests](research/reports/2026-11-29-general-urm-treewidth/URMCodeRestriction.lean)
  use a common low zero. The [gate prices](research/reports/2026-11-29-general-urm-treewidth/URMCodeAdmission.lean)
  hold on arbitrary input word vectors. The admission equivalences
  concern encoded proposals.
* [The final reader](research/reports/2026-11-29-general-urm-treewidth/URMCodePassing.lean)
  reconstructs membership at each marker. The
  [range proof](research/reports/2026-11-29-general-urm-treewidth/URMCodeBounded.lean)
  permits direct unsigned interpretation of each live word.
  Its representation at the trial boundary is exactly the fetched
  word. The two readers use neither length nor fuel as input.
  Both prefix theorems preserve arbitrary following bits.
* For $N=(p+1)^p$ proposals and $M$ admissions,
  [the sweep](research/reports/2026-11-29-general-urm-treewidth/URMCodeSweep.lean)
  inspects $N+1$ phase flags, $N+1$ raw markers, $N$ decisions
  and $M+1$ final markers. One observation is a branch on a bit
  already computed or read. The [bound](research/reports/2026-11-29-general-urm-treewidth/URMCodeAllowance.lean)
  of $3N+M+3\le 7N$ covers all three stops, including a single
  empty record with no pins. The previous gate and transfer
  totals are unchanged.
* [The producer](research/reports/2026-11-29-general-urm-treewidth/URMForestProducer.lean)
  accumulates the third counter with multiplicity. [Preparation](research/reports/2026-11-29-general-urm-treewidth/URMForestInput.lean)
  bounds it by seven times the visits. [Both walks](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  include this allowance in `uniform_scans` and the actual count
  in `uniform_metered`. Other groups contribute zero to this
  counter. The [solver](research/reports/2026-11-29-general-urm-treewidth/URMForestSolver.lean)
  keeps its original hypotheses.

| Pushed checkpoint | Work |
|---|---|
| `9f7e1f9fa` | Rank-loss inspection |
| `7c8beab14`, `1ef51850e` | Direct filter replay, control and word tests |
| `931b3960e`, `0efe86afa`, `2cb08a4e6` | Carry writer, filter and typed reader |
| `5adc42c01` | Integration through both walks |
| `de137429b`, `d172b1f74`, `8ed85d99e` | Direct word inputs, zero extension and readback without a remainder |
| `8dbb52b4d`, `989f55526` | [TeX](preprints/general-urm-treewidth/paper.tex), [forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md) |

### Xanthe evidence and bakkie handoff

All 39 Python programs listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually under Python 3.14.4 with `-B`. Both affected
audits also passed after the final wire checks were added.
The driver itself received only a shell syntax check.

| Finite check | Observations |
|---|---|
| [Code generation](research/reports/2026-11-29-general-urm-treewidth/urm-code-audit.py) | 62 mask and width pairs, 2,120 proposals, 360,222 gates. Nine extra final carries at maximum digits. |
| Framing and pin wires | 567 framing cases with 1,323 filter patterns and suffixes. Of 7,936 padded vectors over 81 mask and width pairs, 6,411 had a digit outside the alphabet. The 315 fixed points agreed with the reference. |
| 311 sweeps | 12,447 proposals, 120 passing codes, 38,394 control observations. The streams used 271,841 and 1,970 bits each way. |
| [Combined replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) per order | 13 trees, 129 nodes, 2,160 groups. The 140 insertion and 215 join groups tested 38,541 proposals and admitted 424 insertion and 37 join codes. There were 178 empty passing lists. |
| Control per order | 38,896 phase flags, 38,896 raw markers, 38,541 admission bits and 816 final markers. Total 117,149. The other 1,805 groups contributed zero. |
| Other costs per order | 126,765,525 gates and 975,112 transfers each way. All 66,436 trial price comparisons passed. |
| Linked script | All 2,535,957 linked bits matched each order's own reference, with 81,978 key comparisons in array order and 81,990 in the older order. |

The replay shares canonicalization and linking. The same live-rank
and score-order conventions explained all 520 differences among
2,042 raw rows. These checks supply no Lean evidence.

Static checks found 417 local modules once each in import order,
ending at `URMBestOracle`. All 1,959 earlier axiom query names remain.
Seven new files add 24 names and three existing files add seven,
giving 1,990 distinct queries. The whole-word source scan above
was clear across the dossier. Checks also covered changed Lean
delimiters, Python syntax, whitespace, TeX nesting and local links.

**PARTIAL. Lean UNVERIFIED.** No Lean, builds, installs or PDF
rendering ran on xanthe. The coordinator on bakkie should record
the exact head and run one fresh dossier build per worktree at
`-M 49152`, followed by kernel replay and axiom inspection.
Confirm successful exit, zero `sorryAx` and only subsets of
`propext`, `Classical.choice` and `Quot.sound`. Include the four
rank-loss declarations, all new queries, the changed circuit
statements, `sweep_eq`, `prepare_bounds` and both walk theorems.
The [PDF](preprints/general-urm-treewidth/paper.pdf) awaits
coordinator rebuild. The inherited file remains at SHA-256
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

The full bit-time theorem remains written only. Fixed positions,
free constants, wiring and fan-out remain assumptions. The cost
of implementing lists and stacks, other loops and branches,
routing other fields, constructing local values and the remaining
constant banks, storage and wire access remains open.

## Successor from 2286fedb2bef (math-formalize34-197)

**PARTIAL. Lean UNVERIFIED.** The clean xanthe checkout and the
fetched branch both pointed to `2286fedb2bef8f9208e3328441c7f43d16b97ea9`.
The fast-forward made no change.

### Rank loss checked before the increment

I compared the four reported failures at `0ef35cf60596` with
[URMRankLoss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
and traced the imports and the use in
[projected_mass](research/reports/2026-11-29-general-urm-treewidth/URMClassProjection.lean).
The 39 local sources in this dependency chain, including the target,
are unchanged since the repair at `4f1c64c3f`. The scan found 220
axiom queries, including all five in the target, and no whole-word
`sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`.

* `indexed_count` computes the count on the entire token type.
  The two inequalities from `indexRank_le` prove injectivity on
  the reached values even if the map to tokens omits positions.
* `row_count` uses the active subtype plus all edge names in
  `pin_values`. Inactive slots influence the counts but supply
  no extra values to this image.
* `entry_loss` uses the same terminals on both sides. The surviving
  occurrence image is a subset of the original one, so the difference
  in cardinalities has exactly the direction required by `charge`.
* `combine_loss` uses `exposed_values` for the length, removes
  `resize` from the outer successful map, then passes the inner
  compression witness to `entry_loss`. This supplies both the size
  inequality and sign equality used in `projected_mass`.

No further defect emerged by inspection. All four declarations
still need bakkie compilation and axiom checks.

### Binary counter and the two record streams

The code, finite checks and exposition through
`5dde33259117474b1dc97c7d46b244cce88690af` are pushed to
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
These are **UNVERIFIED** Lean source claims.

* [The register update](research/reports/2026-11-29-general-urm-treewidth/URMCodeWheel.lean)
  counts every position, including blanks and cells with no carry.
  [Suffix cycles](research/reports/2026-11-29-general-urm-treewidth/URMCodeCycle.lean) and the
  [product comparison](research/reports/2026-11-29-general-urm-treewidth/URMCodeTrace.lean)
  identify the sequence of padded arrays through the first carry
  out. The Cartesian product and digit bank remain as references.
* [The counter](research/reports/2026-11-29-general-urm-treewidth/URMCodeClock.lean) takes
  the enable bits and width. For $p$ live pins in $h$ positions,
  $N=(p+1)^p$ rows and $d$ bits per register, the price is
  $5hd+Nh(10d+6)$ gates. The structural ceiling leaves room
  for the stop check, including on an empty layout.
* [The first stream](research/reports/2026-11-29-general-urm-treewidth/URMCodeStream.lean)
  carries every raw proposal. A one introduces a record and a
  zero ends the list. The reader uses the writer's bit count
  as fuel and preserves an arbitrary suffix. The
  [second stream](research/reports/2026-11-29-general-urm-treewidth/URMCodeCompact.lean)
  carries the passing subsequence, restoring membership proofs
  without retesting. If $M$ pass, the [sweep](research/reports/2026-11-29-general-urm-treewidth/URMCodeSweep.lean)
  charges $(N+M)(hd+1)+2$ bits in each direction.
* [Insertions](research/reports/2026-11-29-general-urm-treewidth/URMForestInsertBatch.lean)
  and [joins](research/reports/2026-11-29-general-urm-treewidth/URMForestJoin.lean)
  consume the second readback. The [table traversal](research/reports/2026-11-29-general-urm-treewidth/URMForestAcross.lean)
  sums gates and transfers independently, including each occurrence
  of a repeated row. The [producer](research/reports/2026-11-29-general-urm-treewidth/URMForestProducer.lean)
  adds no code transfers at other groups.
  [Forest.prepare_bounds](research/reports/2026-11-29-general-urm-treewidth/URMForestInput.lean)
  bounds both counters by the visit estimates. The
  [walk results](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  cover the $4((7b+1)d+2)$ per-visit transfer allowance in
  `uniform_scans` and the actual two totals in `uniform_metered`.
  The solver's input and weight hypotheses are unchanged.

The [TeX](preprints/general-urm-treewidth/paper.tex),
[forest report](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
explain the argument. Fixed positions, free constants, wiring
and fan-out remain assumptions. The full bit-time theorem is
still written only. Costs for list control, branching, recursion
bounds, other routing and variable-length transfers, local values,
the remaining constant banks, storage and wire access remain open.

| Checkpoint | Scope |
|---|---|
| `30a96f34d` | First inspection of the four rank-loss findings |
| `adca5fca8`, `bf2965a01` | Register circuits, cycles, product comparison and generator |
| `660ff227b`, `e1d57df5d` | Counter audit, stream proofs and both replay orders |
| `ac8b61cd2`, `ce252e1e0` | Producer integration and the two measured costs on both walks |
| `025511f18`, `067b695fc` | Paper and reports |
| `5dde33259` | Shared register update, strict fuel bound, readback using the write count and one sweep result |

### Xanthe checks and bakkie handoff

All 39 Python programs listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
exited zero when run individually with Python 3.14.4 and `-B`.
The driver itself received a shell syntax check only.

| Finite check | Result |
|---|---|
| [Counter](research/reports/2026-11-29-general-urm-treewidth/urm-code-audit.py) | 62 mask and width combinations, 2,120 rows, 360,222 gates. Nine additional final carries at maximum digits with interleaved blanks. |
| Framing and admission | 567 suffix cases, including zero-width and repeated records. In 311 groups, 12,447 proposals and 120 passing codes used 271,841 raw and 1,970 filtered bits each way. |
| [Combined replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) | Per order, 13 trees, 129 nodes, 2,160 groups. There were 38,541 proposals across 140 insertion and 215 join groups, with 424 insertion and 37 join codes admitted. |
| Transfers per order | 964,659 raw and 10,453 filtered bits each way, totaling 975,112 writes and 975,112 reads. Includes 355 terminators per stream and 178 empty filtered lists. |
| Gates per order | 33,935 for mask counts, 10,368,854 for advances, 75,455,983 for admission and 40,906,753 for trials. Total 126,765,525. The 34,080 reference digit bank gates are excluded. |
| Script comparison | Both normalized scripts agreed with their own references on all 2,535,957 linked bits. The array order used 81,978 key comparisons and the older order 81,990. The replay checked 66,436 trial prices. |

The same rank and score conventions explain the 520 raw differences
among 2,042 emissions. The Python references share canonicalization
and linking. These checks provide no Lean evidence.

Static checks found 410 local modules once each in import order
and 1,959 distinct axiom queries, retaining all 1,928 prior names.
The six new files account for 27 new queries and four existing
files add one each. The whole-word scan above was clear across
all 410 sources. Additional checks covered source delimiters,
Python syntax, whitespace, TeX nesting and relative links.

**PARTIAL. Lean UNVERIFIED.** No Lean, build, install or PDF render
ran on xanthe. On bakkie the coordinator should record the exact
head and run one fresh dossier build in the worktree at `-M 49152`.
Check kernel replay, exit status, zero `sorryAx` and only
`propext`, `Classical.choice` and `Quot.sound` in the reports.
Include the four rank-loss findings, the new queries, the
strengthened `CodeGen.sweep_eq` and downstream solver results.
The driver still ends with `URMBestOracle`.
The [PDF](preprints/general-urm-treewidth/paper.pdf) awaits coordinator
rebuild. The inherited file remains at SHA-256
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

## Successor from 2bcadcf79fca (math-formalize33-197)

**PARTIAL. Lean UNVERIFIED.** The clean xanthe checkout and the
fetched PR branch both pointed to `2bcadcf79fcae649fea699dafa7423633d865e71`.
The fast-forward made no change.

### Rank-loss findings checked first

[URMRankLoss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
still has the four repairs from `4f1c64c3f`. I checked them against
the version at `0ef35cf60596` and the current imported definitions.

* In `indexed_count` the bijection counts all tokens below a reached
  value. The two uses of `indexRank_le` recover equality of the reached
  values even with duplicates and inactive tokens.
* `row_count` specializes the map to active bag pins and every edge
  of the emitted tree. Its image matches `pin_values`.
* In `entry_loss` the retained image lies in the full image. Replacing
  both counts and taking the cardinality of the difference gives
  exactly the exponent in `charge`.
* In `combine_loss` the sorted union in `numeric` has the cardinality
  in `exposed_values`. The two successful maps in `combine` and
  `emit` supply the resize witness and the actual compression in
  that order. This yields both premises used by `projected_mass`.

The recursive source scan found 39 local modules including the target,
with Mathlib as the external import. None contained a whole-word
`sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`. All five
axiom queries remain. I found no additional repair by inspection.
All four findings await a fresh bakkie log with zero `sorryAx`.

### Ordered rank codes and their bit traffic

The code, audits, paper and reports through
`f834db7f53064958f1aab51596a201f443b9c97a` are on the branch of
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
The draft now constructs the insertion and join lists used by the
forest producer. Lean is **UNVERIFIED**.

* [The coordinate map](research/reports/2026-11-29-general-urm-treewidth/URMCodeLayout.lean)
  gives each active pin a unique position. The new pin precedes
  the old occurrences at insertion. Both sides at a join use the
  left activity mask. Blank positions have no digit choice.
* [The product](research/reports/2026-11-29-general-urm-treewidth/URMCodeProduct.lean)
  generates every assignment in strict padded array order.
  With $p$ pins there are $(p+1)^p$ assignments even if all fail.
  The [digit bank and sweep](research/reports/2026-11-29-general-urm-treewidth/URMCodeSweep.lean)
  pay for the final unused tick and test the entire list. The
  reference sorted list appears in the proof of equality.
* [The bit reader](research/reports/2026-11-29-general-urm-treewidth/URMCodeTape.lean)
  takes the proposal count and the layout. The draft recovers
  every proposal from its $h$ padded words and preserves any
  suffix. This charges $hd$ writes and $hd$ reads per proposal.
* [Fixed points](research/reports/2026-11-29-general-urm-treewidth/URMCodeDensity.lean)
  use the count of strictly smaller pins, including multiplicity.
  [Restrictions](research/reports/2026-11-29-general-urm-treewidth/URMCodeRestriction.lean)
  test all ordered pairs against the masked comparison in each
  child. The join also checks activity and coverage at every slot.
  [Admission](research/reports/2026-11-29-general-urm-treewidth/URMCodeAdmission.lean)
  identifies both ordered lists and their exact gate prices.
* [Insertions](research/reports/2026-11-29-general-urm-treewidth/URMForestInsertBatch.lean)
  and [joins](research/reports/2026-11-29-general-urm-treewidth/URMForestJoin.lean)
  consume the generated lists, preserving multiplicity.
  [The allowance](research/reports/2026-11-29-general-urm-treewidth/URMCodeAllowance.lean)
  covers even incompatible groups. The [two walk bounds](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  include the measured trial and admission gates and reserve
  $2(7b+1)d$ proposal transfers per visit. This last term is an
  upper bound, including at visits needing no code. The solver
  hypotheses are unchanged.

The [TeX](preprints/general-urm-treewidth/paper.tex) and
[forest](research/reports/2026-11-29-general-urm-treewidth/README.md) and
[counting](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
reports give the argument and costs. This covers a list algorithm
with fixed pin positions and free circuit wiring and fan-out.
Building the layout, product and filter control, other routing,
local values, the remaining constant banks, variable-length
movement, wire access and storage still need end-to-end bit costs.
The full bit-time argument remains written only.

| Pushed checkpoints | Scope |
|---|---|
| `5260b186d` | Rank-loss reinspection before new work |
| `32c26cc4c`, `6db03c6be` | Ordered product, digit bank and tests |
| `1567738f6`, `0d780247b`, `af3124f7d` | Producer integration, transfer accounting, both walk bounds and proof details |
| `60ab9ab13`, `6a6f9d5de` | Admission and bit-list audits through both script orders |
| `de1ebfa7d`, `550d4617f` | Paper and reports |
| `f834db7f5` | Thirteen-way join fixture, updated counts and digit readback proof |

### Xanthe checks and handoff

All 39 Python programs from [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually under Python 3.14.4 with `-B`. The standalone
code audit passed again after extending its fixtures. Only the
shell syntax of the driver was checked. No Lean runs, builds,
installs or PDF rendering took place on xanthe.

| Finite comparison | Observations |
|---|---|
| [Code generation](research/reports/2026-11-29-general-urm-treewidth/urm-code-audit.py) | 311 groups, 12,447 raw proposals, 120 admitted. 259,083 bits each way. Cases include a zero-width record, all thirteen weak merges of two ordered pairs below a shared label and preservation of an appended suffix. |
| [Combined replay](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) | Per order, 13 trees, 129 nodes and 2,160 groups. The 140 insertion and 215 join groups tested 38,541 proposals. They admitted 424 insertion and 37 join codes. 178 lists were empty. |
| Gates and bits | 34,080 digit gates, 75,455,983 admission gates and 40,906,753 trial gates total 116,396,816. Each run wrote and read 925,763 proposal bits including 40,178 padding words. |
| Order sensitivity | In 96 insertion groups gap order differed from padded array order. The two table passes used 81,990 and 81,978 comparisons respectively. In array order only the reference extensions were sorted. Each run matched its own reference on normalized scripts and all 2,535,957 linked bits. |

As before, the Python conventions for live ranks and stable
score ordering explained all 520 raw differences among 2,042
emissions. Both runs share canonicalization and linking. The
finite checks supply no Lean verification.

The source scan found 404 modules once each in local import order
and 1,928 distinct axiom queries, retaining the previous 1,874.
There are 51 queries in eight new files and three new queries
in `URMForestUniform`. The forbidden-word scan was clear. Static
checks covered Python syntax, whitespace, source delimiters,
TeX environment nesting and relative links.

**PARTIAL. Lean UNVERIFIED.** The coordinator on bakkie should
record the exact head and run the dossier driver once in the
worktree at `-M 49152`, then check kernel replay, exit status,
zero `sorryAx` and only `propext`, `Classical.choice` and
`Quot.sound` in the axiom reports. Include the four rank-loss
queries and the new queries, including `Forest.uniform_scans` and
the downstream solver checks. The separate `URMBestOracle` module
is the last file in the driver.
The [PDF](preprints/general-urm-treewidth/paper.pdf) is pending
coordinator rebuild. The inherited file is unchanged at SHA-256
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

## Successor from b51113b56c7a (math-formalize32-197)

**PARTIAL. Lean UNVERIFIED.** On xanthe the clean worktree and the
fetched head of `research/general-urm-treewidth-ethtight` both matched
`b51113b56c7af7348f00ebc6372689ac8e927896`. Fast-forward was a no-op.

### First inspection of the four rank-loss findings

Compared [URMRankLoss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
against `0ef35cf60596`, the revision of `verify-20261226s/197.log`.
All four source repairs from `4f1c64c3f` are still present.

* `Summary.Bits.indexed_count` maps each reached value to its strict
  lower count over the full token domain. The two directions of
  `indexRank_le` give injectivity on reached values. Every index in
  the target image has a source witness.
* `Output.row_count` applies this bijection to the explicitly typed
  active pin map, then uses `pin_values` to count the union.
* `Output.entry_loss` uses that count twice. Monotonicity of the
  retained image gives the inequality, and `card_sdiff_of_subset`
  turns the charge into the stated power.
* `Summary.Bits.RowJoin.combine_loss` identifies the length via
  `exposed_values`, the sorted union and `List.map`. Unpacking the
  successful maps transports the loss through `resize_loss` at
  `bag_card` and supplies the actual compression to `entry_loss`.

The recursive import scan covered 39 local files including the starting
module. No whole-word `sorry`, `sorryAx`, `admit`, `native_decide` or
`axiom` occurred. All five axiom queries in the file remain. No further
defect was identified by inspection. Clearance of **each** finding
still requires a fresh bakkie `check.sh` exit zero with zero `sorryAx`.

### Compression commands from the scan outputs

The code and manuscript checkpoint is
`9ba23bf9073b9fa3f20e2edde469a85972868a9f`, pushed to
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
The new draft covers compression-command generation for the gate
model. The complete bit-time theorem remains open.

* [The initial frame](research/reports/2026-11-29-general-urm-treewidth/URMForestCompress.lean)
  takes the pass bit and retained mask directly from the scan. Each
  vertex receives the pass bit. Each occurrence needs one AND.
  A rejection therefore clears both masks even if the retained set
  is nonempty.
* [Incidence and degree](research/reports/2026-11-29-general-urm-treewidth/URMForestDegree.lean)
  use both current ports and a masked count below the sentinel.
  The [vertex circuit](research/reports/2026-11-29-general-urm-treewidth/URMForestCandidate.lean)
  selects the least live nonterminal of degree at most two.
  [Encoding a name](research/reports/2026-11-29-general-urm-treewidth/URMForestFirstName.lean)
  includes a separate enable so that vertex zero cannot trigger a
  contraction on an idle round.
* The [shared comparator](research/reports/2026-11-29-general-urm-treewidth/URMForestScore.lean)
  breaks ties in favor of the smaller identifier in the scan and
  the larger identifier in compression. [unbeaten_eq](research/reports/2026-11-29-general-urm-treewidth/URMForestStrongest.lean)
  identifies the unique maximum among the enabled occurrences.
  The [commands](research/reports/2026-11-29-general-urm-treewidth/URMForestCommand.lean)
  feed directly into [the update](research/reports/2026-11-29-general-urm-treewidth/URMForestRound.lean).
* For every $k$, [compressRounds_prefix](research/reports/2026-11-29-general-urm-treewidth/URMForestRounds.lean)
  compares the full frame after $k$ rounds with reference replay,
  and both next enables and words with the log at index $k$, padded
  by disabled zero names. The existing trace length identity makes
  $v$ rounds sufficient. In [wiredCompression](research/reports/2026-11-29-general-urm-treewidth/URMForestReduction.lean)
  the reference result occurs only in proofs. The decoder reads
  the computed masks and all endpoint words.
* [Emission](research/reports/2026-11-29-general-urm-treewidth/URMForestEmit.lean)
  uses those outputs for projection, rank counting and gathering.
  [Slot prices](research/reports/2026-11-29-general-urm-treewidth/URMForestSlots.lean)
  include $r+K_d(v,r)+U_d(v,r)$ for initialization, selection and
  updates on successes and failures alike. The two new polynomial
  bounds in [URMForestUniform](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  propagate the charge through preparation for the initial solve
  and either walk. The solver hypotheses and unit per visit remain.

The [paper source](preprints/general-urm-treewidth/paper.tex) and
[forest](research/reports/2026-11-29-general-urm-treewidth/README.md)
and [counting](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
reports include the new derivation and limits. The gate accounting
assumes supplied words and masks, fixed positions, free constants,
wiring and fan-out. Open costs include generating, testing and
ordering codes, routing inputs, constructing local values and
constant banks, control, variable-length transfers, storage and
wire access. The bit-time argument is still written only.

| Pushed checkpoints | Scope |
|---|---|
| `bd5cdc6b2` | Reinspection before new work |
| `6b537befe`, `8d71909e0`, `d1cce5f97` | Vertex and occurrence choices, score ties and namespace qualification |
| `887b77dee`, `838d6eda6` | Independent command checks and fixed rounds |
| `338a36922`, `fff94da9e` | Initial masks, typed readback, trial and walk integration |
| `0498dd76c` | Frame and command at every prefix |
| `cdeab3033`, `ebab1260a` | TeX and both reports |
| `9ba23bf90` | Uniqueness of the winning bit and factored price formula |

### Xanthe checks and handoff

All 38 Python programs named in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually under Python 3.14.4 with `-B`. The driver itself
received only a shell syntax check. There was no Lean run,
installation, build or PDF rendering on xanthe.

| Finite comparison | Result |
|---|---|
| [Compression](research/reports/2026-11-29-general-urm-treewidth/urm-compression-audit.py) | 401 small and 48 wider inputs. The independent adjacency map agreed on all fields for 1,283 commands and 1,055 idle rounds. Scalar updates agreed on every mask and port, and a separate contraction routine agreed on the live forest. The fixtures include 47 degree-two ties, 26 low-bit choices, 12 repeatedly redirected live ports and an ineligible degree-three vertex zero. |
| [Combined trials](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) | 13 trees, 129 nodes, 2,160 groups and 2,813 scans. The 26 failures all cleared nonempty retained masks. Matching guards discarded 1,673 results. There were 3,457 generated removals and 7,047 idles. The price and allowance comparison covered 66,436 dimension triples. |
| Gate totals | 40,906,753 trial gates. Of these 11,989,791 were for compression, split into 4,145 initial ANDs, 9,588,460 command gates and 2,397,186 update gates. Gathering cost 11,377,032. |

As before, all 520 differing raw rows out of 2,042 matched after
accounting for the Python conventions of live-only ranks and stable
score order (333, 157 and 30 for both). The ordered canonical rows,
decisions, signs, normalized scripts and all 2,535,957 linked bits
agreed. Join generation, canonicalization and linking are shared.

Static checks found all 396 dossier modules once in local import
order. The 1,874 distinct axiom queries include all 1,822 prior
queries, 48 theorems in nine new modules and four additional theorems
in existing modules. No forbidden words appeared in the Lean sources.
An independent symbolic expansion of the twelve price definitions,
the statement of `compressionPrice_formula` and the Python price
gave the same eleven monomials with matching coefficients. Python
parsing, whitespace, relative links, TeX grouping, delimiters and
environment nesting passed static checks.

**Lean UNVERIFIED.** The coordinator should record the tested head
and a fresh bakkie log of `bash check.sh /path/to/math-proofs/lean`
from the dossier, one build in the worktree at `-M 49152`.
Require exit zero, trust zero, kernel replay, zero `sorryAx` and
only `propext`, `Classical.choice` and `Quot.sound` in the axiom
reports. Check the four rank-loss declarations and the downstream
queries through `URMBestOracle`. The [PDF](preprints/general-urm-treewidth/paper.pdf)
awaits a coordinator rebuild. The inherited 44-page file remains at
SHA-256 `115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

## Successor from efd851a89a34 (math-formalize31-197)

**PARTIAL. Lean UNVERIFIED.** The clean xanthe checkout and the
fetched PR branch both pointed to `efd851a89a34a379a463daa2028b48a079e43b6c`.
The fast-forward was a no-op. The coordinator's bakkie run for that
revision was still pending at handoff.

### First inspection

The four findings in `verify-20261226s/197.log` concern `0ef35cf60596`.
I inspected [URMRankLoss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean)
before adding new circuits. All four repairs from `4f1c64c3f` are present.

| Declaration under `URMForestLift.Reduction` | Proof path inspected |
|---|---|
| `Summary.Bits.indexed_count` | `card_bij` maps a reached value to its lower count in the **whole** domain. `indexRank_le` in both directions proves injectivity on the image. A preimage witness supplies surjectivity, including when the restriction has repeated values. |
| `Output.row_count` | The specified `token` map takes only active bag pins and retained occurrences. `indexed_count` followed by `pin_values` identifies their distinct values. |
| `Output.entry_loss` | The second union of values is a subset of the first. `row_count`, `card_le_card` and `card_sdiff_of_subset` give the bound and the exponent of `charge`. |
| `Summary.Bits.RowJoin.combine_loss` | `exposed_values` gives the length of the sorted numeric chain. The two successful option maps expose the resize and the compression. `resize_loss` at `bag_card` and `entry_loss` finish the proof. |

The recursive local import scan from `URMRankLoss` covered 39 files
including that module. It found zero whole-word occurrences of
`sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`. All four
queries and the separate `resize_loss` query remain in place. No
further source repair was indicated. The dependency results of the
new run are still open for all four declarations.

### New draft results

All pushes went to `research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
The last code and audit checkpoint is
`345a80d841f3cda41fb9db42985a474a5319b59f`. No Lean invocation,
installation, build or PDF rendering ran on xanthe.

* [URMForestDelete](research/reports/2026-11-29-general-urm-treewidth/URMForestDelete.lean)
  clears the named vertex and optional occurrence. The occurrence hits
  drive two selectors. [URMForestRedirect](research/reports/2026-11-29-general-urm-treewidth/URMForestRedirect.lean)
  selects the other endpoint and updates every port, even for disabled
  occurrences. [URMForestReplay](research/reports/2026-11-29-general-urm-treewidth/URMForestReplay.lean)
  applies the log in $v$ rounds including idles. The trace length plus
  the final vertex count is the original vertex count.
  [URMForestReadFrame](research/reports/2026-11-29-general-urm-treewidth/URMForestReadFrame.lean)
  reads the masks and endpoints for the rest of the producer.
  This charges **applying** the log. The reference reduction still
  chooses the least eligible vertex and its strongest incidence.
* [URMForestAddress](research/reports/2026-11-29-general-urm-treewidth/URMForestAddress.lean)
  counts enabled predecessors and supplies length words.
  [URMForestGather](research/reports/2026-11-29-general-urm-treewidth/URMForestGather.lean)
  gives a unique hit below the length and a zero suffix.
  [URMForestPorts](research/reports/2026-11-29-general-urm-treewidth/URMForestPorts.lean)
  uses the bag membership bit to choose the block and address.
  [URMForestColumns](research/reports/2026-11-29-general-urm-treewidth/URMForestColumns.lean)
  and [URMForestReadColumns](research/reports/2026-11-29-general-urm-treewidth/URMForestReadColumns.lean)
  cover all four columns, preserving occurrence order and the
  inactive slot ranks. [URMForestGatherEntry](research/reports/2026-11-29-general-urm-treewidth/URMForestGatherEntry.lean)
  takes the varying entry dimensions from the private and occurrence
  counters. Their bounds and the validity of the ports justify the
  typed interpretation.
* [URMForestEmit](research/reports/2026-11-29-general-urm-treewidth/URMForestEmit.lean)
  uses the replay and gathering outputs. Failure runs empty masks,
  idle rounds and the same padded circuits, then discards the entry.
  [URMForestSlots](research/reports/2026-11-29-general-urm-treewidth/URMForestSlots.lean)
  adds $U_d(v,r)+Z_d(v,r)$ to each scan in the forget, edge and
  join groups. For $v$ vertex positions and $r$ occurrences the
  exact formulas are in the
  [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md).
  Both are polynomial in the reached dimensions.
  [Forest.uniform_scans](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  includes them in the existing common bound for the initial solve
  and either walk, with a possibly larger degree. The
  [solver hypotheses](research/reports/2026-11-29-general-urm-treewidth/URMForestSolver.lean)
  on the supplied decomposition, weights and masks are unchanged.

Full bit time remains written only. Generating and testing codes,
supplying the input buses, selecting and encoding compression commands,
constructing local values and constant banks, variable-length control,
storage and wire access still need costs. Constants, wiring and fan-out
are free in the gate model.

| Pushed checkpoints | Scope |
|---|---|
| `3ffc37a71` | First inspection of the four prior findings |
| `c1b34d94e`, `49676fb37`, `3fba7eb00`, `8ff6cc03a` | Stable addresses, endpoint numbering, gathering audit and integration |
| `631ab4480` | Separate all raw differences before canonicalization |
| `3c677a3f0`, `058c34627` | Padded log updates, audit, readback and walk bounds |
| `1d8785eb9`, `a12c2c4dc` | TeX and both reports |
| `555dce740`, `345a80d84` | Explicit port widths and empty masks, manuscript price checks |

### Xanthe evidence and bakkie handoff

All 38 Python audits listed in
[check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually with Python 3.14.4 and `-B`. The combined audit
passed again after adding the dimension sweep. The driver itself
received only a shell syntax check.

| Finite check | Observations |
|---|---|
| [Compression](research/reports/2026-11-29-general-urm-treewidth/urm-compression-audit.py) | 336 small and 48 wider runs. Integer updates agreed on every port and mask, and separate contraction agreed on the live forest. The 1,219 commands and 923 idles included 39 ties at degree two and 12 ports redirected more than once. |
| [Gathering](research/reports/2026-11-29-general-urm-treewidth/urm-gather-audit.py) | 1,110 small mask triples and 36 boundary cases. All fields, lengths and padded suffixes agreed with sorted indexing. The data included 257 rows with parallel occurrences and 1,289 widened ranks. |
| [Combined](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) | 13 trees, 129 nodes, 2,160 groups, 2,813 scans, 26 selected-loss failures and 1,673 unused scans. The 31,314,148 trial gates include 2,397,186 for log updates and 11,377,032 for gathering. The formula and trial allowance checks covered 66,436 triples for $0\le b\le16$. |

All 520 differing raw rows out of 2,042 matched the Python reference
after accounting for its conventions. Recounting on live ranks alone
explained 333, stable score order alone 157 and both together 30.
This comparison kept vertex names, endpoint orientations and flags.
The ordered canonical rows, decisions, signs, normalized scripts and
2,535,957 linked bits agreed. Join generation, canonicalization and
linking are shared. These checks give no Lean verification.

Static checks found 387 dossier modules registered exactly once
in local import order, 1,822 distinct axiom queries including all
1,760 prior queries, and zero forbidden words in Lean sources.
The 62 new queries cover 60 theorems in ten new modules and the two
polynomial bounds. Python syntax, whitespace, relative links and
TeX grouping, math delimiters and environments passed inspection.

**Lean UNVERIFIED.** On bakkie record the tested commit and fresh
log of `bash check.sh /path/to/math-proofs/lean` from the dossier.
Require exit zero, trust zero, kernel replay, zero `sorryAx` and
only `propext`, `Classical.choice` and `Quot.sound` in the axiom
reports. Check all four rank-loss declarations and the downstream
queries through `URMBestOracle`. The updated
[TeX](preprints/general-urm-treewidth/paper.tex) awaits a coordinator
rebuild. The inherited [44-page PDF](preprints/general-urm-treewidth/paper.pdf)
remains at SHA-256
`115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

## Successor from e4c75fa0895d (math-formalize30-197)

**PARTIAL. Lean UNVERIFIED. TeX updated, PDF pending coordinator build.**
The xanthe worktree started clean at
`0ef35cf60596d87063ac8bf818da4522333af919`. Fetch and fast-forward
to the coordinator's PDF commit `e4c75fa0895d78ecdce31cc3f307db06d3d153ec`
preceded all edits. The checkpoints went to
`research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No Lean invocation, installation, build or PDF rendering ran on xanthe.

### First repair

The coordinator reported exit 1 and zero errors at `0ef35cf60596`
in `bakkie:~/projects/math/verify-20261226s/197.log`. The three
`URMSignedRank.Fiber` findings had cleared. Four `sorryAx` lines
remained for `Summary.Bits.indexed_count`, `Output.row_count`,
`Output.entry_loss` and `Summary.Bits.RowJoin.combine_loss` under
`URMForestLift.Reduction`.

The first push `4f1c64c3f` changes only
[URMRankLoss](research/reports/2026-11-29-general-urm-treewidth/URMRankLoss.lean).
The bijection sends a reached rank to the number of strictly
smaller tokens in the entire domain. Witnesses for two reached
values let `indexRank_le` reflect both inequalities, even when
the restriction repeats or skips tokens. The next proofs specify
the pin map, row arguments and bag size equality when passing
from the row through compression and resizing to the join loss.
All four statements and axiom queries are unchanged. The effect
of this repair by inspection on the dependency log is unknown.

### New draft results

* [Projection](research/reports/2026-11-29-general-urm-treewidth/URMForestProjection.lean)
  takes the parity of the distinct exposed values lost between
  the original and compressed masks. The original input includes
  every occurrence, even one rejected by the forest scan.
* [Row counters](research/reports/2026-11-29-general-urm-treewidth/URMForestRankArray.lean)
  count smaller positions with multiplicity. They include all bag
  slots, even inactive ones, and only surviving occurrence names.
  The carry of a strict comparison increments a masked counter
  with one extra bit. [Emission](research/reports/2026-11-29-general-urm-treewidth/URMForestEmit.lean)
  uses the sign bit and the counter outputs for the actual entry.
  [Active insertions](research/reports/2026-11-29-general-urm-treewidth/URMForestInsertBatch.lean)
  run the counter array on every admissible code with all tokens enabled.
* [Matching guards](research/reports/2026-11-29-general-urm-treewidth/URMForestMatching.lean)
  control the edge and forget branches. The [minimum](research/reports/2026-11-29-general-urm-treewidth/URMForestMinimum.lean)
  and selection bits determine the new edge score. The
  [score buses](research/reports/2026-11-29-general-urm-treewidth/URMForestFeed.lean)
  supply the scans and their continuations. The [trial costs](research/reports/2026-11-29-general-urm-treewidth/URMForestTrialCost.lean)
  include both edge decisions, rejected trials and each admissible
  join order.
* [Forest.build_eq](research/reports/2026-11-29-general-urm-treewidth/URMForestProducer.lean)
  compares the ordered script and previous counters to the Lean
  reference. [Forest.read_eq](research/reports/2026-11-29-general-urm-treewidth/URMForestInput.lean)
  covers all input strings. [Forest.scan_solver](research/reports/2026-11-29-general-urm-treewidth/URMForestSolver.lean)
  still assumes a valid named decomposition and introduced edge
  weight magnitudes at most $2^B$. The inverse laws require both
  masks to be subsets of the introduced edges.
* With $b=t+1$, $d=1+\lfloor\log_2(7b+1)\rfloor$, $v$ vertex
  positions and $r$ occurrences, the two new charges are
  $$Q_b(v,r)=(7b+2)\bigl(2((v+r)(2d+3)+1)+3\bigr),\qquad
    J_d(v,r)=(v+r)^2(6d+1+5(d+1)).$$
  [Forest.uniform_scans](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  allows at most $D2^A\Gamma_b$ trial gates once per preparation,
  with the full formula for $\Gamma_b$ in the
  [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md).
  The measured gates, transfers, probes and one unit per candidate
  for the initial solve and either walk retain the bound
  $$(L+B+2)^k 2^{(k+270)b(1+\lfloor\log_2(b+1)\rfloor)}$$
  for a common $k$, where $L$ is the named input length.

The model gives free wires, fan-out, constants and direct access
to named slots. Full bit time remains written only. Generating,
testing and ordering codes, routing inputs and gathering outputs,
compression, endpoint and occurrence renumbering, local values,
constant banks, control, storage and wire access still need costs.

| Pushed checkpoints | Scope |
|---|---|
| `4f1c64c3f` | Address the four rank and loss dependencies first |
| `7698169da`, `5e4c05073` | Projection, guards, score buses and producer costs |
| `609b589fe`, `f61f4fdf0` | Rank fields after compression and at active insertions |
| `b32e27b94` | Combined trial and linked program replay |
| `b1af160c1`, `634c1c1dd` | Paper source and both reports |
| `149082efa` | Explicit counter inputs, insertion target and score dimensions |

### Xanthe evidence and bakkie handoff

All 36 Python audits in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually under Python 3.14.4 with `-B`. The four new
audits also passed together on a final rerun. Only `bash -n` ran
on the driver itself.

| Finite check | Observations |
|---|---|
| [Projection](research/reports/2026-11-29-general-urm-treewidth/urm-projection-audit.py) | 31,183 restricted maps, 3,511 small mask cases and 180 boundary cases. Substituting the sign preserved all 152,043 description bits on 1,140 reached scans. |
| [Matching and scores](research/reports/2026-11-29-general-urm-treewidth/urm-matching-audit.py) | 4 forget cases, 77,920 edge guards and 55,506 score words, including 1,238 ties. The charge was 4,780,558 gates. |
| [Reindexing](research/reports/2026-11-29-general-urm-treewidth/urm-reindex-audit.py) | 9,096 targets and 19,909,915 gates. Four counts used the extra bit. Padding shifted live indices in 226 forget cases and preserved the number of distinct live ranks. |
| [Combined trials](research/reports/2026-11-29-general-urm-treewidth/urm-trial-audit.py) | 13 trees, 129 nodes, 2,160 groups, 424 insertion codes, 800 forgets, 1,976 edge decisions and 37 join orders. The 17,539,930 gates include 1,673 scans unused after matching tests. |

Of 2,042 emitted raw rows, 520 differed from the Python reference.
It numbers live tokens and orders the surviving occurrences by
score. The circuit counts inactive bag slots too and preserves
original identifier order. All ordered canonical rows, decisions,
signs, normalized scripts and 2,535,957 linked program bits agreed.
The checks share join generation, contraction, canonicalization
and linking. They do not establish exact raw equality in Lean.

Static checks found 377 dossier modules registered once in import
order. All 1,702 prior axiom queries remain. Of 58 new queries,
46 match the theorems in the 12 new modules, for 1,760 distinct
queries overall. Whole-word source scans found no `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom` in dossier Lean files.
Python syntax, whitespace, relative links, TeX delimiters and
environment nesting passed. These checks cannot establish kernel
acceptance.

On bakkie record the tested revision and full fresh log from
`bash check.sh /path/to/math-proofs/lean` in the dossier. Inspect
the four `URMRankLoss` results and all downstream output through
`URMBestOracle`. Require exit zero, trust zero, kernel replay,
zero `sorryAx` and only `propext`, `Classical.choice` and `Quot.sound`
as axiom dependencies. The [TeX](preprints/general-urm-treewidth/paper.tex)
awaits a separate coordinator rebuild and inspection. The inherited
[44-page PDF](preprints/general-urm-treewidth/paper.pdf) is unchanged
at SHA-256 `115f02a1ea3886c59dac1066a8755fede05f6426615d5b23ad0c65c1859dec37`.

## Successor from 68b99c662162 (math-formalize29-197)

**PARTIAL. Lean UNVERIFIED. TeX updated, PDF pending coordinator build.**
The worktree on xanthe started clean at
`f101dedcedc209519bb194d0a93761c93007daed`. Fetch and fast-forward
to the coordinator's PDF commit `68b99c66216231f7b488dd8326942859e6d056f7`
preceded the edits. All checkpoints went to
`research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No Lean invocation, build, installation or PDF rendering ran on xanthe.

### First repair

The coordinator reported exit 1 with zero errors in
`bakkie:~/projects/math/verify-20261226r/197.log` on `f101dedcedc2`.
The `weave_mass` report had cleared. Three `sorryAx` lines remained
for `URMSignedRank.Fiber.chain_ext`, `payment_eq` and `chain_mass`.

The first push `42ab7ec33` changes only
[URMPinnedChains](research/reports/2026-11-29-general-urm-treewidth/URMPinnedChains.lean).
The new `readChain_spec` recovers a chain by consuming the heads
indicated by its directions. Reconstruction identifies two chains
with equal restrictions and directions. Under both pin hypotheses
the numeric test and the visible direction test therefore agree.
The sum proof supplies the pin lists to `weave_mass` explicitly and
uses the restriction laws at each position to replace its summand.
The three statements and their axiom queries are unchanged. This
is a repair by inspection. Its effect on the log is unknown.

### New draft results

* [Forest.accepted_iff](research/reports/2026-11-29-general-urm-treewidth/URMForestEarlier.lean)
  uses the stable sort of the actual occurrence identifiers. A
  retained occurrence is characterized by disconnection using all
  strictly earlier occurrences. Thus a [Boolean mask](research/reports/2026-11-29-general-urm-treewidth/URMForestMask.lean)
  can identify even the unselected retained occurrences. The
  [loss test](research/reports/2026-11-29-general-urm-treewidth/URMForestGuard.lean)
  checks that all selected ones survived.
* For $r$ occurrences, $d$ bits per rank and endpoint, and free
  constants, wires and fan-out, the exact charge for this circuit is
  $$P(r,d)=(2r)^2(2d+1)+r\bigl(r(6(d+1)+1)+5r(2r)^2+1\bigr)+4r+1.$$
  This includes all comparisons, the shared matrix of endpoint
  equalities, every layer of every query and the final pass bit.
  On reached trials $r\le6b+1$ and $d=1+\lfloor\log_2(7b+1)\rfloor$,
  where $b=t+1$. [Forest.emitScan_eq](research/reports/2026-11-29-general-urm-treewidth/URMForestEmit.lean)
  passes the retained set to compression while preserving the full
  input to the projection sign. Rejection and signed outputs agree
  with the reference.
* [Forest.build_eq and build_bound](research/reports/2026-11-29-general-urm-treewidth/URMForestProducer.lean)
  preserve ordered rows, the entire script and previous counters.
  Forest gates are counted separately for every forget, both edge
  choices even on a failed guard, and each admissible join code
  including rejections and repeated outputs. The [reader](research/reports/2026-11-29-general-urm-treewidth/URMForestInput.lean)
  preserves `Allocation.run` on all bit strings. [Forest.scan_solver](research/reports/2026-11-29-general-urm-treewidth/URMForestSolver.lean)
  carries over the optimum and size histogram on valid encodings
  with weight magnitudes at most $2^B$ on introduced edges. Both
  masks must be subsets of the introduced edges for the inverse laws.
* [Forest.uniform_scans](research/reports/2026-11-29-general-urm-treewidth/URMForestUniform.lean)
  adds at most $D2^A P(6b+1,d)$ gates for preparation. An initial
  solve and either walk, including measured gates, transfers, probes
  and one unit per candidate visit, retain the bound
  $$(L+B+2)^k2^{(k+270)b(1+\lfloor\log_2(b+1)\rfloor)}$$
  for a possibly larger common $k$. Here $L$ is the named input
  length. The [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
  details the comparison and connectivity costs.

The full bit-time proof remains written only. Costs still open
include trial generation and ordering, remaining guards, preparation
of scan inputs, compression, row renumbering, signs and local values,
constant banks, control, storage and wire access.

| Pushed checkpoints | Scope |
|---|---|
| `42ab7ec33` | Repair the three pinned-chain proofs first |
| `52a519883`, `53642b234` | Stable priorities, connectivity, mask and loss gates |
| `1529aac11`, `ec27357b4` | Numbered trials, ordered groups, script and scan charge |
| `414a166eb` | Named solver and uniform walk bound |
| `1ab45734f` | Numeric chains, masks and producer replay |
| `490429b39` | Explicit empty scan conversion, comparator and slot bounds |
| `05b712f5b`, `093fdc528` | Paper source and both reports |

### Xanthe evidence and bakkie handoff

All 32 Python audits listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually using Python 3.14.4 with `-B` in 285.5 seconds
total. Only `bash -n` ran on the driver itself.

| Finite check | Observations |
|---|---|
| [Numeric pins](research/reports/2026-11-29-general-urm-treewidth/urm-class-audit.py) | 1,600 pairs, 60,640 chains, 11,456 unequal ties, 60,640 hits, 827,968 misses and 17,760 signed sums. Flipping labels on 60,480 nonempty projections preserved directions while breaking equality. |
| [Forest gates](research/reports/2026-11-29-general-urm-treewidth/urm-forest-audit.py) | 14,425 lists through length three on three vertices, including loops, repeated pairs and ties. All masks, 9,963 losses and 31,299,193 gates agreed. Another 120 seeded lists through 19 occurrences used 26,380,456 gates and had 28 losses. |
| Producer replay | 13 trees, 129 nodes, 1,140 reached scans, 12 rejections and 704,464 gates. The ordered tables and all 152,043 temporary description bits agreed. |

The chain tests share the weave generator. The masks were compared
to component merging and the reached scans to the cut implementation.
The producer replay shares normalization, trial generation,
compression and canonicalization. It sorts the retained occurrences
for the Python contraction routine. Some guards short-circuit, so
these counts cover reached scans only.

Static checks found 365 dossier modules registered once in import
order and 1,702 distinct axiom queries. The 18 new modules have 60
theorems and corresponding queries, with one more query for the new
reconstruction proof. Whole-word scans of dossier Lean sources
found no `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`.
Python syntax, whitespace, relative links, TeX delimiters and
environment nesting passed. None establishes kernel acceptance.

On bakkie record the revision and fresh full log from
`bash check.sh /path/to/math-proofs/lean` in the dossier. Inspect
`URMPinnedChains` and all downstream output through the forest
modules and `URMBestOracle`. Require exit zero, trust zero, kernel
replay, no `sorryAx` and only `propext`, `Classical.choice` and
`Quot.sound` as axiom dependencies. Separately rebuild and inspect
the [paper source](preprints/general-urm-treewidth/paper.tex).
The inherited [43-page PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`be8253c6f9d11b84fc894fbff9e140ec3f6277cb444379d5b3f017ce0ef3f648`.

## Successor from e1a0da3fbdac (math-formalize28-197)

**PARTIAL. Lean UNVERIFIED. TeX updated, PDF pending coordinator build.**
The xanthe worktree was clean at
`02ae5092805150728a6bec244621b1409c53c712`. Fetching and
fast-forwarding to the coordinator's PDF-only commit
`e1a0da3fbdaca8f04140aa47c3e303dc95b07c2b` preceded all edits.
The checkpoints went to `research/general-urm-treewidth-ethtight`
on [draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No Lean command, build, install or PDF render ran on xanthe.

### First repair

The coordinator reported exit 1 on `02ae50928051` in
`bakkie:~/projects/math/verify-20261226o/197.log`. The brief also
cites `verify-20261226p/` and `verify-20261226q/`. The previous
reports for `visible_hit`, `fiber_hit` and `RowJoin.join_fiber` were
gone. There were zero reported errors and one `sorryAx` line for
`URMSignedRank.Fiber.weave_mass`.

The first push, `ad287a9a4`, changes only the proof in
[URMClassMerge](research/reports/2026-11-29-general-urm-treewidth/URMClassMerge.lean). It
instantiates `fiber_hit` with both masks, the target and its value.
After aligning the lists with `mark_weave`, it compares the two
summands at each position. Equality of the visible paths gives the
same signed value on both sides. Inequality gives zero on both sides.
The statement, the axiom query and the checks in the driver remain
intact. This is a repair by inspection. The dependency still needs
a fresh check on bakkie.

### New draft results

* [Allocation.translate_bits](research/reports/2026-11-29-general-urm-treewidth/URMAllocationCorrect.lean)
  identifies a top-down translation of a valid nice tree with
  the exact unary slot prefix consumed by the preceding producer.
  The [bank](research/reports/2026-11-29-general-urm-treewidth/URMAllocationBank.lean)
  uses one live bit and one vertex word per slot. A backward scan
  selects the first match or first vacancy. [Live positions](research/reports/2026-11-29-general-urm-treewidth/URMAllocationLookup.lean)
  are exactly the bag image, including when lower indices are free.
  [Updates](research/reports/2026-11-29-general-urm-treewidth/URMAllocationUpdate.lean)
  preserve that property. The two children of a join inherit the
  same array.
* [Allocation.run_eq](research/reports/2026-11-29-general-urm-treewidth/URMAllocationInput.lean)
  uses the five dimensions and a bit list with a [named preorder tree](research/reports/2026-11-29-general-urm-treewidth/URMAllocationReader.lean)
  followed by the existing dense records. There are no external
  slot numbers or bag maps. The result agrees with the slotted
  reader, including the unused suffix. [Allocation.named_solver](research/reports/2026-11-29-general-urm-treewidth/URMAllocationSolver.lean)
  transfers the optimum, histogram and index laws on reference
  encodings. The weight magnitudes must be at most $2^B$ on
  introduced edges. The two additional masks must be subsets of
  these edges for the inverse laws. No malformed-input guarantees
  are claimed.
* [Allocation.named_bounds](research/reports/2026-11-29-general-urm-treewidth/URMAllocationBudget.lean)
  adds the tree reads, allocation gates, unary address probes and
  slotted prefix writes once per walk. The previous bill already
  charges for reading that prefix and the dense records.
* [Growth.uniform_walks](research/reports/2026-11-29-general-urm-treewidth/URMGrowthUniform.lean)
  gives a common polynomial degree $k$ for the measured operations
  of an initial solve and either walk. With $L$ the named bit list
  length, the sum of gates, transfers, probes and candidate visits
  is bounded by
  $$(L+B+2)^k 2^{(k+270)(t+1)(1+\lfloor\log_2(t+2)\rfloor)}.$$
  The [numerical bound](research/reports/2026-11-29-general-urm-treewidth/URMGrowthTotal.lean)
  specializes to the actual walk allowance plus $D2^A$ visits.
  The [length estimate](research/reports/2026-11-29-general-urm-treewidth/URMGrowthInput.lean)
  uses $D+q+m\le L$, including the diagonal pair records.
  The [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
  details the degree rules and the exponent.

A whole candidate visit still costs one unit. The complete
bit-complexity theorem remains open. In particular the bit costs
of generating and ordering trials, branch tests, forest scans and
compression, local sign and value construction, constant banks,
control, storage and wire access are outside this bound.

| Pushed checkpoints | Scope |
|---|---|
| `ad287a9a4` | Repair the labelled merge sum first |
| `0f32c8259`, `78e66f9eb` | Slot search, updates, audit, unary addresses and traversal |
| `bf0a7804d`, `f6a6c6f53` | Named reader, solver, walk accounting and general-width injectivity |
| `9bf528617`, `1b3828b07` | Polynomial factors, input size and shared width exponent |
| `b9e08b7aa` | Labelled tests, numerical checks and namespace qualification |
| `2c6ecd6b2`, `47f00de83` | Paper source and both reports |

### Xanthe evidence and bakkie handoff

All 31 Python programs in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually with Python 3.14.4 and `-B`. The driver itself
was syntax-checked only.

| Finite check | Observations |
|---|---|
| [Labelled chains](research/reports/2026-11-29-general-urm-treewidth/urm-class-audit.py) | 225 mask pairs, 6,185 chains, 2,674 repeated marked paths after their first occurrences. At values $-7,0,11$, 18,555 hits, 103,830 misses and 3,021 sums agreed. |
| [Slot allocation](research/reports/2026-11-29-general-urm-treewidth/urm-allocation-audit.py) | 83 trees at two widths each, 2,188 nodes and 60 fills below a live position. Every appended suffix survived. All 15,184 output bits agreed with the schedule from 14,116 named tree bits. |
| Allocation charges | 319,420 gates and 5,732 probes. The audit also checked the input size inequalities and the expansion and bound of $2A$. |

The two labelled traversals share a merge generator. The slot
replay shares normalization, word order and gate routines with
the producer. Its translation does not see the reference bag maps.

Static checks found 347 dossier Lean files registered once in import
order and 1,641 distinct axiom queries. The ten allocation modules
have 34 new theorems and the six growth modules have 45, each with
a matching query. The whole-word scan of the dossier Lean sources
found no `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`.
Whitespace, Python syntax, relative links, TeX delimiter counts
and environment nesting passed. None of these checks establishes
Lean elaboration, axiom dependencies or kernel acceptance.

On bakkie record the exact revision and fresh full log of
`bash check.sh /path/to/math-proofs/lean` from the dossier. Check
the `URMClassMerge` output for
`URMSignedRank.Fiber.weave_mass`, then continue through
`URMGrowthUniform` and `URMBestOracle`. Require exit zero, trust
zero, kernel replay, no `sorryAx` and only `propext`,
`Classical.choice` and `Quot.sound` as axiom dependencies.
Rebuild and inspect the [TeX](preprints/general-urm-treewidth/paper.tex)
separately. The inherited [42-page PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`a056793402dde5f9019dc4b95c9b01fd4b9258165cd7e86c5c03b0e14f0f5200`.

## Successor from 89307d0c36b4 (math-formalize27-197)

**PARTIAL. Lean UNVERIFIED. TeX updated, PDF pending coordinator build.**
The clean xanthe worktree started at
`ff8527f0657b4ff551895a8ffab850babbdc3560`. After fetching, it
fast-forwarded to the coordinator's PDF-only revision
`89307d0c36b45d2715c57db200c88f6382be85a8` before any edits.
The pushes went to `research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No Lean command, build, installation or PDF render ran on xanthe.

### First repair

The coordinator reported `check_rc=1` on `ff8527f0657b` in
`bakkie:~/projects/math/verify-20261226m/197.log`, with the
`verify-20261226n/` run also cited in the brief. The earlier
`URMNumberedSafe` error and `Edge.full_iff` dependency had cleared.
Three axiom reports contained `sorryAx`.

| Declaration | Treatment in the first push `a46738d1c` |
|---|---|
| `URMSignedRank.Fiber.visible_hit` | Expand one merge step. On a one-sided move, split off the case where the other chain is empty. |
| `URMSignedRank.Fiber.fiber_hit` | Apply the existing collapse and the repaired all-visible lemma. |
| `URMForestLift.Reduction.Summary.Bits.RowJoin.join_fiber` | Retain the application of `fiber_hit` to the branch's sign or zero on rejection. |

In [URMVisibleMerge](research/reports/2026-11-29-general-urm-treewidth/URMVisibleMerge.lean)
the new `advance_hit` compares the first visible step with the
prescribed move. A mismatch gives the zero test on every suffix.
Agreement leaves precisely the suffix test in the induction hypothesis.
All three statements and axiom queries are intact. The latter two
proofs are unchanged. This is a repair by inspection. No passing
Lean log is available for this revision.

### New draft results and scope

* [Producer.schedule_spec](research/reports/2026-11-29-general-urm-treewidth/URMProducerSchedule.lean)
  compares a bottom-up [branch producer](research/reports/2026-11-29-general-urm-treewidth/URMProducerTree.lean)
  with the entire unrestricted script and its ordered keys.
  It generates raw fields and actions together, keeps empty
  groups and uses the left key as the outer index at joins.
  [Representative selection](research/reports/2026-11-29-general-urm-treewidth/URMProducerSelect.lean)
  agrees with the assembler on bits and price. [Key collection](research/reports/2026-11-29-general-urm-treewidth/URMProducerTable.lean)
  drops the child values and preserves their key order.
* [Producer.readProgram and run_spec](research/reports/2026-11-29-general-urm-treewidth/URMProducerInput.lean)
  use five dimensions and a bit list containing a slotted tree and
  dense sockets with two mask bits each. The [counter](research/reports/2026-11-29-general-urm-treewidth/URMProducerTags.lean)
  supplies vertex words, the [triangle](research/reports/2026-11-29-general-urm-treewidth/URMProducerTriangle.lean)
  supplies pair order including loops, and the [dense reader](research/reports/2026-11-29-general-urm-treewidth/URMProducerDense.lean)
  recovers the tagged fields and guard length. On reference
  encodings the reader preserves every suffix, writes and rereads
  the temporary description and recovers the linked program and inputs.
* [Producer.input_solver](research/reports/2026-11-29-general-urm-treewidth/URMProducerSolver.lean)
  transfers the guarded optimum and histogram for a valid nice
  decomposition and weights bounded in magnitude by $2^B$. The
  inverse laws use extra masks contained in the introduced set.
  Malformed strings are outside the specification.
* [Producer.walk_bounds](research/reports/2026-11-29-general-urm-treewidth/URMProducerBudget.lean)
  covers one preparation, one initial solve and one whole walk in
  either direction. Put $q=|V|$, $I=D(2+2b+2v_*)+q^2(s+4)$ and
  $T=D(K_b+d_*+10)2^A$. The additional bound over `linked_bounds`
  is $I+2T+D(Y_b+L_b)2^{2A}+12v_*D+5v_*q$. The two passes charge
  key construction and orientation separately. One $T$ was already
  in `replay_bounds`. The [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
  derives the charges.

The [candidate allowance](research/reports/2026-11-29-general-urm-treewidth/URMProducerCost.lean)
of $D2^A$ is a visit count. The uniform bit-time theorem remains
open. In particular the formal costs still omit slot preparation,
generating and ordering codes, testing local branches, forest scans
and compression, sign and value construction, generating the fixed
candidate and permutation banks, control, storage and wire access.

| Pushed checkpoints | Scope |
|---|---|
| `a46738d1c` | Visible merge repair first |
| `b61773940`, `f3567ac8e` | Representative selection, ordered keys, raw rows and actions |
| `a7b02d523`, `ede7c1d09` | Tree traversal, producer bounds and slotted input reader |
| `362459ea4`, `b98832178` | Vertex counter, pair order, dense reader, complete streams and solver |
| `3b99e4022`, `3ee90a898` | Walk budgets, encoded representative comparison and reader alignment |
| `ac168f6c2`, `0093a0ef0` | Producer replay and signed first-step regression |
| `f76e805a1`, `6860db893` | TeX and both reports |

### Local evidence and coordinator handoff

All 30 Python audits registered in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually under Python 3.14.4 with `-B`. The shell driver
itself was syntax-checked only.

| Finite check | Observations |
|---|---|
| [Singleton tests](research/reports/2026-11-29-general-urm-treewidth/urm-class-audit.py) | 961 mask pairs, 127,241 full merges, 10,271 prescribed paths and 277,317 first-step tests with values $-1,0,1$. |
| [Producer replay](research/reports/2026-11-29-general-urm-treewidth/urm-producer-audit.py) | 13 trees, 129 nodes, 1,944 external bits, 88 pair records and 152,043 temporary bits. All appended suffixes survived. |
| Producer tables | 41,474 candidate allowance, 2,042 raw rows, 906 changed by minimization, 669 empty groups. All ordered tables and 2,535,957 program bits agreed. |
| Comparison gates | 7,339,044 on 81,990 producer probes. The assembler including root lookup used 7,339,603 on 82,003 probes. |

The replay shares the Python tree normalization, trial order, forest
operations, elementary gates and linker. It compares minimization of
decoded raw fields with the slot implementation. The first run
exposed a mismatch in the audit's table comparison order. The
normalizer numbers sibling subtrees in reverse order. The check
now aligns them by left-to-right postorder, retaining exact row order.

Static checks found all 331 dossier Lean files once in the driver
with local imports in order. The 15 producer files have 55 theorems
and matching axiom queries, plus `advance_hit` in the repaired file.
There are 1,562 distinct axiom queries and no whole-word `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom` in these sources.
Whitespace, Python syntax, relative links, TeX delimiters and
environment nesting passed. Static checks do not establish
elaboration, axiom dependencies or kernel acceptance.

On bakkie record the exact revision and full fresh log of
`bash check.sh /path/to/math-proofs/lean` from the dossier. Inspect
`URMVisibleMerge` including all three reported names, then continue
through `URMProducerBudget` and `URMBestOracle`. Require exit zero,
trust zero, kernel replay, zero `sorryAx` and only `propext`,
`Classical.choice` and `Quot.sound` as axiom dependencies. Rebuild
and inspect the [TeX](preprints/general-urm-treewidth/paper.tex)
separately. The inherited [41-page PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`f51e5de34ac7d463a1e3011a81662b6eb0b0650659ebcf07232af8d74d375bd6`.

## Successor from 07178a3ea980 (math-formalize26-197)

**PARTIAL. Lean UNVERIFIED. TeX updated, PDF pending coordinator build.**
The clean xanthe worktree started at
`618441f27a26419a610f1f119afd9eaa0fce5d35`. It fetched the PR branch
and fast-forwarded to the coordinator's PDF-only commit
`07178a3ea9806cf0ac8374f6a0ea8cfb8807b9de` before editing.
The checkpoints went to `research/general-urm-treewidth-ethtight`
on [draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No Lean command, installation, build or PDF render ran on xanthe.

### First repair

The coordinator reported `check_rc=1` at `618441f27a26` in
`bakkie:~/projects/math/verify-20261226k/197.log`. The previous
`Trace.inflate` error had cleared. An unsolved goal at
[URMNumberedSafe.lean](research/reports/2026-11-29-general-urm-treewidth/URMNumberedSafe.lean)
line 118 accompanied one `sorryAx` in the dependency report for
`URMForestLift.Reduction.Summary.Bits.Edge.full_iff`.

The first push `13a170f35` leaves the statement unchanged. In
the exterior score case the only index of type `Fin 1` is zero.
After substitution the semantic side reduces to the rational
score of the new edge. Applying [rational](research/reports/2026-11-29-general-urm-treewidth/URMNumbering.lean)
to the reverse of [score_new](research/reports/2026-11-29-general-urm-treewidth/URMEdge.lean)
gives the required equality. This is a repair by inspection.
The diagnostic and axiom dependency require a fresh check.

### New draft results and scope

* [Linker.assemble_spec](research/reports/2026-11-29-general-urm-treewidth/URMLinkTree.lean)
  identifies the ordered rows and every instruction of the
  binary traversal. It takes [raw payloads and grouped local actions](research/reports/2026-11-29-general-urm-treewidth/URMLinkScript.lean).
  The only actions are fixed values, skips and takes. The traversal
  constructs register numbers, keeps the left table while writing
  the right subtree and links operands at the time of use.
* [Linker.produce_spec](research/reports/2026-11-29-general-urm-treewidth/URMLinkRoot.lean)
  includes the last lookup, the final pin and all counter words.
  The [selector pass](research/reports/2026-11-29-general-urm-treewidth/URMLinkTags.lean)
  uses those words as its register bank. For $r$ records the new
  gate count is $(2r+1)(7\eta+1)+5\eta r$. The
  [stream comparison](research/reports/2026-11-29-general-urm-treewidth/URMLinkStreams.lean)
  recovers the earlier tape, inputs and masks.
  [Linker.linked_solver](research/reports/2026-11-29-general-urm-treewidth/URMLinkTotal.lean)
  transfers the optimum, size histogram and inverse laws with the
  same validity, weight and subset hypotheses.
* [Template.parse_spec](research/reports/2026-11-29-general-urm-treewidth/URMLinkReader.lean)
  consumes a complete description and preserves any suffix.
  [Template.tape_bound](research/reports/2026-11-29-general-urm-treewidth/URMLinkSize.lean)
  includes both levels of grouping at a join, even for empty groups.
  [Template.replay_bounds](research/reports/2026-11-29-general-urm-treewidth/URMLinkReplay.lean)
  counts one read of this description, assembly and one index walk
  with its initial solve. The new charges need only the single
  attempt factor $2^A$. The [counting report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
  derives the bound and explains where prior charges enter.

The reader assumes the reference encoding and supplied dimensions.
The work to generate the raw branch descriptions and remaining fixed
arrays, and the bit costs of control, storage and wire access, remain
open. The complete bit-time theorem is still a written argument.

| Pushed checkpoints | Scope |
|---|---|
| `13a170f35` | Exterior score repair first |
| `26b2b9558`, `5bd3eed97` | Binary counter, address conversion, local writes and first-hit scans |
| `ee6fba083`, `9e4464862` | Tree traversal, root and register bank |
| `da16c537c` | Streams, solver and walk costs |
| `43d42d45e`, `ec42a2539` | Branch reader, size bound and replay through indexing |
| `46d574412`, `408b60796`, `1b5a1abb1` | Paper, both reports and proof review |

### Local evidence and coordinator handoff

All 29 Python audits in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually with Python 3.14.4 and `-B`. The
[new audit](research/reports/2026-11-29-general-urm-treewidth/urm-link-audit.py)
also passed again after adding the branch reader.

| Finite check | Observations |
|---|---|
| Address arithmetic | 45,382 links and 297 increments through 1,024 bits. Equal, future and out-of-width enabled sources were disabled. |
| Branch input | 13 trees, 129 nodes, 152,043 bits and 2,042 actions. The 2,143 child groups included 669 empty groups. All appended suffixes were intact. |
| Register assembly | 1,983 rows, 984 skips, 2,056 products, 59 competitions, 6,211 operands and 2,029 nonlocal reads. All 2,535,957 program bits agreed. |
| Gate counts | 40,276,834 link and counter gates, 7,339,603 comparison gates over 82,003 probes. |
| Inherited checks | 267,020 routing probes, 6,532 index round trips, 450,582 register comparisons and 27,386 raw canonicalization inputs. |

The new replay uses canonical Python keys as payload examples.
It shares normalization, transitions, literal conventions, selector
and gate routines. It checks framing and register arithmetic on
fixtures. It does not validate a raw branch producer.

Shell syntax, import order, whitespace, local links and TeX delimiter
and environment checks passed. All 316 Lean files appear once in
the driver. The 18 new modules have 69 theorems with corresponding
axiom queries. The dossier has 1,506 queries and no whole-word
`sorry`, `sorryAx`, `admit`, `native_decide` or `axiom` in Lean source.
Static checks cannot establish elaboration or kernel acceptance.

On bakkie record the exact revision and complete log of a fresh
`bash check.sh /path/to/math-proofs/lean` from the dossier.
Inspect `Edge.full_iff` first, then continue through `URMLinkReplay`
and `URMBestOracle`. Require exit zero, trust zero, kernel replay,
no placeholders or `sorryAx`, and only `propext`, `Classical.choice`
and `Quot.sound` as dependencies. Rebuild and inspect the
[updated TeX](preprints/general-urm-treewidth/paper.tex)
separately. The inherited 40-page [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`f3626e58d65e438281b52bd374d03eb17177fea198d0344ccc2ffe192cebe5fa`.

## Successor from 89dc2fe545ca (math-formalize25-197)

**PARTIAL. Lean UNVERIFIED. TeX updated, PDF pending coordinator build.**
The clean xanthe worktree started at
`b2334ca7d99a8066c19fc2dd815aaf90d7901f95`. Before editing, it
fetched and fast-forwarded to the coordinator's PDF-only commit
`89dc2fe545ca410f6e42b1f25034fed5d1417872`. The checkpoints below
went to `research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No installation, Lean command, build or PDF render ran on xanthe.

### First repair

The coordinator reported `check_rc=1` for `b2334ca7d99a` in
`bakkie:~/projects/math/verify-20261226j/197.log`. The earlier
`URMTagRun` error was gone. The single application type mismatch at
[URMInflateRun.lean](research/reports/2026-11-29-general-urm-treewidth/URMInflateRun.lean)
50:51 accompanied one `sorryAx` in the axiom report for
`URMForestLift.Reduction.Trace.inflate`.

The first push `cb9892e81` keeps the conclusion and hypotheses.
The equivalence obtained by erasing tags has right side
`reopen g r k (.inr j)`, whereas the next equivalence starts at
`k (.inr j)`. Both active predicates hold for an exterior name.
The additional disjunct in [reopen](research/reports/2026-11-29-general-urm-treewidth/URMExterior.lean)
is thus false. A local lemma simplifies that right side before the
two equivalences are composed. This is a repair by inspection.
Whether the diagnostic and axiom dependency clear is pending.

### New draft results

* [Dense.prepareBits](research/reports/2026-11-29-general-urm-treewidth/URMDensePrepare.lean)
  takes endpoint words in either order, fixed records for all
  unordered pairs including loops, and binary instructions with
  addresses. A carry test orients each introduction. The
  [membership scan](research/reports/2026-11-29-general-urm-treewidth/URMDenseMembership.lean)
  shares its decisions among all fields. The [switches](research/reports/2026-11-29-general-urm-treewidth/URMDenseCompact.lean)
  preserve the order of matching records. [Dense.arrange_spec](research/reports/2026-11-29-general-urm-treewidth/URMDenseLayout.lean)
  identifies the forward codes, missing-edge guard, socket bank
  and two indexing masks with the reference layout.
* [Selector.emit_spec](research/reports/2026-11-29-general-urm-treewidth/URMSelectorStream.lean)
  gives the serializer's whole tape and the gate count from the
  binary operands. [Selector.generate_bound](research/reports/2026-11-29-general-urm-treewidth/URMSelectorCost.lean)
  uses a common register width fixed before the program is assembled.
  The price includes unused selectors, the last pin and empty programs.
* [Dense.encoded_spec](research/reports/2026-11-29-general-urm-treewidth/URMDenseStream.lean)
  recovers both streams. [Dense.solver](research/reports/2026-11-29-general-urm-treewidth/URMDenseSolver.lean)
  applies the guarded solver and index laws. [Dense.prepared_bounds](research/reports/2026-11-29-general-urm-treewidth/URMDensePrepare.lean)
  includes normalization, layout and selector gates in the previous
  [measured sum](research/reports/2026-11-29-general-urm-treewidth/URMDenseTotal.lean)
  for an index walk through all positions. The extra costs preserve
  the doubled exponent. The [signed report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
  gives the formulas and assumptions.

This prices specific gates, tape bits and transfers for prescribed
input shapes. Generating the constant arrays, local transitions,
raw fields and binary operands, as well as control, working storage
and wire access on a sequential bit machine, remain open in Lean.
End-to-end bit complexity is still a written argument.

| Pushed checkpoints | Scope |
|---|---|
| `cb9892e81` | First repair in `Trace.inflate` |
| `8e77afad7`, `c0da56fbd` | Stable compaction, order and membership |
| `e1a80ab32`, `61cff8a31` | Selector expansion, array packing and layout replay |
| `943d8e9f9` | Both streams, solver and measured walk bounds |
| `c8b910162`, `02ad41e12`, `ab32f8a9c` | Endpoint words in either order, total bound and source review |
| `b61aeefb3`, `03e42608c`, `9a5b73492` | Paper, both reports, full address width and extra audit cases |

### Local checks and bakkie handoff

All 28 Python checks listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually with Python 3.14.4 and `-B`. The 27 inherited
checks included 267,020 probes, 6,532 index round trips, 450,582
register comparisons in the sequential replay and 27,386 raw
canonicalization inputs. The [new audit](research/reports/2026-11-29-general-urm-treewidth/urm-layout-audit.py)
also passed again after the orientation and width extensions.

| Finite check | Observations |
|---|---|
| Endpoint comparison | 21,994 cases, exhaustive through seven bits with boundary cases through 256 bits |
| All lists of length at most three on zero through two vertices | 90 lists, 60 with repeated pairs and 45 with a reversed pair. All 22,282,497 dense assignments matched direct sorting, including 10,977,312 guard rejections. |
| Assembly inputs | 13 fixtures, 1,052 layouts, 118,080 orientation gates, 439,200 membership gates and 2,162,708 compaction gates |
| Selector expansion | 3,099 instructions, 6,211 pins, 2,372,067 selector positions. All 2,535,957 tape bits matched. At the common width per tree the logical costs were 216,968 edge gates and 3,632,376,626 register gates. |

The writers share scheduling, literal fields, transition generation
and basic bit operations. Shell syntax, whitespace, local links and
TeX nesting and delimiters passed static checks. The driver lists
all 298 dossier modules once in local import order. The 16 new
modules have 64 theorems with matching axiom queries. Across the
dossier there are 1,437 queries and zero whole-word `sorry`,
`sorryAx`, `admit`, `native_decide` or `axiom` in Lean source.
These counts cannot establish elaboration or kernel acceptance.

On bakkie record the exact revision and full log of a fresh
`bash check.sh /path/to/math-proofs/lean` from the dossier. Inspect
`Trace.inflate` first, then continue through `URMDensePrepare`
and `URMBestOracle`. Require exit zero, trust zero, kernel replay,
zero placeholders or `sorryAx` and dependencies limited to `propext`,
`Classical.choice` and `Quot.sound`. Rebuild and inspect the
[TeX](preprints/general-urm-treewidth/paper.tex) separately. The
inherited 38-page [PDF](preprints/general-urm-treewidth/paper.pdf)
is unchanged at SHA-256
`6a72b6fc3717abbb23d765228b43b1cdc422c994740b4416e4f7f0add940e651`.

## Successor from 99fb4f5e329e (math-formalize24-197)

**PARTIAL. Lean UNVERIFIED, including the tag repair and the pending
predecessor proofs. TeX updated, PDF pending coordinator build.**
The clean xanthe worktree started at
`2da6e106c6c6a038fa595eb3343c3e6d4957f0d2`. Before editing, it
fetched and fast-forwarded to the coordinator's PDF-only commit
`99fb4f5e329e2e2f35fefa28a26f497d958b905d`. All checkpoints went to
`research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No installation, Lean command, build or PDF render ran on xanthe.

### First repair and evidence from the predecessor

The coordinator reported `check_rc=1` for `2da6e106c6c6` in
`bakkie:~/projects/math/verify-20261226i/197.log`. The previous
numbering diagnostic was gone. The single reported error was an
application type mismatch at [URMTagRun.lean](research/reports/2026-11-29-general-urm-treewidth/URMTagRun.lean)
20:59. The axiom reports for `URMForestLift.Reduction.Piece.forgetTag_bij`,
`tag_run` and `untag_run` included `sorryAx`.

The first push `aa7b85c88` separates two subtype operations in
the exterior/exterior case. It projects the equality of images
from the union subtype to the ambient edge type, then applies
`Subtype.ext` to the two names in the exterior subtype. Both
transport theorems use this bijection. Their statements and proofs
are unchanged, as is `URMNumbering`. This is a source repair by
inspection. A new run must check all three dependencies.

### Canonicalization and assembly in the draft source

* [Canon.writeKey_spec](research/reports/2026-11-29-general-urm-treewidth/URMCanonKey.lean)
  takes the two dimensions and a raw payload. It identifies the
  output bits with the encoding of the minimum row defined by
  `canonical`. The [summary reader](research/reports/2026-11-29-general-urm-treewidth/URMCanonRead.lean)
  prices both incidence and live comparison tables. The
  [permutation test](research/reports/2026-11-29-general-urm-treewidth/URMCanonOrbit.lean)
  and [switches](research/reports/2026-11-29-general-urm-treewidth/URMCanonSelect.lean)
  price all candidates including failures. The list of fixed rows
  contains no precomputed canonical answers.
* [Canon.incoming_labels](research/reports/2026-11-29-general-urm-treewidth/URMCanonIncoming.lean)
  recovers the ordered emissions before collection.
  [Canon.runJobs_spec](research/reports/2026-11-29-general-urm-treewidth/URMCanonGather.lean)
  covers the instruction book, stored key strings, references, test
  count and gates. [Canon.frame_spec](research/reports/2026-11-29-general-urm-treewidth/URMCanonStep.lean)
  supplies the operation alignment at each of the five node kinds.
  [Canon.prepare_bits](research/reports/2026-11-29-general-urm-treewidth/URMCanonRoot.lean)
  reconstructs the same prepared machine and comparison count.
* [Canon.combined](research/reports/2026-11-29-general-urm-treewidth/URMCanonTotal.lean)
  adds the cost of constructing every emitted key and the root
  query to the earlier bound. The extra gates fit within
  $(D+1)Y_b 2^{2A}$ with the factor from the
  [signed report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md).
  This is a sum of local gate counts on the reference schedule,
  program bits and specific list transfers. The operation and raw
  field producers are outside the gate count. Uniform generation
  and end-to-end bit time remain open.

| Pushed checkpoints | Scope |
|---|---|
| `aa7b85c88` | First repair in the tag bijection |
| `b5dc3c761`, `530908e88`, `8b1f3e9a9` | Payload reader, orbit tests and selection of the minimum |
| `60eb65a38`, `3d4580417` | Bit-string fold, price per row and Python replay |
| `0def3b72a`, `21868ef1f`, `bb226703a` | Emission order, schedule bound, node alignment and root machine |
| `0630adec7`, `8f9c7216c`, `c992e6c3f` | Source review, paper and both reports |

### Local checks and coordinator handoff

All 27 Python programs listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually with Python 3.14.4 and `-B`. The 26 inherited
checks included 267,020 probes, 6,532 index round trips and 450,582
sequential register comparisons. The
[new replay](research/reports/2026-11-29-general-urm-treewidth/urm-canonical-bits-audit.py)
used bit-parallel evaluation across all raw inputs of each shape
and direct minimization by sorting endpoints, compressing live
ranks and trying the renamings. It shares the previous writer,
bit comparator and basic gates.

| New finite check | Observations |
|---|---|
| Canonical payloads | 14 nonempty shapes and 2 empty layers, 27,386 rows, 1,356 representatives, 26,030 changed rows |
| Gate accounting | 608,355,442 logical permutation trials, 158,223,695,636 logical gates in all, formula matched for every nonempty shape |
| Ordered collection | 1,061 batches, 50,705 comparisons, 3,348,919 comparison gates and 30,501 collisions. All operands, references and stored strings matched. |

Shell syntax, whitespace, local links, TeX delimiters and environment
nesting passed static checks. The driver names all 282 local modules
once after their local imports. The 15 new modules have 53 theorem
declarations with matching axiom queries. The dossier has 1,373
queries and no whole-word `sorry`, `sorryAx`, `admit`,
`native_decide` or `axiom` in its Lean sources. These checks supply
no elaboration, axiom-dependency or kernel evidence.

On bakkie record the exact revision and log of a fresh
`bash check.sh /path/to/math-proofs/lean` in the dossier. Inspect
the three tag results first and continue through `URMCanonRoot`
and `URMBestOracle`. Require exit zero, trust zero, kernel replay,
zero placeholders or `sorryAx` and only `propext`, `Classical.choice`
and `Quot.sound` in dependencies. Rebuild and inspect the
[paper](preprints/general-urm-treewidth/paper.tex) separately. The inherited
tranche-23 PDF remains at SHA-256
`0674b187cc544456893fdbc46764f418f624edbd32f67746fcffdb26058bd1ff`.

## Successor from dc69c8573e95 (math-formalize23-197)

**PARTIAL. Lean UNVERIFIED, including the first repair and all
pending predecessor drafts. TeX updated, PDF pending coordinator
build.** The clean xanthe worktree started at
`aff786699459084c06a55566ad77f91442a70f00`. Before editing it fetched
and fast-forwarded to the PDF-only change
`dc69c8573e95da06d6f702e648a47b7fc9ca408b`. Checkpoints went to
`research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No installation, Lean command, build or PDF render ran on xanthe.

### First repair and predecessor evidence

The coordinator reported `check_rc=1` for `aff786699459` from
`bakkie:~/projects/math/verify-20261226f/197.log`. The slot errors
at 57 and 79 were gone. The single reported error was an application
type mismatch at [URMNumbering.lean](research/reports/2026-11-29-general-urm-treewidth/URMNumbering.lean)
58:17, with one `sorryAx`. This evidence applies only to the predecessor.

The first push `3776d33eb` separates restriction to the live
subtype from renaming. In `Numbering.scan_iff` the inferred run on
`Subtype a` is renamed with the explicit map `f := name` before the
result is checked against the projected functions on `Fin m`.
The statement, assumptions, tie comparison and slot module are
unchanged. This is a source repair by inspection.

### New draft results

* [Sequential.executeList_spec](research/reports/2026-11-29-general-urm-treewidth/URMSequentialProgram.lean)
  tracks every register bit and the unconsumed suffix at every
  instruction boundary. [Sequential.evaluate_spec](research/reports/2026-11-29-general-urm-treewidth/URMSequentialEval.lean)
  adds the final pin, the written answer and exact reads and writes.
  The comparison allows arbitrary program contents of the given
  length and any serialized socket bank.
* [Sequential.maps_spec](research/reports/2026-11-29-general-urm-treewidth/URMSequentialIndex.lean)
  identifies the full indexer and its gate count. It also includes
  one program pass per exclusion probe and a read and write of the
  bank at each conditioning. [Sequential.program_spec](research/reports/2026-11-29-general-urm-treewidth/URMSequentialSolver.lean)
  uses the assembler's list writer and the answer read back from bits.
* [Sequential.checked_program](research/reports/2026-11-29-general-urm-treewidth/URMSequentialChecked.lean)
  uses a prefix of requirement bits for unordered pairs outside the
  introduced edges, including loops. It eliminates the initial
  required-edge hypothesis with a priced check. This version assumes
  the same valid nice tree, weight bound and additional masks on the
  introduced edges. Both index maps visit all sorted positions.
* [KeyBits.key_inj](research/reports/2026-11-29-general-urm-treewidth/URMKeyBitsRow.lean)
  encodes all numbered row fields injectively. The
  [fold](research/reports/2026-11-29-general-urm-treewidth/URMKeyBitsGather.lean)
  charges comparisons on the actual ordered suffix tables. The
  [key budget](research/reports/2026-11-29-general-urm-treewidth/URMKeyBitsBudget.lean)
  includes the root lookup. [KeyBits.combined_bound](research/reports/2026-11-29-general-urm-treewidth/URMKeyBitsTotal.lean)
  gives a polynomial times the squared attempt bound plus the
  initial prefix allowance. The [signed report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
  distinguishes the measured gates, program bits and list transfers.
  This leaves end-to-end bit complexity open.

| Pushed checkpoints | Scope |
|---|---|
| `3776d33eb` | First repair in the numbering proof |
| `c3375e614`, `c15bc3ead` | Bit readers, operand scans, serialized stack, suffix invariant and access counters |
| `c8542f52e`, `553934437` | Conditioned walks, program correctness and transfer scaling |
| `4ec24e276`, `c5d077527`, `3a4fbcc4a` | Sequential replay, nonedge prefix and exhaustive prefix checks |
| `fed19bbfb`, `cc42fb878`, `7bc1eeb0a`, `5e76e6120` | Row encoding, comparator, insertion and root costs, audit and combined bound |
| `64a106047`, `0f2c173b9`, `5c098710d` | Paper source, proof and dependency review, both reports |

### Local checks and coordinator handoff

All 26 Python programs listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
passed individually under Python 3.14.4 with `-B`. The previous 24
include the 267,020 probe and 6,532 round-trip replay. The following
two new checks reuse the Python compiler and slot transitions.

| Audit | Observations |
|---|---|
| [Sequential](research/reports/2026-11-29-general-urm-treewidth/urm-sequential-audit.py) | 450,582 intermediate cells, 1,052 outputs, 110 uncached round trips with 594 conditioned calls. The measured counts matched the formulas. The assembled runs charged 11,052,072,904 logical reads and 16,240,858 writes counting each batched query separately. |
| Additional sequential cases | 450 arbitrary tapes, 16,200 intermediate cells, 3,600 answers. The 1,586 prefix tests used 10,608 bit reads with 1,560 rejections, including 1,458 with a required loop. |
| [Key bits](research/reports/2026-11-29-general-urm-treewidth/urm-key-bits-audit.py) | 17,826 raw row round trips. On 129 nodes, 81,990 insertion and 13 root tests, 35,857 unequal lengths and 7,339,603 comparison gates. |

Shell syntax, whitespace, local links and TeX delimiter and environment
checks passed. The driver lists all 267 local modules once after their
local imports. The 19 new modules have 68 theorem declarations with
matching axiom queries. The dossier has 1,320 queries and no whole-word
`sorry`, `sorryAx`, `admit`, `native_decide` or `axiom` in Lean source.
These observations give no elaboration or kernel evidence.

On bakkie record the exact new head and fresh log of
`bash check.sh /path/to/math-proofs/lean` from the dossier. Check
`Numbering.scan_iff` first, then all downstream imports through
`URMKeyBitsTotal` and `URMBestOracle`. Require exit zero, trust zero,
kernel replay, zero `sorryAx` or placeholders and only `propext`,
`Classical.choice` and `Quot.sound` in dependencies. Rebuild and inspect
the [paper](preprints/general-urm-treewidth/paper.tex) separately.
The inherited tranche-22 PDF still has SHA-256
`77af64fce1f9845daff84f32b357e20d16d93131985b93878ed4c5736c57e9e5`.

## Successor from ef0e1db2d4c5 (math-formalize22-197)

**PARTIAL. Lean UNVERIFIED, including the two repairs below and all
pending predecessor proofs. TeX updated, PDF pending coordinator build.**
The clean xanthe worktree started at `e2383db91aed4d4dafca18d292a8a8c9cd2f75fe`.
After fetching the PR branch it fast-forwarded to the PDF-only commit
`ef0e1db2d4c5cc9e077465768ee62319fe4d5bf2` before edits. Checkpoints
went to `research/general-urm-treewidth-ethtight` on
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No installation, Lean command, build or PDF render ran on xanthe.

### First push and the failed predecessor check

The coordinator reported `check_rc=1` for `e2383db91aed`. The existing
`bakkie:~/projects/math/verify-20261226e/197.log` has 233 axiom
dependency headings. Both `Output.row_read` and `Output.emit_iff`
report only standard dependencies. The two errors and two occurrences
of `sorryAx` are in [URMSlots](research/reports/2026-11-29-general-urm-treewidth/URMSlots.lean).

* At 57:8, `scanSlots_proper` tried to rewrite a nonmembership
  hypothesis with `terminals_mem`. The log shows the underlying
  bag filter in the hypothesis. The repair supplies the actual
  terminals to `runAll_proper` and splits on the activity bit.
  Coverage proves the false case. In the true case a direct
  application of `terminals_mem` contradicts nonmembership.
* At 79:42, `combine_proper` synthesized `Nat.decidableForallFin`
  for compatibility where the filter used
  `Fintype.decidableForallFintype`. The new
  [joinCells_spec](research/reports/2026-11-29-general-urm-treewidth/URMJoinCells.lean)
  extracts the conjunction with the original abstract instances.
  [RowJoin.order_spec](research/reports/2026-11-29-general-urm-treewidth/URMRowJoin.lean)
  specializes it to numbered rows. The slot proof and downstream
  join proofs use that interface. No changes to `URMOutput` or
  additional hypotheses on the two failing results were needed.

### Direct assembly in the draft source

The earlier program witness came from an existential construction.
[Assembly.build_spec](research/reports/2026-11-29-general-urm-treewidth/URMAssemblyTree.lean)
compares each actual table of references with the ordered expression
network for all input ports. It also identifies the compiler's own
key comparison count with that of the unrestricted schedule.
[Assembly.generate_spec](research/reports/2026-11-29-general-urm-treewidth/URMAssemblyTape.lean)
uses the returned program bits for the optimum, size counts and
both index maps under the earlier hypotheses.
[Assembly.checked_spec](research/reports/2026-11-29-general-urm-treewidth/URMAssemblyOrder.lean)
supplies the edge order, rejects required nonedges and visits every
position once for indexing. It assumes a valid nice tree, the weight
bound and additional masks contained in the introduced edges.

[Assembly.stream_eq](research/reports/2026-11-29-general-urm-treewidth/URMAssemblyStream.lean)
compares a list writer using forward edge comparisons with the
binary tape. With $W=S^2C$ from the paper and $D$ nodes, the
[cost draft](research/reports/2026-11-29-general-urm-treewidth/URMAssemblyCost.lean)
bounds instructions by $3DW$ and collection tests by $DWS$.
The sum of those tests, program bits and gates for either index map
is bounded by $2^{2(2J+H)}$ times the explicit polynomial in the
[signed report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md).
These are separate units. The full bit-time implementation remains
written only.

| Pushed checkpoints | Scope |
|---|---|
| `e492c1927`, `f17ec1ae6` | Both reported slot diagnostics first, then remaining join projections |
| `a3ebf815c`, `d5100f52b`, `e604cec13` | Register references, postorder assembly, collection and concrete tape |
| `f555f056f`, `3106e89f5`, `ddc04117c`, `7050413de` | First replay, default order, requirement test, serialization and cost bound |
| `bd718f807`, `6c64c26c0`, `d789f8618` | Source review, sorted replay, paper and both reports |

### Xanthe checks and handoff

* All 24 Python checks listed in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
  passed individually under Python 3.14.4 with `-B`. The original
  index replay again passed 267,020 probes and 6,532 round trips.
  The [new audit](research/reports/2026-11-29-general-urm-treewidth/urm-assembly-audit.py)
  also passed after adding forward selector comparisons, sorted
  inputs and required nonedges. Its 13 trees included 129 nodes,
  2,042 jobs, 81,990 key comparisons and 3,099 instructions.
  The tapes contained 2,535,957 bits including 2,372,067 selector
  positions, summed once per tree. The rescheduled programs agreed
  with the Boolean DAG on 450,582 intermediate cells and 1,052
  outputs. Literal enumeration agreed on all 1,052 sorted queries,
  including 304 feasible results. The guard rejected 2,070 nonedge
  requirements, 594 on otherwise feasible inputs. These comparisons
  share the Python transitions. They supply no Lean build evidence.
* Shell syntax, whitespace, local links and TeX delimiter and
  environment checks passed. All 248 local Lean modules occur once
  after their local imports. The 12 new modules have 49 theorem
  declarations with matching axiom queries. The dossier has 1,252
  queries and no whole-word `sorry`, `sorryAx`, `admit`,
  `native_decide` or `axiom` in the Lean source.
* On bakkie, record the exact new head and full log of a fresh
  `bash check.sh /path/to/math-proofs/lean` from the dossier.
  Check `scanSlots_proper` and `combine_proper` first, then the
  remaining imports through `URMAssemblyCost` and `URMBestOracle`.
  Require exit zero, trust zero, kernel replay, zero placeholders
  or `sorryAx`, and only `propext`, `Classical.choice` and
  `Quot.sound` in axiom dependencies.
* Rebuild and inspect the [paper](preprints/general-urm-treewidth/paper.tex)
  on the coordinator side. The inherited PDF remains at SHA-256
  `06e4507e5f1bacad654526beb0492bcc31a57b7350128e9f06f941ad22929c5b`.

## Successor from 50c2f988a740 (math-formalize21-197)

**PARTIAL. Lean UNVERIFIED, including the repair and pending tranches
11–20. TeX updated, PDF pending coordinator build.** The clean xanthe
worktree and `research/general-urm-treewidth-ethtight` started at
`50c2f988a740d7ee35e3743860126a5211ce3c0f`. Changes went to
[draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No Lean invocation, installation, build or PDF render ran on xanthe.

### Repair before the extension

The coordinator reported `check_rc=1`. I inspected the existing
`bakkie:~/projects/math/verify-20261226d/197.log`. It recorded
194 axiom dependency lines, two containing `sorryAx`. The unsolved
goal at [URMOutput.lean](research/reports/2026-11-29-general-urm-treewidth/URMOutput.lean)
135:76 followed two instance errors.

* At 60:5 `Output.row_read` required `LinearOrder (Row …)`. The
  enclosing [vertex decoder](research/reports/2026-11-29-general-urm-treewidth/URMVertexLift.lean)
  takes an ordered vertex. The statement now explicitly applies
  [Summary.Bits.decode](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean)
  to the numbered row. This also applies to both children in
  [Graph.join_incidence](research/reports/2026-11-29-general-urm-treewidth/URMIncJoin.lean).
* At 137:24 the `transition_ok` rewrite in `Output.emit_iff` required
  `DecidablePred a✝`. The remaining goal in the log still contained
  the transition. The call now supplies `fun i => i ∈ H` before
  instance synthesis, the two containment proofs, selector and rank.
  Both Boolean implications remain explicit. No theorem assumption
  was added.

The first push addressed these two diagnostics. Before extending
the solver, a follow-up named the section proofs and local arguments
and a source review qualified the other uses of `Program.restore`,
`URMChoice.extend` and `URMSignedRank.Fiber.project` that shared
names with enclosing declarations. These are source changes.
Resolution of both errors and removal of both axiom dependencies
require fresh bakkie evidence.

### New statements pending verification

* [Routing.evalBits_value](research/reports/2026-11-29-general-urm-treewidth/URMRoutingTape.lean)
  compares a flat program string and edge input string with the
  register evaluator. A full-cell switch costs three binary gates
  per bit. Every instruction selects both operands, computes both
  arithmetic results, reads a skip bit and selects the output.
  The [exact gate formula](research/reports/2026-11-29-general-urm-treewidth/URMRoutingCost.lean)
  holds on arbitrary strings of the given dimensions.
* [Routing.routed_histogram](research/reports/2026-11-29-general-urm-treewidth/URMRoutingSolver.lean)
  chooses one program before the masks or weights, given a valid nice
  decomposition, a numbering of its $m$ introduced edges and a bound
  $2^B$ on their weight magnitudes. Requirements must lie in the graph.
  With $G_*,s,k$ as in the fixed program, put $P=10s+11k^2+1$,
  $A'=21s+13k+1$ and $c=1+s+k$. With $r\le G_*$
  instructions there are $m(2+s)$ input bits and
  $U(r)=r^2+2r+(2r+1)(c+m)$ program bits. The price including the
  final read is $F(r)=r(P+A'+1)+3c(r^2+(3m+2)r+m)$ gates.
* [Routing.routed_indices](research/reports/2026-11-29-general-urm-treewidth/URMRoutingIndex.lean)
  includes both inverse laws and the gate cost of the initial solve,
  one [conditioned count](research/reports/2026-11-29-general-urm-treewidth/URMRoutingCount.lean)
  per decision, mask switches and index arithmetic. For $d=m+1$ a
  probe costs $C(r)=2m+F(r)+12s+2+6d^2+d$. For $\ell$ fixed edge
  positions the two prices are $F(r)+\ell(C(r)+6m+ad)$, where
  $a=9$ for unranking and $a=6$ for ranking. The initial result
  must be feasible. Extra requirements use introduced edges and
  the list covers the remaining allowed positions. Repetitions are
  permitted. The [signed report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
  gives the model and boundaries.

These are gate counts with free constants, wires and fan-out.
The existence argument for the tape starts with the earlier
program construction. **Uniform assembly and end-to-end bit time
remain written only.** The proofs do not price parsing the graph,
rejecting required nonedges, generating branches, canonical keys
and wiring, or implementing the resulting circuits on a tape machine.

| Pushed checkpoints | Change |
|---|---|
| `9577c2448`, `49a6eee1e`, `50aa871c6`, `1c8b42512` | Reported failures and related name resolution |
| `28925bc21`, `33344d88b`, `7cbf92b21` | Pin selection, binary layouts, evaluator, histogram and routing replay |
| `d3a8aa4cb`, `e21bee24f`, `37ef677cf` | Scalar queries, both index maps, inverse laws and replay |
| `37a11b11d`, `91d39b06d`, `82214789e` | TeX, source review and both reports |

### Xanthe checks and coordinator handoff

* All 23 audits in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
  passed individually with Python 3.14.4 and `-B`. The inherited
  static replay again checked 13,008 tables and 680 round trips.
  The [binary replay](research/reports/2026-11-29-general-urm-treewidth/urm-routing-audit.py)
  compared all 438,678 intermediate cells including 238,108 disabled
  cells and all 924 outputs across twelve trees at $B=7$. It also
  checked 511 selector patterns. Program lengths sum to 2,521,512
  bits and the gate counts to 203,396,244, once per tree.
* The [index replay](research/reports/2026-11-29-general-urm-treewidth/urm-routing-index-audit.py)
  matched literal enumeration on the 924 initial queries and
  tested 208,332 additional mask and size combinations from the
  264 feasible results. With 58,688 decisions across 6,532 round
  trips there were 267,020 probes, including 199,438 infeasible
  and 3,225 lower-optimum results. The audit caches routed answers
  and counts each logical use at full gate price. The replays share
  the Python structure and arithmetic routines.
* Shell syntax, `git diff --check 50c2f988a740`, local links and
  TeX delimiter and environment nesting passed. All 236 local Lean
  modules occur once after their imports. The 17 new modules have
  53 theorems and matching axiom queries, giving 1,198 queries in
  the dossier. No whole-word `sorry`, `sorryAx`, `admit`,
  `native_decide` or `axiom` occurs in the Lean sources.
* On bakkie, run a fresh `bash check.sh /path/to/math-proofs/lean`
  in the dossier and keep the full log with the exact commit.
  Inspect `Output.row_read` and `Output.emit_iff` first. Continue
  through `URMRoutingIndex` and `URMBestOracle`. Require exit zero,
  trust zero, kernel replay, zero placeholders or `sorryAx` and
  only `propext`, `Classical.choice` and `Quot.sound` dependencies.
  Source counts establish none of these build results.
* Rebuild and inspect the [TeX](preprints/general-urm-treewidth/paper.tex)
  on the coordinator side. The inherited PDF is unchanged at SHA-256
  `0dc4ba3df7210dbbca85f3db678005f050daf5ee14bb141b6c91e50b1c0b74ab`.

## Successor from ee8637cad332 (math-formalize20-197)

**PARTIAL. Lean UNVERIFIED, including tranches 11–19. Updated
TeX, PDF pending coordinator build.** The clean xanthe worktree
started at `65d2a9a7476fcfc620fe68dc3baa6a5e36b8f3ee` and
fast-forwarded to the coordinator's PDF-only commit
`ee8637cad332b447070314ed6b35e16ba890a99a` before edits. The
checkpoints went to `research/general-urm-treewidth-ethtight`
on [draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No Lean command, build, installation or PDF render ran on xanthe.

### Bakkie failure and first push

The coordinator reported `check_rc=1` at `65d2a9a7476f` in
`bakkie:~/projects/math/verify-20261226c/197.log`. The failure
was unsolved goals at [URMOutput.lean](research/reports/2026-11-29-general-urm-treewidth/URMOutput.lean)
line 137, column 76, with `sorryAx` reported for
`URMForestLift.Reduction.Output.row_read` and `Output.emit_iff`.

First push `b1b425d27` replaces the last simplification of
`emit_iff` with the actual quantified test of the scan and both
implications of the Boolean complement identity. It factors
[read_indexRank](research/reports/2026-11-29-general-urm-treewidth/URMRows.lean)
out of the row existence argument, using the supplied rank
function for both the indexing and the comparison proof.
`row_read` and [Introduce.read_activate](research/reports/2026-11-29-general-urm-treewidth/URMIntroduce.lean)
instantiate that lemma. No hypothesis was added to either
reported statement. Resolution of the compiler error and the
axiom dependencies is **UNVERIFIED**.

### Fixed programs for repeated queries

* [Static.network_eval](research/reports/2026-11-29-general-urm-treewidth/URMStaticPlan.lean)
  compares all continuations of the masked solver with one tree of
  expressions prepared before the masks and weights arrive.
  [Static.network_aligned](research/reports/2026-11-29-general-urm-treewidth/URMStaticShape.lean)
  compares the ordered keys and lengths with the unrestricted run.
  Only this latter comparison preserves the exact order. Disabled
  rows can change where a live key ends up after collection.
* [Static.fixed_histogram](research/reports/2026-11-29-general-urm-treewidth/URMStaticCost.lean)
  gives feasibility, maximum weight and every size count with one
  construction for a valid supplied nice decomposition and a weight
  bound $2^B$. Required edges must belong to the graph. With $D$
  nodes, $m$ introduced edges, $k=(m+1)^2$, $s=\lfloor\log_2 m\rfloor+2+B$
  (log term zero at $m=0$), and $J,H$ as in the paper, the budget is
  $G_*=D2^{2J+H}(22k^2+13k+41s+4)$ binary gates. Local residues
  are constants. A presence bit separates infeasibility from a
  zero residue. Child outputs can be used repeatedly.
* [Static.lower](research/reports/2026-11-29-general-urm-treewidth/URMStaticCode.lean)
  turns the construction proof into existence of indexed code.
  With $j$ earlier results, a register operand is a `Fin j`.
  [Static.answer_spec](research/reports/2026-11-29-general-urm-treewidth/URMStaticScan.lean)
  compares sequential reads with direct addressing. For $r$
  instructions there are at most $r^2$ register-cell visits
  including the final fetch.
* [Static.machine_exists and machine_indices](research/reports/2026-11-29-general-urm-treewidth/URMStaticSolver.lean)
  bound $r$ by $G_*$ and compare decoded answers with `packed`.
  A single program supplies all masked calls for both index maps
  under the earlier feasibility and coverage hypotheses. The
  [signed report](research/reports/2026-11-29-general-urm-treewidth/SIGNED-COUNTING.md)
  details the construction and finite checks. **End-to-end bit
  time remains written only.** The bounds exclude uniform program
  assembly, generating the local branch and key lists, input and
  address encoding, nonedge checks and index postprocessing.

| Pushed checkpoints | Change |
|---|---|
| `b1b425d27` | Repair the reported output proofs before the new increment |
| `39252a8fe`, `a6a6619c9`, `ff2a440ab` | Presence gates, terms, continuation comparison and score range |
| `b61eb2d0a`, `2583b7389` | Construction with sharing, unrestricted sizes and gate bound |
| `aefab7a71`, `cb55d56d8` | Indexed code, sequential scans and conditioned calls |
| `2b54693e2`, `df504d848` | Stack and index replay, paper source |
| `1252bff4c`, `167e27cd9` | Source review and both dossier reports |

### Local checks and handoff

* All 21 Python audits registered in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh)
  passed individually under Python 3.14.4 with `-B`. The extended
  [static audit](research/reports/2026-11-29-general-urm-treewidth/urm-static-audit.py)
  generated 12 fixed circuits, 7,615,248 gates and 3,006 block
  instructions. Across 924 queries, all 13,008 node tables agreed
  by live key, including 48 live zero residues. Literal enumeration
  agreed on 1,038 fields at 264 feasible roots and 660 absent
  answers. The integer stack replay agreed at every output and
  made 36,926,374 cell visits. Cached answers gave 680 index round
  trips. The implementations share the slot and branch routines.
* Shell syntax, `git diff --check ee8637cad332`, local Markdown
  links and TeX delimiter and environment nesting passed. All
  219 dossier Lean modules occur once in local import order.
  There are 1,145 axiom queries including 83 for the 83 theorems
  in the twelve new modules and one new query in `URMRows`.
  No whole-word `sorry`, `sorryAx`, `admit`, `native_decide` or
  `axiom` was found in the Lean sources. These are source checks.
* On bakkie run a fresh `bash check.sh /path/to/math-proofs/lean`
  from the dossier. Retain the full log with the exact revision.
  Inspect `read_indexRank`, `Output.row_read`, `Output.emit_iff`
  and `Introduce.read_activate` first. Complete all pending chains
  through `URMStaticSolver`. Require exit zero, trust zero,
  kernel replay, zero placeholders and no axiom dependencies
  outside `propext`, `Classical.choice` and `Quot.sound`.
* The coordinator's 31-page PDF was current at the fast-forward.
  Its SHA-256 is
  `0dc4ba3df7210dbbca85f3db678005f050daf5ee14bb141b6c91e50b1c0b74ab`.
  It is unchanged here. Rebuild and inspect the new TeX on the
  coordinator side.

## Successor from 5b6bd7644064 (math-formalize19-197)

**PARTIAL. Lean UNVERIFIED for tranches 11–19. TeX updated.
PDF pending coordinator build.** The clean xanthe worktree and
`research/general-urm-treewidth-ethtight` both started at
`5b6bd76440645f754876a9e6339df527c7aee51f`. All checkpoints were
pushed to [draft PR #197](https://github.com/derekblair/math-proofs/pull/197).
No Lean, build, installation or PDF render ran on xanthe.

### Repair first

The coordinator reported `check_rc=1` for the starting head in
`bakkie:~/projects/math/verify-20261226/197.log`. At
[URMGraphPaths.lean](research/reports/2026-11-29-general-urm-treewidth/URMGraphPaths.lean) line 80 the rewrite
of a whole relation failed, and `Graph.bypass_iff` depended on
`sorryAx`. The first push, `3367b1048`, removed this rewrite.
After substituting the selected score it transports each path
using `Relation.ReflTransGen.mono` with the two implications of
`step_iff`. The call follows the repository's
[ReachAt.mono](lean/MathProofs/URMTreewidth/Certificate.lean).
The source repair is complete by inspection. Compilation and
removal of the reported axiom dependency remain **UNVERIFIED**.

### New statements awaiting verification

* [Graph.bundle_iff_linked](research/reports/2026-11-29-general-urm-treewidth/URMIncMembership.lean)
  compares membership of a given uncollected bundle with existence
  of a named derivation for some masked matching and one assignment
  of rational ranks. The root must be valid and the required edges
  must belong to the graph. Fix linear orders on vertices and
  unordered pairs. [Graph.bundle_incidence](research/reports/2026-11-29-general-urm-treewidth/URMIncProgram.lean)
  also gives the forced membership, signed weight, degree and rank
  certificate. [Graph.certificate_iff_linked](research/reports/2026-11-29-general-urm-treewidth/URMIncFollow.lean)
  gives both directions with a matching and ranks fixed in advance.
* [Named](research/reports/2026-11-29-general-urm-treewidth/URMIncRebase.lean) includes a safe original source,
  its trace, private and occurrence bijections, and one scale for
  both kinds of pins. [Lineage](research/reports/2026-11-29-general-urm-treewidth/URMIncLineage.lean) links the
  supports at all nodes and retains the scan decisions. Changes of
  scale move earlier witnesses as well as visible pins. No child
  maps are assumed at the root. This gives existence for the chosen
  derivation. Equal bundle values may have multiple derivations and
  independent greedy ties can still change incidence.
* [Circuit.scheduled_value_gates](research/reports/2026-11-29-general-urm-treewidth/URMRadixScoreValue.lean)
  prices the bind and collection calls, allowing a further residue
  multiplier per emission. With $m$ introduced edges, $k=(m+1)^2$
  and $s=\lfloor\log_2 m\rfloor+2+B$ (logarithm term zero at
  $m=0$), the bound is $D2^{2J+H}(33k^2+7k+35s)$. The score
  comparisons generate both tie flags. A product costs $10s+11k^2$
  gates and a competition $15s+7k$. This replaces the residue-only
  subtotal for those calls.
* [Circuit.scheduled_value_result](research/reports/2026-11-29-general-urm-treewidth/URMRadixScoreTable.lean)
  compares decoded lookup with `Radix.packed`. Local rows are loaded
  in binary. Child values remain on wires through both join binds
  and ordered collection. [Circuit.wire_histogram](research/reports/2026-11-29-general-urm-treewidth/URMRadixScoreFields.lean)
  gives absence, the optimum and each count from a fixed block of
  $m+1$ output wires on a valid root with graph-edge requirements
  and weight magnitudes at most $2^B$. **End-to-end bit time remains
  written only.** Branch generation, input encoding, key operations,
  control, addressing and lookup cost are outside the value gate
  count. Construction of a nice decomposition and random-bit
  generation also remain outside these statements.

| Pushed checkpoints | Change |
|---|---|
| `3367b1048` | Repair the reported path rewrite before new work |
| `300e3d322`, `431b406fe`, `7fa99d04a` | Biased scores, value costs, isolated terminals, forget and rescaling |
| `21c6d37e6`, `9aab7b5f6`, `074c2d04d` | Linked supports, vertex cases, edges and joins |
| `2f3639cab` | Ordered wire tables and score audit |
| `bc8543575`, `f399939e2`, `5e2584bd1` | Global construction, recovery of terminal tests and prescribed certificates |
| `f84803265`, `81e8ab7d7` | Named replay and source review |
| `5944cec90`, `da38194f5`, `52cfbcc14`, `ed24bf4cd` | Paper, reverse membership, output fields, expanded audit and reports |

### Xanthe evidence

* All 20 Python programs in [check.sh](research/reports/2026-11-29-general-urm-treewidth/check.sh) passed in
  individual runs with Python 3.14.4 and `-B`. The 18 inherited
  audits include the 155,416 local incidence readbacks and 9,612
  modular table comparisons described below.
* [urm-lineage-audit.py](research/reports/2026-11-29-general-urm-treewidth/urm-lineage-audit.py) covered 165
  inputs and 852 matchings. It built witnesses for 43,673 guided
  histories and restricted successful orders in another 26,719
  readbacks. The 70,392 readbacks included 3,054 at joins, 18,682
  restored occurrences, 196 opened segments, 196 extra parallel
  occurrences and 178 changes of surviving names. In 506 restrictions
  the full order differed from the constructed order while the row
  and original support and maps agreed. There were 207 rejected
  orders and 1,337 certificates. The latter covered all 1,205 root
  histories. Existence agreed with literal uniqueness. Both passes
  share Python branch, rank and named-path routines.
* [urm-score-audit.py](research/reports/2026-11-29-general-urm-treewidth/urm-score-audit.py) checked 87,764
  ordered pairs, including all pairs at widths one through eight
  and 384 larger cases through 256 bits. It checked 65,530 sums in
  range. On 11 inputs, 44 runs compared 396 tables with 3,150 rows
  by key against both modular and signed polynomial arithmetic.
  The 3,232 products and 83 competitions used 10,576,963 gates,
  including 53 ties and ten zero tie results. There were 51 join
  emissions. Literal enumeration matched 89 output fields across
  35 feasible roots and nine absent results. The table comparisons
  share Python slot and branch generation.
* `bash -n` on the driver and `git diff --check 5b6bd7644064`
  passed. Each of 207 local Lean modules appears once after its
  imports. The 18 new files contain 80 theorems with axiom queries
  and one further query on `Named.rebase`, giving 1,061 queries
  overall. No whole-word `sorry`, `sorryAx`, `admit`, `native_decide`
  or `axiom` occurs in the dossier's Lean files. This does not
  establish successful elaboration or an axiom result.
* Local links in the reports and this handoff, TeX delimiters and
  environment nesting passed static checks. The inherited PDF is
  unchanged at SHA-256
  `a31cc94f873c9cdd839c86498f89487b8e381267ff891b21c910939dbb1bdce7`.

### Bakkie handoff

Run a fresh `bash check.sh /path/to/math-proofs/lean` from the
dossier on bakkie at the pushed revision and retain the full log
with its commit ID. First check `Graph.bypass_iff` and its axiom
output. Complete tranches 11–19, including the entire `URMInc` and
`URMRadix` chains. Require exit zero, no placeholders, `--trust=0`
and kernel replay, and inspect all axiom outputs for only `propext`,
`Classical.choice` and `Quot.sound`. Rebuild and inspect the paper
PDF on the coordinator side. The Python and source checks provide
no successful Lean build log.

## Successor from f6247de597ce (math-formalize18-197)

**PARTIAL. Lean UNVERIFIED, including pending tranches 11–17.
TeX updated. PDF pending coordinator build.** The clean xanthe
worktree started at `f6247de597ce085ac4ec52b747ee157eb6b5067e`.
The PR branch had advanced by the coordinator's PDF-only commit
`ea3aa6f4d02575f6ef0741ef19657485fe544ec3`. This work fast-forwarded
to it before editing. Its title supplies no Lean verification log.
No install, Lean invocation, build or PDF render ran on xanthe.
All checkpoints went to `research/general-urm-treewidth-ethtight`
on draft PR #197.

### What the new drafts say

* [Graph.join_incidence](research/reports/2026-11-29-general-urm-treewidth/URMIncJoin.lean)
  and [Graph.edge_incidence](research/reports/2026-11-29-general-urm-treewidth/URMIncEdge.lean)
  give the original retained edge predicate and both bijections
  to the emitted canonical row. The lift copies every exposed bit
  into the old forest, retaining the contracted occurrences. At
  a join this applies to both children. A fresh active edge keeps
  the actual scan bit. The comparison uses blocked threshold
  colorings, rigidity of reduced forests and transport of incidence
  and scores through packing, resizing and canonicalization.
  It assumes valid local instructions, safe child sources and
  maps, slot injection, discrete readiness on the left or sole
  child, score alignment, active endpoints in the edge case and
  acceptance. It does not construct maps for every node of a
  schedule. Independent greedy ties can change terminal adjacency.
* [Radix.histogram](research/reports/2026-11-29-general-urm-treewidth/URMRadixSolve.lean)
  specializes the evaluator to a residue of $(m+1)^2$ bits with
  $m$ introduced edges, keeping the maximum signed weight even
  at zero residue. The root digit formula uses the draft labelled
  histogram result. [Radix.indices](research/reports/2026-11-29-general-urm-treewidth/URMRadixIndex.lean)
  gives the conditioned bijection and both inverse laws for a
  supplied valid nice decomposition, graph-edge requirements, a
  feasible initial result and a covering list. [Radix.temporary](research/reports/2026-11-29-general-urm-treewidth/URMRadixStorage.lean)
  covers exact scores and residues in emissions and suffix tables.
* [Radix.batch](research/reports/2026-11-29-general-urm-treewidth/URMRadixWork.lean)
  combines visits, cut and key enumeration, collection, value calls
  and lookup into $qD2^{2J+H+T+4}$ local units with the exponents
  in the paper. [Circuit.scheduled_gates](research/reports/2026-11-29-general-urm-treewidth/URMRadixGates.lean)
  charges at most $D2^{2J+H}(33k^2+7k)$ binary gates per call for
  residue arithmetic before lookup, $k=(m+1)^2$. The two
  comparison flags are inputs. Wires, constants and fan-out are
  free. End-to-end bit time on a supplied decomposition is **written
  only**. No machine refinement, pricing of all predicate and score
  operations, or memory simulation in Lean is claimed.

| Pushed checkpoints | Change |
|---|---|
| `3f1d5a68a`, `4c1898312`, `941e8499b` | Stable observed sets, trace replay and rigidity |
| `f73ca216f`, `90e127370`, `ac19d413b` | Packing and canonical maps, fixed lifts, graph-level join and edge comparison |
| `3acaedf3e` | Named-path and incidence replay |
| `355779556`, `ee358ba3d`, `17ca6b930` | Ring maps, fields, conditioned indices and residue replay |
| `80d9309ee`, `312cafa88`, `e0cbd046e` | Combined work bound, source review and temporary storage |
| `fe9e33ad9`, `bfb9e0b09` | Paper and dossier for the two comparisons |
| `c8cc745ad`, `a408230a9`, `b67a10cd3` | Counted gates, arithmetic budget, finite checks and exposition |
| `36109f482` | Recursive carry and explicit support rewrites |

### Xanthe evidence

* `bash -n check.sh` and `git diff --check f6247de597ce` passed.
  The driver names each of 189 local Lean files once after its
  local imports. The 24 new modules have 112 theorem declarations
  with corresponding `#print axioms` lines in order. One additional
  theorem and query in `URMCutRename` bring the total to 980 queries.
  The dossier has zero whole-word occurrences of `sorry`, `sorryAx`,
  `admit`, `native_decide` or `axiom` in Lean source. These checks
  establish neither elaboration nor the actual axiom sets.
* All 18 Python audits passed with Python 3.14.4 and `-B`.
  The 15 predecessor programs include the 33,174 labelled positions,
  660 histogram checks and 2,866 index round trips described below.
* [urm-incidence-audit.py](research/reports/2026-11-29-general-urm-treewidth/urm-incidence-audit.py)
  checked 163 inputs, 2,394 nodes and 158,597 local matching and
  rank assignments. Of these, 1,936 failed before the scan and
  1,245 failed at the scan. All **155,416 accepted readbacks**
  matched, including 1,518 at joins. There were 270,620 bridge
  and spanning tests, 251,439 mapped occurrences, 4,107 rows
  with private vertices (841 with at least two), 7,229 restored
  occurrences, 29 opened segments, 113 extra parallel occurrences
  and 67 changes of surviving names. It shares the schedule, rank
  assignments, safety check and numbered transitions. The comparison
  prunes the full original forest and walks paths independently,
  uses the least original tied minimum and carries the recovered
  maps forward to the next numbered scan.
* [urm-radix-audit.py](research/reports/2026-11-29-general-urm-treewidth/urm-radix-audit.py)
  used 163 inputs with signed magnitudes up to $2^{111}$. The
  masked arithmetic matched 9,612 signed node tables with 200,747
  rows, including 18 zero residues. Of 10,390 solves 1,681 were
  infeasible. Literal families agreed on 493 feasible initial
  histograms and 2,294 index round trips including queries with
  426 lower optima. Across the solves there were 3,362,801
  emissions, 200,305 reductions of negative or oversized values,
  28,376 ties and 4,378 zero tie results. The signed and modular
  passes share Python branch and slot routines.
* [urm-gate-audit.py](research/reports/2026-11-29-general-urm-treewidth/urm-gate-audit.py)
  counted individual gates on all 21,845 ordered pairs of equal
  widths zero through seven and 392 wider pairs through 256 bits.
  All 44,474 carry checks, 22,237 low products and 66,711 masked
  competitions agreed with integer arithmetic and the stated costs.
* Local report links, TeX braces, math delimiters and environment
  nesting passed static checks. The unchanged inherited PDF has
  SHA-256 `a31cc94f873c9cdd839c86498f89487b8e381267ff891b21c910939dbb1bdce7`.

### Bakkie handoff

At the pushed revision on bakkie, run a fresh build from the dossier
with `bash check.sh /path/to/math-proofs/lean` and retain the full log.
Check the pending tranches and repairs, including `URMRescale`,
`URMTransition`, `URMForget`, `URMCutEdge` and the `URMLevel` chain.
Include `URMCutRename`, all `URMInc` modules and all `URMRadix` modules.
Check `--trust=0`, kernel replay and every reported axiom set against
`propext`, `Classical.choice` and `Quot.sound` only. Rebuild and inspect
the PDF on the coordinator side. No successful Lean build is claimed.

## Successor from 476e7b30d24e (math-formalize17-197)

**PARTIAL. Lean UNVERIFIED.** This applies to all new proofs and
pending predecessor drafts and repairs. The xanthe worktree was
clean on entry. Local and remote heads agreed at
`476e7b30d24e33523a38711c9fa624d5a92792f4`. The following checkpoints
were pushed to `research/general-urm-treewidth-ethtight` on draft
PR #197. No installation, Lean command, build or PDF render ran on
xanthe. The TeX is current and the PDF awaits a coordinator build.

### New draft claims

Start at [URMLevelSolver](research/reports/2026-11-29-general-urm-treewidth/URMLevelSolver.lean)
and [URMLevelIndex](research/reports/2026-11-29-general-urm-treewidth/URMLevelIndex.lean).
The namespace for the readout is `URMForestLift.Reduction.Summary.Bits.Program`.
The argument takes a valid supplied nice decomposition and assumes
the original required edges are in the graph.

* `labelled_root` keeps the positions of the forced list for a graph
  matching at any objective. Its dense labels permute `Graph.cells`,
  preserve each profile length and realize the corresponding row.
  `exact_levels` specializes to the zero objective for **every**
  graph matching, including successes.
* `numbered_census` and `numbered_balance` give the two earlier
  comparison predicates. `solve_histogram` has no census or balance
  assumption. It treats infeasibility, optimum weight and coefficients
  by size among all optima. Zero weights give the masked histogram
  for the whole family.
* `tableCount_card` uses a score bounding the original feasible
  weights. Each additional query intersects the masks, returning
  zero on missing required edges, infeasibility or a lower optimum.
  `table_indices` takes that bound from a present original result.
  It specializes the exclusion-first bijection and inverse laws to
  the numbered solver, optionally at one size. The polynomial
  definition is noncomputable. No bit cost is asserted.

| Checkpoints | Source |
|---|---|
| `215bda765`, `c08b8b54a` | Sorted rational images, projection of visibility bits, placement and recovery of a full word of left, right and joint steps |
| `b1b46e14c` | Separation by labelled comparisons on the original ground and coverage of global certificates, composed on lists |
| `30c85a5d7` | Identification of the code by visible directions, pointwise agreement from sets of decoded pins, permutation of the position loops and `Rep.edge_values` for both active and inactive edges |
| `ec4483f75`, `97becc107` | Singleton placement, patching on the shared bag, unary projections and the [guided induction](research/reports/2026-11-29-general-urm-treewidth/URMLevelProgram.lean) |
| `9b797f5ac`, `544b49579` | Dense endpoint labels, unsigned and signed comparisons, histogram, conditioned counts and indices |
| `0a0227f54`, `388ffaeb0`, `87a8d80f4` | Static review edits including explicit dependent arguments, visibility cases, normalized realization and mask algebra |
| `50549cbff`, `d2b02542c` | Python labelled replay and table queries |
| `90be737d8`, `e43c6741d` | Paper TeX and both dossier reports |

### Checks on xanthe

* `bash -n check.sh` and `git diff --check 476e7b30d24e` passed.
  Static source checks found all 165 dossier Lean modules exactly
  once in local import order. The 16 new modules have 97 theorems
  with matching `#print axioms` queries by name and order. One new
  theorem and query in `URMCutEdge` bring the total to 867 queries.
  The dossier Lean files have zero whole-word occurrences of `sorry`,
  `sorryAx`, `admit`, `native_decide` or `axiom`. These are text
  checks. Actual axiom sets, kernel acceptance and even elaboration
  remain unverified.
* All 15 Python audit programs passed individually with Python
  3.14.4 and `-B`. The 14 predecessor programs included 5,254 slot
  tables, 82,018 accepted parent cells, 84,549 profile positions,
  46,430 original forest certificates, 57,264 gluings and 67,004
  rank assignments.
* [urm-level-audit.py](research/reports/2026-11-29-general-urm-treewidth/urm-level-audit.py)
  enumerated every subgraph of three small bag patterns and five
  other inputs, including an empty graph and five disjoint edges.
  For 855 fixed matchings on 165 inputs it compared **33,174
  labelled positions** across 14,167 pieces with direct enumeration
  on the prescribed active ground. Restriction recovered 14,378
  paths and the two child orders. Tied steps included 683 hidden on
  both sides and eight visible on exactly one side. The lists had
  999 repeats of an output profile within the same input and branch.
  There were 2,224 root orders and 27 rejected matchings.
* All 660 masked zero-weight and signed optimum histogram checks
  passed. The index pass made 5,068 additional table probes including
  181 lower optima. It separately rejected 660 nonedge requirements.
  All 1,433 all-size and 1,433 size-restricted round trips agreed
  with the sorted lists. Tests share normalization, profile branch
  order, numerical replay, safety and evaluation routines. They
  provide finite evidence for the Python model only.
* A separate direct enumeration of all six triangle tie orders
  gave three labelled terminal trees, with one perfect matching
  after adding the three pendant partners. This rules out incidence
  agreement for arbitrary fresh greedy choices. It does not concern
  two compressions of one fixed lifted forest.
* TeX braces, math delimiters and environment nesting passed static
  checks. Local links in the three reports resolved. The unchanged
  PDF has SHA-256
  `52c0573b2bc9e0f2174aa566973552d0c306d1762bfeb0d5bf49a18217e3dea3`.

### Coordinator handoff on bakkie

At the pushed revision run a fresh `bash check.sh /path/to/math-proofs/lean`
from the dossier and preserve the log. Check the pending predecessor
repairs in `URMRescale`, `URMTransition` and `URMForget`. Include the
strengthened `URMCutEdge` and the entire `URMLevel` sequence through
`URMLevelIndex`. Inspect trust-zero results, run the kernel replay
and check actual axiom reports for subsets of `propext`,
`Classical.choice` and `Quot.sound` only. Render and inspect the
paper PDF on the coordinator side. No successful build of this head
or of the pending predecessor repairs is claimed here.

## Successor from 71480caddb53 (math-formalize16-197)

**PARTIAL. Lean UNVERIFIED, including all pending predecessor drafts
and repairs. PDF pending coordinator build.** The worktree was clean
on entry and local and remote heads agreed at
`71480caddb533d7655557966011f03c9fca48709`. The checkpoints below
were pushed to `research/general-urm-treewidth-ethtight` on draft
PR #197. No Lean command, build, installation or PDF render ran on
xanthe.

### New draft claims

For a supplied valid nice decomposition, with required edges in the
graph, `Program.solve_optimal` derives infeasibility or an attained
maximum signed integer weight. It works for any commutative coefficient
ring and any parameter. It has no census premise. The coefficient
component is still conditional. This is a source-level claim awaiting
elaboration and replay.

| Checkpoints | Draft result |
|---|---|
| `116a0c262`, `b330c41e2` | `Cut.free_iff` tests every difference vector on a tied score class by Boolean cuts. `Glue.free` tests simultaneous extension of terminal colorings. `substitute` preserves the safety verdict and output terminal paths under replacement of safe inputs. |
| `3a2303cdc`, `6c0f2e5a4` | Apply the criterion on original subtrees and numbered blocks. `canonical_scale` and `scan_shows` decode the active bag, full surviving value set of the actual trace and terminal connectivity after packing, resize and canonicalization. |
| `45f901937`, `aab46f69e`, `7836231aa` | `Cut.Rep` compares a numbered row with a safe full piece. Rational embeddings rescale hidden ranks, and values outside the active ground can be reassigned. Forget restricts the boundary. Join patches the two witnesses on their common bag. Active insertion glues a singleton with the matching guard. |
| `748de7106`, `1209188eb` | `guided_realized` constructs a realization for every guided member. `forced_pass` gives a successful original certificate for the forced matching. `history_certificate`, `witnessed` and `solve_attained` remove the earlier census assumption from soundness. `solve_of_balance` retains only the signed identity for histograms. |
| `164514927`, `ea4253f7a`, `3c865c6f0`, `3e938117a` | The converse uses fixed ranks. `intro_code` and `join_code` realize the prescribed values. Matching, coverage and separation supply the guards. `Cut.follow` constructs a guided position from a successful rank certificate. |
| `268f73f38`, `8505fca56` | `forced_nonempty_iff`, `attainable_iff` and `solve_optimal` compare support before any signed sum. `exact_of_rejected` proves the empty census for every rejected matching. `census_of_successes` restricts the outstanding hypothesis to successful admissible matchings. Source review made argument types and decoding explicit. |
| `b063f18c7`, `e558f1324` | Both inductions now carry `Rep.origin`. `Rep.pin_lift` recovers the whole live weak order on representatives from the original active vertices. `Rep.recompress` compares terminal tests after any independent greedy choice and recompression on the original names. |
| `4bd6aa2c0`, `5c0ef17c8` | Boolean cut, gluing, pin and numeric replay audits. |
| `f358b78f5`, `3d216bbee`, `2d07a3571` | Paper TeX and both dossier reports, including the proof of the terminal criterion and the remaining distinction between existence and multiplicity. |

Names are relative to `URMForestLift.Reduction`, with `Program` under
`Summary.Bits`. Start at [URMCutOptimum](research/reports/2026-11-29-general-urm-treewidth/URMCutOptimum.lean)
for the actual readout and [URMCutSource](research/reports/2026-11-29-general-urm-treewidth/URMCutSource.lean)
for the comparison with original compressions. The latter uses an
order on original edge names to construct a source. The optimization
proof does not require that additional order.

### Checks on xanthe

* `bash -n check.sh` and `git diff --check 71480caddb53` passed.
  Static checks found all 149 dossier Lean modules exactly once in
  local import order. The 23 new modules have 105 theorem declarations
  and matching `#print axioms` queries by name and order. There are
  769 queries in all. Zero whole-word occurrences of `sorry`,
  `sorryAx`, `admit`, `native_decide` or `axiom` were found in
  the dossier Lean sources. These checks do not determine actual
  axiom dependencies or even whether the files elaborate.
* All 14 Python programs in the driver passed individually with
  Python 3.14.4 and `-B`. Earlier checks included 5,254 slot tables,
  81,485 histories, 82,018 accepted parent cells, 84,549 profile
  positions and 46,430 original forest certificates. In 130 successful
  recompressions the surviving occurrence names changed.
* [urm-cut-audit.py](research/reports/2026-11-29-general-urm-treewidth/urm-cut-audit.py)
  enumerated vertex colorings and tied difference vectors on 1,036
  scored pieces, including a loop, parallel occurrences and isolated
  slots. It used ranks 2 and 7 with independent flags, at most three
  terminals and one private vertex per input. Across 57,264 gluings
  of safe pieces the terminal test agreed with selected occurrence
  deletion on both full and reduced unions. Of 34,389 rejections,
  25,127 had a repeated selected score. This is a co-occurrence
  count. The audit checked 23,591 successful readbacks of pieces and
  unions with padding, including 5,089 distinct value losses summed
  over scans. It shares the slot audit's scan and canonicalization.
* A second pass in that program used the existing normalization,
  slot assignment, matching and rank enumeration and numeric replay.
  It checked all subgraphs of two four-vertex bag patterns plus two
  larger examples. All 67,004 rank assignments agreed with deletion,
  including 2,835 rejections. For 64,169 successes it compared the
  decoded row to threshold components on the full active graph,
  counting 102,732 connected terminal pairs. Every decoded rank had
  an original active preimage. There were 82 distinct values absent
  from the active bag, summed over cells.
* Static checks paired TeX braces, math delimiters and environments.
  All 152 local links in the three Markdown reports resolved. The
  unchanged PDF has SHA-256
  `52c0573b2bc9e0f2174aa566973552d0c306d1762bfeb0d5bf49a18217e3dea3`.

### Coordinator handoff on bakkie

From the dossier at the pushed revision, run a fresh
`bash check.sh /path/to/math-proofs/lean` and preserve the build log.
Check the earlier failure at `URMRescale.lean:12:45` and the
`URMTransition` and `URMForget` repairs first. The comparator
congruence and Boolean contradiction repairs are present in the
incoming source. No successful build of those repairs is claimed.
Check all modules at trust zero, inspect the actual axiom reports
for subsets of `propext`, `Classical.choice` and `Quot.sound`,
and replay the kernel checks. Render and inspect the updated paper.

## Successor from 39c0a849978e (math-formalize15-197)

**PARTIAL. Lean UNVERIFIED, including the predecessor repairs and
all outstanding drafts. PDF pending coordinator build.** The worktree
was clean on entry and both heads were
`39c0a849978ea7b053ee06914543a7eef8109978`. The checkpoints below
were pushed to `research/general-urm-treewidth-ethtight`. PR #197
remains a draft. No Lean command, build, installation or paper render
ran on xanthe.

### First check on bakkie

The last reported failure was at `URMRescale.lean:12:45` on
`c6fa0e14cf49` around 19:55 PST on 25 December 2026, with unsolved
goals and downstream `sorryAx`. I checked the incoming source.
`37cc20d9b` is present in `accepted_map`. It transports equality of
the Boolean comparator through merge sort and the scan using
congruence, proves equality of the mask by cases and then compares
the filtered sets. The earlier `d82c4c317` repairs using
`Bool.false_ne_true` are present in `URMTransition` and `URMForget`.
These are source observations. No successful replay is claimed.

### Draft results and dependencies

| Checkpoints | Scope |
|---|---|
| `d3d7bbee6`, `76238f083` | `split_expansion` separates the two decisions at an introduced edge. `partition_runs` and `partition_histories` partition bundled and signed lists, before collection, over masked matchings with both masks fixed. Repeated positions survive. Required edges must be graph edges. |
| `726d5b156`, `dfcaea5da`, `d3e95f27b` | `forced_selection` identifies the local matching, covered slots, weight and degree. At a successful forget the outside-edge condition and local coverage recover the departing activity. `guided_eq` pulls bag agreement through the tree. `guided_root` fixes every vertex introduction by global saturation without changing the forced root list. |
| `b6b88502f`, `e0db5f03c` | `On.relabel`, `Trace.inflate` and `Trace.inflate_join` carry the chosen scan to a full greedy run on original names. The rule on a child input is old retention and, if exposed, retention in the new scan. It restores contracted edges and keeps old rejects out. |
| `7706530ab`, `b13b305d9` | `Presentation.scan` allows unused padding and transfers actual decisions, including ties. `Graph.join_original` and `Graph.edge_original` derive the exterior conditions and compare acceptance with full safety, plus the guard for active insertion. `source_of_run` recompresses a safe run. `full_of_run` uses matching, rank agreement and the outside context to supply a piece witness. |
| `aa202397e`, `bddecf6e6` | `Graph.join_readback` and `Graph.edge_readback` construct the joint presentation from individual `RowMap` data and aligned scores. The scheduled assignment decodes the active bag. Separation excludes private collisions. A fresh edge receives its actual name and the minimum of its endpoint ranks. |
| `750172af9` | `objective_free` resets all objective weights without changing profile lists. `all_censuses_iff` reduces the universal `SameCensus` claim in both directions to `ExactLevels` for each matching. `forced_order`, `forced_witnessed` and `solve_guided` are conditional. |
| `976a18e53`, `2f80d6406`, `a4952ac62` | New Python audit, paper TeX, dossier README and signed companion. |
| `2e9260b50`, `9d0a986f3` | Source review of mask, activity, replay, zero-weight and slot arguments. |

The program results are under
`URMForestLift.Reduction.Summary.Bits.Program`. The other namespaces
above are relative to `URMForestLift.Reduction`. The new root target
compares lists of natural numbers up to permutation. It counts every
profile length in the zero-weight guided list for one matching and
every level count of an order in `Graph.cells` for that same matching.
For necessity, use the singleton candidate family at weight zero.
For sufficiency, restore the known degree and weight to each block.
For a single query only its admissible matchings are needed.
The expansion is a proof reference and can be exponential.

### Checks on xanthe

* `bash -n check.sh` and `git diff --check 39c0a849978e` passed.
  Static inspection found 126 local Lean modules exactly once in
  dependency order, including 23 new ones. The 93 new theorem
  declarations, including `valid_of_safe` in `URMSubtreeWitness`,
  have matching axiom queries by name and order. There are 664 queries
  in all. The dossier Lean sources have zero whole-word occurrences
  of `sorry`, `sorryAx`, `admit`, `native_decide` or `axiom`. This
  establishes neither elaboration nor actual axiom dependencies.
* All 13 Python programs listed by the driver passed individually
  with Python 3.14.4 and `-B`. Earlier comparisons included 5,254
  slot tables, 81,485 histories, 82,018 accepted parent cells,
  84,549 profile positions and 356 grouped unsigned comparisons.
* `python3 -B urm-original-audit.py` also passed on a repeat run.
  On 165 graph and decomposition inputs it compared 841 forced lists
  in order with activity prescribed, 988 histories before collection,
  495 mask restrictions and 1,170 successful positions by length
  against direct endpoint orders. It shares the previous normalization,
  slot scheduling, local branches, assignments and safety routines.
* The forest pass scans summaries in two opposite tie orders on
  original names. It checks acyclicity and threshold spanning on
  original endpoints after restoration. Among 46,430 certificates
  were 2,444 join scans and 398 selected-loss rejections. It copied
  16,482 exposed decisions and restored 12,164 hidden occurrences.
  All 46,032 successful recompressions agreed as multisets of endpoint
  pairs and scores. In 130 cases the surviving name sets differed.
  These finite checks use their own tie orders, with no claim that
  they are the Lean numbered order.
* Static checks paired TeX braces, math delimiters and environments.
  All 116 local links in the three Markdown reports resolved. The
  unchanged PDF has SHA-256
  `52c0573b2bc9e0f2174aa566973552d0c306d1762bfeb0d5bf49a18217e3dea3`.

### Coordinator handoff on bakkie

Run a fresh `bash check.sh /path/to/math-proofs/lean` from the dossier
at the pushed revision and preserve the log. Check the predecessor
repairs, every module at trust zero, the absence of placeholders
and native shortcuts, and the actual axiom outputs for subsets of
`propext`, `Classical.choice` and `Quot.sound`. Kernel replay and
rendering and inspecting the updated paper are pending.

## Successor from a9b385f80c71 (math-formalize14-197)

**PARTIAL. Lean UNVERIFIED, including all outstanding predecessor
drafts and repairs. PDF pending coordinator build.** The worktree was
clean on entry and local and PR heads agreed at
`a9b385f80c71aa35920987f8b5320dde76e2e461`. The checkpoints below
were pushed to `research/general-urm-treewidth-ethtight`. PR #197
remains a draft. No Lean command, build, installation or PDF rendering
ran on xanthe.

### Failed check and repair to verify first

The coordinator reported that bakkie failed on `c6fa0e14cf49` at
`URMRescale.lean:12:45` around 19:55 PST on 25 December 2026, with
unsolved goals and downstream `sorryAx`. The same final simplification
of `accepted_map` was present at this tranche's starting head. The
first checkpoint `37cc20d9b` transports the Boolean comparator equality
through merge sort and the scan by congruence. It splits the mask
pointwise before comparing the filtered finsets. Only the coordinator
build can confirm this repair. Recheck the earlier `d82c4c317`
transition and forget repairs as well.

### New source and its limits

| Checkpoints | Draft results |
|---|---|
| `632f43d94`, `184a7bc3e` | Canonicalization bijects the live tokens preserving comparisons. The two code restrictions have the child pin counts. The scan supplies the surviving values on the exposed scale, their cardinality after canonicalization and the sign from lost values. Active insertion includes the new singleton. |
| `e2b9a3c81`, `6c0507218` | List all full level profiles of each numbered history with multiplicity. Filter full paths by the visible code directions and update the bit at each exposed rank from the actual survivor set. `Bundle.expansion` recovers the history list position by position, with a unit sum of hidden signs per history. |
| `7edf97124` | `census_sum` evaluates the expanded root polynomial from the unsigned pairs of selection count and total levels at each weight. `solve_of_census` reduces both `Witnessed` and `Balanced` to `SameCensus`, a permutation with the corresponding list of full endpoint orders. This hypothesis is open. Even support inclusion gives the existential matching at the empty root. It need not be the original sequence of private choices. |
| `72f626863`, `d103f5c3b` | `Storage.temporary` bounds degree, weight and coefficient sizes in raw and partially collected rows. `scheduled_values` charges both nested products at joins and exactly one competition per duplicate key. The operation prices are parameters. |
| `14966bb2d`, `248a0f30b` | Unsigned Python audit, paper TeX, README and signed report. The original-vertex lifting argument in the paper is written only. |
| `3427e8a65`, `fb026b2fa` | Source review, including explicit length equalities, product components and mask cases. |

The program declarations above use
`URMForestLift.Reduction.Summary.Bits.Program`. The list identities are
in `URMSignedRank.Fiber`. The profile expansion is an exponential proof
reference, separate from table execution. Its sign calculation does
not require a correspondence with graph cells.

### Checks on xanthe

* `bash -n check.sh` and `git diff --check a9b385f80c71` passed.
  A static source scan found all 103 local Lean modules exactly once
  in dependency order, no whole-word occurrences of `sorry`, `sorryAx`,
  `admit`, `native_decide` or `axiom`, and 571 axiom queries. All
  82 theorem declarations across the 13 new modules matched queries
  by name and order. These counts do not establish elaboration or
  the actual dependencies of any theorem.
* All 12 Python programs in the driver passed individually with
  Python 3.14.4 and `-B`. The three older slot, history and class
  programs were also rerun after exposing the survivor sets in the
  slot model. They reproduced 5,254 fixed-slot tables, 81,485 histories
  and 82,018 accepted parent cells respectively.
* In the dossier, `python3 -B urm-profile-audit.py` compares each
  history's multiset of profiles against direct vertex orders and
  checks the unit sum. The passes share the slot numbering, canonical
  keys and history identification routines with earlier Python audits.
  Across 2,697 nodes it compared 84,549 positions in 82,459 histories,
  with 3,904 unsafe assignments excluded. There were 288 histories
  with multiple positions, up to 541 in one history and 1,569 repeated
  profiles within histories.
* At 178 roots, including five infeasible inputs, a separate recursion
  chose nonempty subsets of matching bridges in each remaining induced
  graph. It used neither the rank enumeration nor the numbered scans.
  The unsigned counts agreed by matching and number of batches for
  878 masked matching checks and 2,266 root positions. The 356 grouped
  comparisons used zero and signed weights with magnitudes up to
  $2^{100}$. These are finite Python checks only.
* Static TeX checks paired braces, math delimiters and environments.
  All 90 local Markdown links in the three reports resolved. The
  unchanged PDF has SHA-256
  `52c0573b2bc9e0f2174aa566973552d0c306d1762bfeb0d5bf49a18217e3dea3`.

### Coordinator handoff on bakkie

Run a fresh dossier `bash check.sh /path/to/math-proofs/lean` at the
pushed revision and preserve the log. Verify the repairs first and
check every module at trust zero. Require no proof placeholders or
native shortcuts, review actual axiom outputs for subsets of
`propext`, `Classical.choice`, `Quot.sound` and replay the kernel checks.
Render and inspect the updated paper separately. All are pending.

## Successor from c6fa0e14cf49 (math-formalize13-197)

**PARTIAL. Lean UNVERIFIED, including predecessor drafts. PDF pending
coordinator build.** The worktree was clean and both heads agreed at
`c6fa0e14cf49fba4d7c0808f1000e76fe56a0e77` on entry. The source
checkpoints below are on `research/general-urm-treewidth-ethtight`.
PR #197 stays in draft. No Lean, build, installation or rendering ran
on xanthe.

**Previous failed check.** The coordinator reported the tranche 10
bakkie failure at `URMTransition.lean:68` on 25 December 2026 around
18:10 PST. The predecessor's repair `d82c4c317` uses
`Bool.false_ne_true` on the negative option branch in
`transition_ok` and `Forget.branch_iff`. It remains unconfirmed.
The present checks provide no new Lean verdict on that failure.

### What the new source covers

| Checkpoints | Draft conclusions and boundaries |
|---|---|
| `05138c32a`, `662b8f4b5`, `d0f6e1def` | `On.survive_iff` uses threshold bypasses including tied edges. `Graph.pass_iff` relates the original active-induced run on unordered edges to the canonical rational certificate. `Graph.full_iff` restricts the same matching and agreeing ranks to uncompressed witnesses at all nodes of a supplied valid tree and recovers the certificate at the root. |
| `bef6fd4e4`, `107b38295` | The incident-edge map identifies agreeing endpoint orders with orders of matched pairs. `Graph.cell_batches` and `Graph.conditioned_card` give the bridge sum per matching and after any predicate and both masks. `Program.polynomial_coeff` computes the reference coefficient by signed weight and size. Forest witnesses are existential within each order. |
| `b58a69c66`, `c43647ecd`, `d62771cc0` | `Fiber.weave_spec` and `weave_distinct` characterize labelled chains by restriction. Numeric pin lists determine the visible test for one introduction or join code. `RowJoin.combine_loss` counts distinct live values after scanning and resizing. `RowJoin.projected_mass` uses the full chain length minus this count for its sign. The pin lists are hypotheses, and this is before canonical renaming. |
| `abd7ac160`, `5d4bdeb2f` | `Program.history_activity` and `solve_all` put all surviving positions at the probed key. `Program.solve_of_cells` is conditional on graph-edge requirements and the two obligations below. It returns infeasibility or the attained maximum and the size counts at that maximum. |
| `5030b95de`, `b67fcdd5a`, `d7f60c6a8` | `Program.scheduled_collection` charges actual key comparisons. `scheduled_search` adds exhaustive cut and canonicalization trial budgets. `Trace.log_card` counts deleted vertices. `Program.partial_bits` bounds coefficients throughout suffix collection, including inputs from products of two aggregated tables. These are trial and magnitude bounds. |
| `83c9dc41b`, `5a2ef86da`, `d02d766b6` | Source review and driver ordering, plus the local class audit described below. |

The full reference results are in `URMForestLift.Reduction.Graph`.
The merge lemmas use `URMSignedRank.Fiber`. The numbered results
use `URMForestLift.Reduction.Summary.Bits` with subnamespaces
`Program` and `RowJoin`.

The two open hypotheses in [URMRootReduction](research/reports/2026-11-29-general-urm-treewidth/URMRootReduction.lean)
have different roles. `Witnessed` assigns each surviving position
a matching with the recorded selection, agreeing ranks and a safe
full run. This excludes spurious scores. `Balanced` identifies the
signed histogram of all expanded positions at each weight with the
reference polynomial over full endpoint cells. A true matching at
that weight forces a positive size coefficient in the reference,
hence a history at that weight under `Balanced`. This avoids needing
a separate score-completeness premise. Neither hypothesis has been
discharged for the numbered program.

### Checks run on xanthe

* `bash -n check.sh` and `git diff --check c6fa0e14cf49` passed.
  Static inspection found all 90 dossier modules listed once after
  their local imports. There were no whole-word matches for `sorry`,
  `admit`, `native_decide` or `axiom`. The 19 new modules have 112
  theorem declarations paired by name and order with 112 of the
  driver's 489 `#print axioms` commands. These are source counts only.
* All 11 Python programs listed by the driver passed individually
  with Python 3.14.4 and `-B`. The ten earlier audits reproduced their
  totals, including 5,254 fixed-slot tables and 394 roots, 81,485
  histories against 81,779 cells, and 961 visibility-mask pairs.
* Run `python3 -B urm-class-audit.py` in the dossier. This fixes one
  concrete matching and weak order per child and one accepted branch.
  Forward enumeration weaves labelled classes carrying numeric pins.
  Direct parent enumeration and restriction must give the same set
  of matching/order pairs with identical child identities, branch
  and output row, each exactly once. The audit compares the direct
  parent sign sum within each such group to the branch factor times
  the child signs. It shares normalization, numbering, branch logic
  and numeric replay with the earlier Python audits.
* Across 2,604 nodes the audit visited 84,878 candidate weaves and
  compared 82,018 accepted parent cells in 81,706 groups. Of 1,526
  join groups, 88 contained multiple cells. There were 120 groups
  with multiple cells overall, at most seven in one group, and 40
  hidden/visible tie events in compatible weaves. Two opposite
  tie orders in a component-label scan agreed with threshold safety,
  including 3,220 rejected cells. At 175 roots both membership and
  signed mass agreed with literal uniqueness for 832 matchings.
  These comparisons cover finite Python models only.
* Updated the paper TeX, README and signed report. A source check
  paired braces, math delimiters and environments. All 68 local links
  in the three Markdown files resolved. The unchanged
  PDF has SHA-256
  `52c0573b2bc9e0f2174aa566973552d0c306d1762bfeb0d5bf49a18217e3dea3`.

### Coordinator handoff on bakkie

Run a fresh dossier `bash check.sh /path/to/math-proofs/lean` on
the pushed revision, retaining the log. The driver builds both
`MathProofs.URMTreewidth.Mandatory` and
`MathProofs.URMTreewidth.Counting` before the trust-zero module
pass. Recheck the named transition and forget repairs. Confirm zero
proof placeholders and no native proof shortcuts, inspect actual
axiom outputs for subsets of `propext`, `Classical.choice` and
`Quot.sound`, then replay the kernel checks. Render and inspect
the updated PDF separately. All these coordinator checks are pending.

## Successor from 4b89d0303037 (math-formalize12-197)

**PARTIAL. Lean UNVERIFIED. PDF pending coordinator build.** Local and
remote heads agreed at `4b89d0303037c3fefee66927e854a092f507a16a`
with a clean worktree. The coordinator reported a failed bakkie check
of `2801a196ca3d` on 25 December 2026 around 18:10 PST, starting at
`URMTransition.lean:68` (free variables in the expected type, with
10 of 37 modules affected). The same proof was still present here.
In the negative branch of `transition_ok`, the payload of the absent
option depends on local parameters. Its `isSome` reduces to false.
Use `Bool.false_ne_true` directly instead of asking `decide` to close
the dependent goal. Applied the same repair in `Forget.branch_iff`.
These source edits and the predecessor drafts await a fresh bakkie
build, axiom inspection and kernel replay. No Lean or build on xanthe.

### Source scope and bakkie handoff

The repair is in `d82c4c317`. Check `URMTransition` first, including
`transition_ok`, then `URMForget` and its `branch_iff` in dependency
order. The updated dossier driver supplies the module order. A fresh
trust-zero build must also cover the previously unverified sources.
Inspect the actual axiom outputs for subsets of `propext`,
`Classical.choice`, `Quot.sound` and run kernel replay. None of those
checks ran here. The source additions contain 78 theorem declarations
and 78 matching `#print axioms` commands across 11 new modules.

| Modules | Scope of the unverified drafts |
|---|---|
| `URMSchedule` | From a supplied valid `NiceTD`, allocate $t+1$ slots by least vacancy on descent. Prove injectivity on each bag, shared slot agreement, node count, edge cost sums and a visit bound for the resulting program. |
| `URMSlotRead`, `URMContributions` | Recover both bag vectors through compression readback and canonicalization. Read local coverage, guard, objective and signed factor from list membership. |
| `URMCoverage`, `URMSelection`, `URMHistory` | Identify the covered slots with the images of saturated bag vertices. Use separation to rule out shared endpoints at joins. Every expanded position has an actual graph matching with the indicated weight and signed monomial degree. A present answer is attained by a matching satisfying both masks when all requirements are graph edges. |
| `URMFiber`, `URMVisibleMerge` | Sum projected weak merges over arbitrary visibility masks. For chains with the prescribed pinned subsequences, isolate a single visible path, including a join code with its actual emitted sign or rejection. Identify the exposed values with the union of the visible child values. |
| `URMHistorySize`, `URMArithmetic`, `URMBitBounds` | Bound history length on compiled trees, degree and magnitude in stored integer polynomial entries, signed weight magnitude and partial sums of join coefficient products. |

Principal queries are `Program.scheduled_visits`, `Program.history_selection`,
`Program.solve_matching`, `RowJoin.join_fiber`, `Program.stored_arithmetic`,
`Program.stored_bits` and `Program.join_accumulator` under
`URMForestLift.Reduction.Summary.Bits`, plus `URMSignedRank.Fiber.collapse`.
The matching conclusion is ordinary matching only. The merge theorem
concerns lists of marked classes. These are intermediate results.

### Checks on xanthe

* `bash -n check.sh` and `git diff --check 4b89d0303037` passed.
  Static inspection found all 71 local modules listed exactly once
  after their local imports, with zero whole-word occurrences of
  `sorry`, `admit`, `native_decide` or `axiom`. The new query names
  match the declarations in order. No software installation ran.
* All ten Python programs in the driver passed individually with
  Python 3.14.4 and `-B`. The nine older programs reproduced the
  earlier totals, including 5,254 fixed-slot tables and 394 roots.
  The slot audit now exposes its accepted join codes to the new audit.
* Run `python3 -B urm-fiber-audit.py` in the dossier. Across 961
  visibility-mask pairs with zero to four classes per side, projecting
  127,241 full merges gave all 10,271 expected visible merge sums.
  This comparison uses the existing two-chain enumerator on both
  full chains and visible subsequences.
* For 2,571 nodes the new audit compared 81,485 complete histories
  with sums over 81,779 accepted numeric cells. Another 3,220 cells
  failed safety. There were 128 histories with multiple cells, 57
  ending in joins, and a maximum of 13 cells in one history. All
  820 individual matching checks at 175 roots agreed with literal
  uniqueness, including nonunique matchings with contribution zero.
  The audit enumerates every graph on each of three small bag systems
  and includes additional cases with hidden chains, mask conflicts
  and slot reuse. It shares the Python slot model's branch, numbering
  and numeric replay routines, recovers the history by restricting the
  numeric ranks to each child, and computes signs from hidden values
  without applying the local sign recurrence. These are finite
  comparisons of Python implementations.
* Paper TeX, README and signed report updated. A source check found
  balanced TeX delimiters and environments. PDF rendering awaits the
  coordinator. The checked-in PDF is unchanged at SHA-256
  `52c0573b2bc9e0f2174aa566973552d0c306d1762bfeb0d5bf49a18217e3dea3`.

## Successor from 2801a196ca3d (math-formalize11-197)

**PARTIAL. Lean UNVERIFIED. PDF pending coordinator build.** The
worktree was clean at `2801a196ca3d59c8983064ac52b344e981b69f8b`.
No Lean invocation, build or install ran on xanthe. There is no
coordinator build receipt here for this tranche or for the preceding
drafts. Verification on bakkie still requires a fresh trust-zero
build, inspection of every axiom query (only subsets of `propext`,
`Classical.choice`, `Quot.sound`) and kernel replay. The checked-in PDF
is unchanged at SHA-256
`52c0573b2bc9e0f2174aa566973552d0c306d1762bfeb0d5bf49a18217e3dea3`.
The TeX source now explains fixed slots, safety transport, history
aggregation, candidate counts and the new finite checks.

### Source scope

The 15 new modules contain 97 theorem drafts and 97 matching
`#print axioms` commands. These are static counts. None of the
commands was executed here.

| Modules | Draft result |
|---|---|
| `URMRowForest`, `URMIntroduce` | Reflect acyclicity through occurrence renaming and readback. Preserve the forest and unused slots under canonicalization. Enumerate one extra live pin and align every rational representative. |
| `URMClean`, `URMSlots` | Contractions preserve endpoint predicates. Pass acyclicity, isolation, uncovered inactive slots and size bounds through the shared numbered scan and join. |
| `URMForget`, `URMEdge` | Move a forgotten vertex to a fresh private name and project from the old pins. Insert the edge on active endpoints even on the unselected branch. Guard selection by both coverage bits and rank equality. |
| `URMNumbering`, `URMNumberedSafe` | Transport the actual scan to rational scores and compare its verdict with full edge and join runs. Requires safe child traces, incidence and aligned score agreement, an ambient vertex injection and occurrence bijections. |
| `URMChoice`, `URMRecurrence`, `URMReadout` | For a commutative coefficient ring, collect equal keys at each node while preserving evaluation against every continuation. Characterize empty fibers, attainment, optimality and mass over all histories. |
| `URMProgram`, `URMReachable` | Compile a supplied tree of numbered instructions with required and allowed edge masks. Query the empty root key. Inductively maintain canonical acyclic rows and the slot and dimension invariants. On a stored row the forget guard suffices. |
| `URMSize`, `URMVisits` | For maximum bag size $b$, bound every table by $S=(4b+2)^{15b+2}$ keys and charge at most $DS^2(1+(7b+2)^{7b+1})$ candidate visits over $D$ nodes. The charge includes incompatible raw orders and excludes cost per visit. |

The main statements to check are `RowJoin.full_iff`, `Edge.full_iff`,
`URMChoice.table_exact`, `Program.solve_spec`, `Program.table_good`,
`Program.forget_reachable`, `Program.table_exponent` and
`Program.visits_bound`. Except for `URMChoice`, the namespace prefix here
is `URMForestLift.Reduction.Summary.Bits`.

### Checks run on xanthe

* `bash -n check.sh` and `git diff --check 2801a196ca3d` passed.
  A static driver check found all 60 local modules listed exactly once
  after their local dependencies. A word scan of the 60 files found
  zero occurrences of `sorry`, `admit`, `native_decide` or `axiom`.
* All nine Python programs listed in the driver passed individually
  with Python 3.14.4 and bytecode writes disabled. The eight existing
  comparisons reproduced their previous totals.
* From the dossier, run `python3 -B urm-slot-audit.py`. It checks the
  empty graph, all 64 single-bag four-vertex graphs, all 32 subsets
  of two triangles sharing an edge, slot reuse above a degree-three
  forget, two private branch vertices and parallel paths with private
  interiors. Cases include zero weights, signed weights with a 101-bit
  value, required and forbidden edges and conflicting masks.

The fixed-slot model uses Boolean cuts, explicit contraction and the
previous Python audit's canonical numbering. For each node it compares
the aggregated table to expansion without intermediate filtering,
preserving multiplicity by key, score, degree and sign. This comparison
shares the local branches. A second reference enumerates numeric rank
cells, uses union-find and path suppression for the key, tests safety
on the full piece and computes the hidden sign once. It shares the
numbering and supplied schedule. The final independent comparison
enumerates induced perfect matchings at the root.

All 5,254 tables (134 joins, 169,865 entries) and 394 roots agreed.
The audit examined 181,753 numeric cells and 174,487 successful local
history occurrences summed over nodes, with 2,728 scan rejections,
668 forget branches at degree at least three and 63 attainable zero
polynomials. These tests exercise Python implementations only.

## Successor from 9b40e24e42af

**PARTIAL. Lean UNVERIFIED.** The starting tree was clean at
`9b40e24e42af6cfa65baff1528abe478a46b3f00`. That head already contained
the unverified subset probes, compression data and masked transition
from `3b3d7ef92697`, `cdc420f7e7f0` and `9b40e24e42af`.
No local builds were permitted. No approved remote verification route
was available for this revision. The earlier build results below do
not cover these drafts. A fresh trust-zero build, standard-axiom check
and kernel replay of the import closure are pending. The PDF still
has the 14-page hash recorded in the next section. The TeX source
includes the new material and needs a fresh render.

### Lean source changes

Eight new files contain 40 theorem statements and 40 matching
`#print axioms` directives. These are source counts only. The changes
also supply the finite live-occurrence type needed by `masked` in
`URMTransition`.

| Module | Scope of the draft |
|---|---|
| `URMJoinCells` | Share active bag tokens and tag the two occurrence sets. Check both child orders and coverage, give uniqueness of the code for a compatible assignment and extend the two finite pin assignments to the rational line. |
| `URMRescale` | Preserve the deterministic scan, compression trace and full-piece matching conditions under increasing changes of rank. |
| `URMJoinForest` | Derive the two exterior conditions from separation and containment. Compare the compressed join verdict with every full run for safe child forests. |
| `URMOutput` | Read contracted endpoints back through local vertex and edge numberings. Pack the resulting row and compute the sign on distinct lost rank values. |
| `URMRowJoin` | Run the scan and signed emission from two numbered rows and one compatible code. The local verdict refers to occurrences in that numbered union. |
| `URMCanonical` | Take the least presentation of each key in fixed dimensions. The sum of any fixed function of the emitted entries then depends only on the two input keys. |
| `URMIndex` | Give an exclusion-first index and prove both inverse identities for exact conditioned counts, allowing repeated decisions. |
| `URMBestOracle` | Fix the original masks and bonus optimum through subsequent queries. Relate subset probes to bridge counts and give ranking and unranking for signed optima. This reference enumerates the powerset. |

### Checks run

The shell driver passed `bash -n check.sh`. A static check found all
45 dossier modules listed once with every local import earlier in the
driver. A source scan of those files found zero occurrences of the
words `sorry`, `admit`, `native_decide` or `axiom`. No axiom query was
executed. The driver now uses `--trust=0 -M 49152` for each dossier
file.

All eight Python programs in the driver passed individually with
Python 3.12.15 and bytecode writes disabled. The six older replays
reproduced the figures in the original verification table below.
The nice-tree audit reproduced the 3,982 node and 297 root comparisons
in the next section. Both the nice-tree and new transition audits
also passed with Python 3.14.4.

Run `python3 -B urm-transition-audit.py` from the forest dossier.
It checked 58 presentations under changes of private names, occurrence
order, orientation and rank scale. Across 2,442 ordered pairs of
synthetic rows it compared the full code multisets with the two-chain
enumerator and the signed output buckets with the existing Python join.
There were 779 codes, 388 selected-loss rejections and 120 negative
projection signs. The second implementation uses Boolean cuts and
explicit strongest-edge contraction. The comparison includes two
private branch vertices per child and retains zero-sum buckets.

Across all 64 labelled four-vertex graphs, 729 unit-mask probes
matched literal enumeration of unique perfect matchings. Two weight
assignments per required mask gave 1,458 cases, 892 infeasible, and
873 index round trips including repeated decisions. The audit uses
the Python optimizer for values. It does not run the Lean implementation.

## Successor from e00053e9bd2a

**PARTIAL.** Master `0129199622` was already included. No Lean changes.
Free space was 100,110,909,440 bytes at preflight and declined below
the 100 GB floor. The 102 GB build cutoff prevented a fresh trust-zero
build and replay. The 173-declaration count and axiom results below
are inherited. The scoped Lean scan against master again found zero
placeholders, native decisions or axiom declarations.

In the forest dossier, run `python3 -B urm-nice-audit.py` with Python
3.12.3. The driver also includes this audit and passed `bash -n`.
`urm_nice.py` validates a supplied parent-first decomposition, assigns
edges and emits width-preserving nice instructions. Five invalid inputs
were rejected. Tests cover the empty graph, all 64 graphs on a single
four-vertex bag, all 32 edge subsets of two triangles sharing a pair of
vertices, a three-child join, two parallel paths with private interiors
and a join with two private branch vertices. Cases use zero weights,
signed weights including a 101-bit value and, for nonempty edge sets,
conditioning on the first edge and forbidding the second when present.

All 3,982 node comparisons (107 joins, 147,805 table entries) passed.
The reference enumerated 159,647 cells, including 7,345 rejected by
full-piece threshold tests. It computes the whole hidden-rank sign
directly and compares the maximum and every coefficient for every
key. It shares matching enumeration, Kruskal and compression with the
replay. All 297 roots also matched induced perfect-matching enumeration.
The six older standalone audits were not rerun. These tests do not
constitute kernel verification.

The paper adds the normalization argument and a temporary bit bound
by counting implementation histories. Two cached Tectonic renders with
`SOURCE_DATE_EPOCH=1797897600` agreed on the 14-page PDF, SHA-256
`52c0573b2bc9e0f2174aa566973552d0c306d1762bfeb0d5bf49a18217e3dea3`.

## Successor from 93ebda0c5c66

**PARTIAL.** Master `0129199622` was already included. Eight modules
add 26 theorems. The previous count convention gives 169 declarations
including the tagged simp theorem. Counting four more declarations
introduced by inline `omit ... in theorem` gives 173 (147 at entry).

* `URMRows` enumerates finite candidates, gives the exact product count
  and covers every packed rational record by counting smaller tokens.
  The enumeration includes invalid records and duplicate orientations.
* `URMCells` enumerates common weak orders on a specified token type
  with two sets of masked comparisons. Each compatible assignment has
  a unique code, and each code has a rational realization. The caller
  must choose the exposed tokens and child maps.
* `URMPins` extracts bag masks, permutations, incidence and selection
  agreement, and one rational order embedding on all live pins from
  equality of packed keys on common types.
* `URMRun` executes a sorted greedy scan with an exhaustive Boolean
  cut test. A complete occurrence list suffices for the bridge and
  threshold certificate. This replaces a classical scan locally.
* `URMTable` computes an optional maximum and signed sum at that
  maximum for numbered key buckets over supplied finite witnesses.
  The threshold and attainment results include negative weights.
* `URMSigns` proves the one-anchor identity, the product of the
  interleaving totals over gaps and composition of the sign for
  distinct lost values under successive token maps.
* `URMBatches` sums over the recursive tree of all nonempty subsets of
  currently available matched bridges. Removing any such batch reflects
  and preserves uniqueness. With fuel at least the matching size the sum
  is exactly the URM indicator, including the empty matching.
* `URMBatchCount` applies that result to all matchings satisfying a
  predicate and required/allowed constraints. It proves exact counts
  and the corresponding unranking bijection without a pairing premise.
  This is a classical reference calculation independent of the forest DP.

Lean 4.35.0 freshly compiled the eight modules at trust zero with
cached imports. Each passed individual leanchecker replay. All 26
theorem queries used only subsets of `propext`, `Classical.choice`
and `Quot.sound`. The Lean diff against master has zero placeholders,
native decisions or custom axiom declarations. The updated driver
passed bash syntax checking. Unchanged Python comparisons were not
rerun. Two cached Tectonic renders with `SOURCE_DATE_EPOCH=1797897600`
agreed on the 13-page PDF, SHA-256
`6aa691e8e4f5ae3512c3dda146356a4dee0c3d0eaa9b1731213007f1494827c7`.

## Successor from 5b5c5662ffc4

**PARTIAL.** Master `0129199622` was already included. Seven new modules
add 24 theorems, bringing the dossier to 143 theorems and lemmas.

* `URMInduced` derives active occurrences, lexicographic scores and the
  selection predicate from original endpoints, activity, ranks and matching
  bits. It proves inactive introduction, forget and edge rules, active
  edge insertion, distribution over union and endpoint containment.
* `URMAlignment` extends a finite weak-order agreement on visible rational
  tokens to an order embedding of all rational values. Its action on
  lexicographic scores is strictly increasing and commutes with scoring.
* `URMParent` and `URMDouble` prove safety equivalence for a full union
  and the union after both children have been replaced by greedy forests
  and compressed. This assumes child safety, traces, exterior separation
  and greedy certificates for the full, intermediate and final inputs.
  The intermediate presentations use opposite sum tags and may resolve
  ties independently. No equality of the chosen forests is assumed.
* `URMProject` turns a parent certificate with enumerated retained edges
  and containing vertex set into a trace with both three-times-bag bounds.
  Restricting comparisons agrees with packing projected ranks given new
  incidences and a token map. Keeping a dominating row per key preserves
  attainable thresholds for key-dependent continuations.
* `URMFiniteKey` decides logical key equality on numbered Boolean tables.
  The candidate space has size n! m! for n private vertices and m edges.
  This checks equivalence without computing the classical representative.
* `URMConditioned` sums integer signs under a supplied involution with
  pair sum two at a distinguished cell and zero elsewhere. The conditioned
  count and unranking bijection target exactly the candidates with that
  cell present. The theorem does not construct a pairing for the forest DP.

Lean 4.35.0 compiled the seven modules fresh with trust zero using cached
imports. All seven passed individual leanchecker replay. All 24 theorem
queries used only subsets of `propext`, `Classical.choice`, `Quot.sound`.
URMInduced emitted deprecated set lemma warnings. The changed Lean scope
against master contained no placeholders, native decisions or custom
axiom declarations. The driver passed bash syntax checking. Unchanged
Python comparisons were not rerun. Two cached Tectonic renders with
`SOURCE_DATE_EPOCH=1797897600` agreed on the 12-page PDF, SHA-256
`0b84787495e1056e1fa1fb8c75a45212071acb0275c8f892c0323b87d7088923`.

## Successor from 667ecb0fd77f

**PARTIAL.** Master `0129199622` was included. The driver now covers
119 dossier theorems and lemmas, up from 97. This supersedes the draft
status of URMTraceNames below.

* [URMTraceNames](research/reports/2026-11-29-general-urm-treewidth/URMTraceNames.lean)
  verifies all seven inherited declarations. The nested vertex slots
  decode bijectively onto ambient names. Occurrence slots decode
  injectively with range the active occurrences. Exterior endpoints
  survive and carried slots characterize retention.
* [URMSlotLift](research/reports/2026-11-29-general-urm-treewidth/URMSlotLift.lean)
  adds four theorems and a checked lift definition. `Trace.slotBase`
  supplies the reduced endpoint map. `Trace.composeSlots` composes
  isolated inclusions and oriented subdivision or pendant lifts.
  Take the initial tree itself for the ambient boundary. Every decoded
  pair agrees up to reversal. The lift carries old vertices, restores
  every removed occurrence and restricts back to carried decisions.
  Its fields include preservation of greedy certificates, loss and
  threshold paths between carried vertices.
* [URMStateKey](research/reports/2026-11-29-general-urm-treewidth/URMStateKey.lean)
  adds six theorems. `pack_eq` permits endpoint reversal and changes
  preserving all live token comparisons. Given finite enumerations,
  `key_eq` characterizes key equality by independent private vertex
  and occurrence bijections fixing the bag. The representative uses
  classical choice. The theorem concerns supplied summaries.
* [URMPieceWitness](research/reports/2026-11-29-general-urm-treewidth/URMPieceWitness.lean)
  adds five theorems. On active-induced pieces with common ranks,
  endpoints and scores, selection is a predicate of score. The four
  equivalences cover isolated active introduction, fresh bag edge
  introduction, active forget and disjoint-edge join. For edge and
  join, given child and parent greedy certificates, parent retention
  of all selected edges implies child retention even across ties.
  The reverse direction requires checking parent retention as well
  as the local matching conditions.

Lean 4.35.0 freshly compiled these four modules with trust zero,
reusing unchanged imports. Each passed individual leanchecker replay.
All 23 explicit axiom queries (22 theorem queries and `reframe`)
used only subsets of `propext`, `Classical.choice`, `Quot.sound`.
The first module emitted an unused tactic warning. The changed Lean
scope against master contained no placeholders, native decisions or
custom axiom declarations. The driver passed bash syntax checking.
Unchanged Python comparisons were not rerun. Two cached Tectonic
renders with `SOURCE_DATE_EPOCH=1797897600` yielded the same 12-page
PDF, SHA-256
`9724827565c624bcbba7db139d7e9abc44381f8f1fca3bef2bff186a5443d2e0`.

## Successor from 3aa98b152981

**PARTIAL, uncompiled checkpoint.** Master `0129199622` was already
included. The verified dossier count remains 97. The seven additional
declarations in [URMTraceNames](research/reports/2026-11-29-general-urm-treewidth/URMTraceNames.lean)
are drafts. They are excluded from the verified driver and paper claims.
Free space on nibbles fell below the previous build scripts' 100 GiB
cutoff before compilation. No compilation, replay or axiom checks ran
for this module. The paper source and PDF are unchanged.

The proposed construction keeps the final vertices and every ambient
name outside the original tree as the base type. Each deletion adds an
Option layer, with the first deleted vertex outermost. For occurrences
only contractions add layers, and all exterior occurrences stay in the
base. The intended retention rule requires the original decision on a
carried slot and accepts every reinserted slot. The next check is to
compile the module after URMVertexLift, replay it, and inspect its seven
axiom queries before adding it to the driver. Even if those checks pass,
the endpoint orientations of successive local lifts still need to be
related through the slot maps.

## Successor from 883b398f061c

**PARTIAL.** Master `0129199622` was already included.
[URMVertexLift](research/reports/2026-11-29-general-urm-treewidth/URMVertexLift.lean)
adds ten theorems, bringing the dossier total to 97.

* `old_same`, `untouched`, `cut` and `identify` relate a single loopless
  contraction to the actual subdivision or pendant lift. The vertex
  equivalence decodes the new slot to the removed vertex. Surviving
  incidences are oriented before contraction. The proof identifies
  endpoints up to reversal and both retention maps on all predicates.
* `mappedEdge`, `mappedTest` and `mappedScan` transport the scan along
  an injective vertex map with arbitrary endpoint flips and a mapped
  occurrence list. This assumes a supplied renaming.
* `lostClass` proves persistence of a missing score class under injective
  occurrence maps, arbitrary vertex maps preserving unordered incidence
  and strictly increasing score maps. `tieLoss` gives independence of
  tie decisions for loss predicates on scores. `Trace.tieLoss` compares
  independent full and compressed greedy runs with a common exterior.
  It does not assert equality of retained sets.

Lean 4.35.0 compiled the new module fresh at trust zero with unchanged
imports and replayed it with leanchecker. Ten axiom queries used only
subsets of `propext`, `Classical.choice`, `Quot.sound`. The scoped scan
found no placeholders, native decisions or axiom declarations. The
updated driver passed bash syntax checking. Python was unchanged and
was not rerun. Two cached Tectonic renders agreed with
`SOURCE_DATE_EPOCH=1797897600`.
The 11-page PDF has SHA-256
`5d03b63e584cb97c532461c300d6498a3a0fb203d3ebb91f81f3a1e6f68af779`.

## Successor from 00084b890d2b

**PARTIAL.** Master `0129199622` was already included. The new
[URMExterior](research/reports/2026-11-29-general-urm-treewidth/URMExterior.lean)
adds 20 theorems (87 in the dossier).

* `Trace.liftOn` lifts any greedy certificate for the reduced forest
  glued to an arbitrary exterior whose edges avoid private vertices.
  The disjoint sum tags preserve parallel edges. The proof restores
  contracted edges, keeps surviving decisions, and uses the unique
  other incidence at a degree-two vertex to prove the strong bridge.
  `Trace.recover` and `Trace.loss` give restriction and loss equivalence.
* `on_iff` passes from active names to a subtype. `slot_bijective`,
  `slot_score`, `slot_extend` and `optionGreedy` identify the restored
  occurrence with the new Option slot and transport the certificate.
  Vertex IDs and endpoint orientations stay fixed.
* `Trace.gluedPaths` preserves terminal and fresh-vertex threshold
  paths under common deletions supported on surviving interior edges
  and any common exterior filter. `glueWalk` handles repeated crossings.
* `Trace.unique` and `Trace.mapScores` give determinism for fixed orders
  and invariance under strictly increasing score changes.

Lean 4.35.0 compiled URMExterior fresh at trust zero using the
unchanged imports from the preceding checks. Kernel replay from
imports passed. All 20 axiom queries used only subsets of
`propext`, `Classical.choice`, `Quot.sound`. No placeholders,
native decisions or custom axioms appeared in the new file.
The updated driver passed bash syntax checking. Python was unchanged
and was not rerun. Two cached Tectonic renders with
`SOURCE_DATE_EPOCH=1797897600` agreed on the 11-page PDF, SHA-256
`e5f09cfb5b9ad4fa4211be0c0a4bce6de3292a644c6ce27da952d28353efc450`.

## Successor from 0a487f417f7c

**PARTIAL.** Master `0129199622` was already included. Two new dossier
modules add 13 theorems (67 total). The older counts and PDF hashes below
refer to earlier revisions.

* `URMReduction.reduce` proves existence of a finite trace on a forest
  with labelled vertices and occurrences and any subset of terminals.
  It deletes isolated nonterminals and contracts the strongest incidence
  at the least eligible nonterminal of degree one or two. Equal scores
  use the greatest edge ID. The terminal subset survives and each of the
  final vertex and edge counts is at most three times its size.
  `Trace.paths` proves equality of threshold connectivity on terminals
  for every common deletion set supported on surviving occurrences.
* `URMKruskal` proves that scanning a complete descending list from
  empty gives the occurrence bridge and threshold spanning certificate.
  Ties can have any order. The scan uses a classical path test.

Lean 4.35.0 compiled both files fresh with trust zero and replayed
each with leanchecker from unchanged imports, using the direct procedure
below with the dossier as ROOT. All 13 axiom queries use only subsets of
the standard three. Neither module contains proof placeholders, native
decision calls or axiom declarations. Reduction emitted unused instance
and deprecated if_neg warnings. The driver passed bash syntax checking.
Python was unchanged and was not rerun in this tranche. Two cached
Tectonic renders agreed on the 10-page PDF with SHA-256
`9d0ef14c24075f8e235e5da36e18f8b1be3781e54f70d8bd7a3eaca5aa8ea374`.

## Successor from dd51c217a724

**PARTIAL.** Master `0129199622` was already included. The successor adds
22 theorems in six files, including 19 in the dossier (54 total there).

| Module | Verified result |
|---|---|
| `URMForestLift` | An occurrence-indexed forest has a bridge test for each retained edge and spans each input edge at its own threshold. Splitting an edge with the weaker half first preserves this certificate, all old threshold connections and the selected loss test. |
| `URMRecompression` | Recorded subdivisions and pendant restorations compose with a left inverse. On a shared vertex type, parent bridge tests and spanning of the retained child edges suffice for the full join. |
| `URMKotzigTransfer` | For a finite simple graph and adjacent involution, canonical cohort feasibility is equivalent to uniqueness among adjacent involutions. The proof derives the dossier Kotzig premise from canonical hereditary uniqueness and Kotzig. |
| `MathProofs.URMTreewidth.Mandatory` | `recoverRequired_spec` verifies an optimal signed witness or infeasibility for required edges within a selectable list. The bonus exceeds twice the sum of absolute selectable weights. |
| `URMOptimumFilter` | Equal-best product rule for a Cartesian join with an upper bound and attained child maxima, plus root filtering given cancellation within each matching fiber. |
| `URMUnrank` | Exact counts under required and allowed sets give a bijection between valid indices and members of the conditioned family. Uniform indices therefore suffice for uniform sampling. |

With Lean 4.35.0 the successor used the predecessor's unchanged import
artifacts and freshly compiled all six files at trust zero. Each passed
individual kernel replay from imports. All 22 theorem axiom queries
used only subsets of `propext`, `Classical.choice`, `Quot.sound`.
The six files contain no proof placeholders, native decision calls or
custom axioms. All six unchanged Python comparisons passed again with
the observations below. They test the Python algorithms independently.
Two cached Tectonic renders agreed on the 10-page PDF, SHA-256
`c95ae262eba4dd19d22cac9f0a33f98e33f6c1d5a5f14f88979a72b8d5474e80`.

For reproduction, build `MathProofs.URMTreewidth.Mandatory` in the
Lean project. The updated dossier driver lists the module order.
For trust-zero checking use `lean --trust=0 -R ROOT -o OUT/NAME.olean ROOT/NAME.lean`
with OUT first on the project Lean path, followed by `leanchecker NAME`
with the toolchain library on that path. Use the dossier as ROOT for
the five standalone modules and the Lean project for Mandatory with
its qualified module path. The successor checks used direct commands.

## Predecessor results at dd51c217a724

For a finite linearly ordered vertex type, simple graph, valid nice
decomposition and integer weights, the mask limits selectable edges while
preserving the ambient graph. Downward closure of URMs makes truncation
of negative weights sound for optimization. A solution of the natural
problem becomes a signed optimum after discarding unselectable and
nonpositive edges. This operation need not preserve the count of optima.

| Theorem in `URMTreewidth` | Scope |
|---|---|
| `signedWeight_le_optimizer` | Upper bound for every URM contained in the mask |
| `signedOptimizer_attained` | Attainment in that same mask |
| `recoverSigned_spec` | Computable optimal URM for any list of selectable edges |
| `recoveryWork_eq` | Initial solve plus one transition budget per entry, including repeats |
| `recoverSigned_optimal` | Global optimality when the list enumerates the introduced edges, and aggregate transition bound |

The exact bound is `(es.length + 1) * (td.nodeCount * dpStepBound t)`.
The work counter charges each probe for one tabulated DP. It does not
assert that evaluation of a recursive Lean expression memoizes subcalls.
The two new files contain six definitions and six theorems including the
private pruning invariant. The seven dossier files contain 35 theorem
or lemma declarations. The cohort existence implication still assumes
`KotzigProperty` in that encoding. The separate canonical optimizer proves
Kotzig internally. Prefix connectivity, one degree-two suppression,
order refinement, batch cancellation and signed interleaving in the
dossier are local results.

## Predecessor reproduction and checks

Lean 4.35.0, fresh project outputs with the pinned dependency cache.
Use the Lean project in `lean/` and build `MathProofs.URMTreewidth.Recover`
with trust zero. The dossier driver takes the path to that Lean project.
For the local audit the seven files were compiled separately at trust zero
with the same dependency path and the six Python programs were run with
bytecode writes disabled. All comparisons passed.

| Replay | Observations |
|---|---|
| Treewidth | 137 optimum comparisons |
| Kruskal | 4,113 endpoint graphs, 10,000 gluings |
| Boundary | 160 path-order comparisons |
| Signed count | 137 histograms, 113 unrank queries, 32 signed-optimum histograms, 62 optimum unrank queries |
| Signed Euler | 4,241 endpoint graphs, 250 path-order histograms |
| Signed join | 120 two-child histograms, 3,913 compatible merged orders |

All 17 canonical project modules including the umbrella and all seven
dossier modules compiled at trust zero. Both
`leanchecker --fresh MathProofs.URMTreewidth.Recover` and
`leanchecker --fresh MathProofs.URMTreewidth` exited successfully.
The latter replayed the complete import closure after a parallel
per-module attempt failed reading a standard-library file. Each dossier
module passed individual kernel replay from its imports.

The five new public theorem axiom queries and 20 dossier queries use only
subsets of `propext`, `Classical.choice`, `Quot.sound`. The nine proof
files have zero occurrences of `sorry`, `admit`, `native_decide` or
custom axiom declarations. Two cached Tectonic renders produced the same
10-page PDF, SHA-256
`95e4e5407753d8ec05b4a760e1168d7579f8dfa8558e4d2584621a58759917c0`.

## Remaining scope

Replay all pending drafts on bakkie. The latest source includes a
general labelled permutation, `ExactLevels`, signed histogram and
conditioned indexing proofs. All of these still need elaboration,
axiom inspection and kernel checks. The earlier subset oracle
remains exponential.

The global incidence induction for a chosen derivation is now
in the pending tranche 19 source. Independent greedy choices can
change even the terminal incidences. The numbered solver argument
uses terminal tests and the live set from the actual scan.

The modular evaluator, fixed circuits, register interpreter, direct
assembler, bit serializer, list evaluator, index maps and canonical
key circuits need the same checks. The latest source also charges
forest scans, matching guards, score preparation, compression choices
and updates, projection signs, row ranks, endpoint renumbering,
gathering, masked rank-code generation, admission on fixed padded
positions, transfers of the child record and both framed streams,
the control bits of the code loops, the two child passes, raw
collection, single-pass insertion probes, dimension counters,
fixed-field countdowns for raw pops and both child passes,
generation of unary output tags, dimension arithmetic on description
rows, the unary list counters and return tags including their head
movements, the writer stacks from delivery, the physical waiting
tape, the two stacks for local job execution, insertion on a marked
table stack and the terminal scan on delivered rows. The source bounds
scratch space for the list counters, return tags, waiting operands
and local job stacks, and the extent of the insertion table above
its stop. The latest drafts stream payloads and actions into the
job stacks and pass the completed table to the next consumer on
its insertion stack. They add structural charges for delivering
row, seed and child operand bits. The forward interpreter adds
tape restoration, serial cell switches, register release, a single
shared guarded solve and the sorted decision tape. The table readers
also have separate port selection, counter and width charges.
The serial arithmetic adds copying, both block outputs, bank
changes, the packed field pass and both decision paths. A separate
conditional bound covers a supplied unary memory trace.
The latest drafts include elementary multiplication and paired
passes, the reusable four-head field scan and the arithmetic
contribution along the actual ranking and unranking walks.
The pending tranche 66 drafts add elementary transfers, comparison
and cleanup, a persistent file bound at every block boundary,
and generation of the compatibility component of join admission.
Tranche 67 adds elementary selectors, storage samples inside
blocks, generation of both width clocks from a tagged parameter,
full reads at marked rows and serial admission on aligned records.
The solver estimate includes those work sums over the decoded tree.
Table passes now schedule the marked keys in right-fold order.
Tranche 68 adds a sweep from an extra unary prefix and supplied
tables, including reusable slots, measurement from delivered
payloads, routing into serial admission, packet writes and discards,
and selected storage with retained tables. Tranche 69 adds
a direct producer from the prefixed input, child head reuse,
serial matching guards, a shared stack for waiting tables,
and a connection through the tape linker and six transfers
to both interpreter walks. The selected storage estimates
include width setup, compatibility and waiting bits.
Tranche 70 adds a return stack on the slotted bits, bounded
scan steps, tag refreshes, both waiting transfers, seven writer
heads at a close and combined samples through both walks.
Tranche 71 adds the slot output head, the endpoint clock from
a supplied word, two turns onto the dense suffix and seven
writer heads through nested emission, closes, raw pile pops
and release.
The decoder keeps typed dimensions. Physical parsing, slot
bank operations, supplying the vertex word, typed labels and lists,
trial continuations and reuse of scratch between grouped
calls remain open.
Full bit costs remain open for remaining dimension routing and
controller generation, other field transfers and lists,
physical access to remaining stacks,
reader buffers, remaining loops and branches, other input routing,
local values, circuit and constant
bank construction, wire access and other head movements and storage.
Generating uniform random bits, finding and normalizing a decomposition, linear witness recovery
and ETH transfer also remain outside this proof. The external lower bound
and general-graph question are in [Philip and Vågset, Table 1 and Section 5](https://arxiv.org/html/2603.05406v2#S5).
