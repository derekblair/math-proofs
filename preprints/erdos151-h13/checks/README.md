# Independent finite checks

## Replaying tranche 115

[Verification](../../../VERIFY-179.md#tranche-115-2027-01-01) · [Build and axiom log](tranche115-lean.log) · [External checks](tranche115-external.log) · [Proof map](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-115)

### Joint implication in Lean

From this directory set `scratch` to a new absolute path outside the checkout and `deps` to the Lean project with the matching manifest, toolchain and built dependencies. Use one serial run. Keep the project object directory private.

```bash
set -euo pipefail
umask 077
python3 -IBu replay115.py "$scratch" "$deps"
```

[replay115.py](replay115.py) generates sources in `gen`, writes the outsider lists to `raw/79` and `raw/80`, and uses [the serial runner](replay112.py) for the closure of `RamseyFour115`. It starts with an empty project object tree. The nine dependency revisions are checked before building. Every Lean invocation uses `-M49152 --trust=0 -j1 -t0 -DwarningAsError=true -DElab.async=false`. No parallel project build is needed. Generation counts go to standard error. The build and audit go to standard output.

The 102 generated modules in the closure comprise the 65 from [tranche 114](replay114.py), 23 from [joins115.py](joins115.py), 13 from [misses115.py](misses115.py) and the [joint application](apply115.py). The other 129 are checkout sources. Compare the source digests in the [log](tranche115-lean.log). The scan rejects `sorry`, `sorryAx`, `admit` and `native_decide`. Expect 110 named axiom reports and `AUDITED 231 modules 4775 constants`. The audit checks all declarations in these modules transitively against `propext`, `Classical.choice` and `Quot.sound`.

### Reproducing the external checks

The first two commands compare regenerated text with both committed catalogue files. The third counts critical roots. The last uses the existing raw pocket lists. These commands do not launch Lean.

```bash
python3 -IB catalog115.py
python3 -IB catalog69_115.py
python3 -IB roots115.py
python3 -IB pocket115.py "$scratch/raw"
```

For a separate regeneration of the inputs, set `joins` and `misses` to two new absolute paths outside the checkout. The logs use `SCRATCH` for these paths.

```bash
python3 -IB joins115.py "$joins"
python3 -IB pocket115.py "$joins"
python3 -IB misses115.py "$misses"
```

| Script | Evidence and limits |
| --- | --- |
| [catalog115.py](catalog115.py) | On five and 31 layouts, reconstruct [101 records](../../../lean/MathProofs/Erdos151/RamseyCatalogData115.lean) giving nine slots or a permutation. |
| [catalog69_115.py](catalog69_115.py) | Compare the [57 positive records](../../../lean/MathProofs/Erdos151/RamseyCatalogHigh115.lean) on nineteen layouts with the thirty graphs in the envelope. |
| [roots115.py](roots115.py) | Enumerate the two- and three-edge matchings on known copies. Count critical roots by deleting internal edges in the full graph. |
| [joins115.py](joins115.py) and [pocket115.py](pocket115.py) | Replay [the pocket joins](short_pockets.py) up to the outsider cap test, sort the lists and supply independent eights or permutations. Count the first failure by the number of omitted pair vertices. |
| [misses115.py](misses115.py) | On the nineteen controls group 35,324 rejections by independent column mask and flagged positions. A repeated row missing no seven is tried at most twice after checking that it misses a six. |

The scripts supply witnesses and external counts. Lean proves the certificates sound for the supplied data. The completeness of these lists and the bounds on missed roots remain open. The complete generated copy and original bridge, contact and endpoint chains remain **UNVERIFIED**.

## Replaying tranche 114

[Verification](../../../VERIFY-179.md#tranche-114-2027-01-01) · [Build and axiom log](tranche114-lean.log) · [External checks](tranche114-external.log) · [Proof map](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-114)

### Serial replay of the joint proof

From this directory set `scratch` to a new absolute directory outside the checkout and `deps` to a Lean project with matching pins and built dependency packages. Run one build at a time.

```bash
set -euo pipefail
umask 077
python3 -IB replay114.py "$scratch" "$deps"
```

[replay114.py](replay114.py) uses the setup, single-process runner and audit template from the previous replay. Every call uses `-M49152 --trust=0 -j1 -t0 -DwarningAsError=true -DElab.async=false`. The first entry of `LEAN_PATH` is a fresh project object tree. Only the dependency packages come from the pinned build. Regenerate the isolated modules from [tranche 113](replay113.py), then add the following.

| Generator | What it checks or supplies |
| --- | --- |
| [floors114.py](floors114.py) | Reconnect the tight numberings, the rest of the completion argument and the floor witnesses to the isolated definitions. |
| [weights114.py](weights114.py) | Keep the necessary budget lemmas. Generate `RamseyPriced114` from the surrounding proof in `RamseyTightFloors` with integer certificates in place of the four empty searches. |
| [trees114.py](trees114.py) | Read the pocket and exception tables. Emit one proof per table, two joins and the [shared weights](exceptions114.py). The [Lean checker](../../../lean/MathProofs/Erdos151/RamseyPriceTree114.lean) proves both membership and the price comparisons. |
| [apply114.py](apply114.py) | Emit `RamseyFour114` with the original coverage route, the unmarked graph route and the joint theorem using 25/69. |

The [log](tranche114-lean.log) names the 65 generated sources and records the SHA-256 of every source. The import closure of the joint theorem contains 118 checkout modules as well. Only that closure is built. The driver rejects proof placeholders and native decisions, prints 59 named axiom reports, then checks all constants transitively against the three standard axioms. Expect `AUDITED 183 modules 4273 constants`. The replay does not run the old interval or full copy chains.

### Independent checks on the supplied inputs

Run from the same directory with assertions enabled. These commands do not launch Lean or require a linear optimizer.

```bash
set -euo pipefail
python3 -IB pocket113.py | cmp - pocket113.log
python3 -IB weights114.py
python3 -IB trees114.py
python3 -IB exceptions114.py
python3 -IB sixes114.py
python3 -IB layouts114.py
python3 -IB root69_114.py
```

[layouts114.py](layouts114.py) verifies the literals, isomorphisms and independent fours by direct enumeration. [sixes114.py](sixes114.py) checks both the lower bounds obstructing ordinary prices and the enlarged classes of §1049. The latter is an external alternative for the eight tables. [root69_114.py](root69_114.py) starts at the base, generates the nineteen cut types, restores maximal rows, tests all independent subsets and checks the thirty output literals. Its progress goes to standard error. The last four columns count packs of length 55, packs of length 56, survivors and image types cumulatively. The reverse calculation establishes no forward coverage.

## Replaying tranche 113

[Verification](../../../VERIFY-179.md#tranche-113-2027-01-01) · [Build log](tranche113-lean.log) · [External results](tranche113-external.log) · [Batch counters](tranche113-batches.log) · [Proof map](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-113)

### Serial Lean build and audit

Run from this directory. Use a new absolute private directory outside the checkout for `scratch`. Set `deps` to the absolute path of the Lean project with the matching toolchain, manifest and built packages under `.lake/packages`. The [driver](replay113.py) checks all nine package revisions. Its only project object directory starts empty. Use one Lean process at a time.

```bash
set -euo pipefail
umask 077
python3 -IB replay113.py "$scratch" "$deps"
```

Every invocation uses `-M49152 --trust=0 -j1 -t0 -DwarningAsError=true -DElab.async=false`. [apply113.py](apply113.py) adds five generated modules to the isolated sources of tranche 112. The driver scans all 115 sources for forbidden proof tokens, logs their digests and measurements, runs 91 named axiom queries including `MarkSums.four113` and checks the transitive axioms of every constant. Compare source hashes and axiom reports. The expected final line is `AUDITED 115 modules 3355 constants`. The driver reuses the name `Audit112.lean` for the freshly generated audit file. Keep this build separate from the full sources with the same declaration names. Its result covers conditional implications only.

### External runs

Use a second unused absolute directory for `external`. The replay requires Python, a C++17 compiler and OpenMP. Leave assertions enabled. Set the OpenMP thread count for the external work only. The full five searches are substantial, particularly 19/40 and 19/41.

```bash
set -euo pipefail
umask 077
sed -n '3,31p' tranche113-external.log | sha256sum -c -
OMP_NUM_THREADS=3 bash replay113.sh "$external" | cmp - <(tail -n+33 tranche113-external.log)
cat "$external"/batch{18,19,40,41,20} | cmp - tranche113-batches.log
```

[replay113.sh](replay113.sh) checks the [independent quadruples](marks25_113.log), [reverse control layouts](enclosed113.log) and [integer prices](pocket113.log) against their own logs. It compares the numbered inputs with the Lean data. The two `cut108` runs recover the 18/30 packs and the 20/44 marks from §954. [pack113.py](pack113.py) instruments the earlier 18/30 and 18/31 searches before the load test. Index and sort by the numbered images so that thread scheduling cannot affect the report. Replaying every branch of §954 and every early case of §1009 is outside this driver. Their records are in [tranche 108](tranche108-external.log) and [tranche 111](tranche111-external.log).

[cores113.py](cores113.py) generates the slope-seven inputs for 19/41. The drivers [shrink113.cpp](shrink113.cpp) and [quick113.cpp](quick113.cpp) share the deletion and score tests. The second uses pivoting and caches only requested independence numbers. They must agree on the controls, including both positive branches. [prune113.hpp](prune113.hpp) checks the necessary clique condition. At 18/33 the direct run bypasses that condition.

[batches113.py](batches113.py) verifies the input SHA-256, row count and distinctness. For `--parts d --offset i` it emits the zero-based slice `i::d`. Omitting the offset processes every class in order. Counts use multiplicity of numbered cores and unordered lists of actual rows. They are not counts of isomorphism classes. [totals113.py](totals113.py) checks every batch size, counter order and total number of cores. To verify the saved counters alone, set `counts` to an unused absolute directory path and run

```bash
mkdir -m 700 "$counts"
awk -v dir="$counts" 'BEGIN {split("18 19 40 41 20", key)} /^q c / {i++} {print > (dir "/batch" key[i])}' tranche113-batches.log
python3 -IB totals113.py "$counts" | cmp - <(sed -n '63,69p' tranche113-external.log)
(cd "$counts" && sha256sum batch18 batch19 batch40 batch41 batch20) | cmp - <(tail -5 tranche113-external.log)
```

The [record](tranche113-external.log) combines successful component runs. The direct 18/33 run originally omitted the `candidates` column. Its value equals `minima` since all 426 went directly to the outer search. The 19/41 run split its verified stream directly by the same 128 offsets. The shell replay reproduces these formats in a single command. None of the external runs proves completeness in Lean.

## Replaying tranche 112

[Verification](../../../VERIFY-179.md#tranche-112-2027-01-01) · [Build and axiom audit](tranche112-lean.log) · [External record](tranche112-external.log) · [Proof map](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-112)

### Fresh serial build

Run from this directory. Set `scratch` to a new absolute directory in private scratch outside the checkout. Set `deps` to the absolute path of a Lean project with the same toolchain and manifest and built dependencies in `.lake/packages`. The script checks the nine package revisions. Its only project object directory is the newly created one under `scratch`. It uses the existing pinned Elan binary directly. Allow one Lean process at a time.

```bash
set -euo pipefail
umask 077
python3 -IB replay112.py "$scratch" "$deps"
```

[replay112.py](replay112.py) fixes `-M49152 --trust=0 -j1 -t0 -DwarningAsError=true -DElab.async=false`. It scans the local import closure for forbidden proof tokens, prints source digests and build measurements, then runs 32 named axiom queries and collects the transitive axioms of every constant in the 94 modules. Expected final line is `AUDITED 94 modules 2621 constants`. Compare source hashes and axiom output. Elapsed time and peak RSS vary. The log records the final successful builds during development. Its results include no objects from the predecessor.

[focus112.py](focus112.py) extracts declarations from the earlier chains. [apply112.py](apply112.py) emits the endpoint statements, the price transfer and the 131 and 132 applications. The fourteen generated modules are listed in the log. They share declaration names with the full sources. Keep this replay isolated. It omits the long copy and packet chains, takes the three raised cap-six floors as hypotheses and includes only the extension and list definitions from `RamseyWindow111`. A successful audit verifies conditional implications. It does not supply any missing finite exclusions.

### External arithmetic and 18/33 batches

Set `external` to a separate unused absolute directory outside the checkout. The existing Python, C++17 compiler and OpenMP suffice. Assertions must stay enabled.

```bash
set -euo pipefail
sed -n '3,13p' tranche112-external.log | sha256sum -c -
OMP_NUM_THREADS=3 bash replay112.sh "$external" | cmp - <(tail -n+14 tranche112-external.log)
```

[prices112.py](prices112.py) tests the nine-price identity one edge at a time and checks the scalar equality cases at minimum 94. [replay112.sh](replay112.sh) also repeats the mark graph and separation counts, regenerates the 8,652 distinct cores in their original order and checks the SHA-256 of the stream. Each case starts with three integers giving order, edge count and number of cores.

The default zero-based offsets are 0, 64, 128 and 192 modulo 256. The output lines count these classes separately. A further replay can pass distinct offsets from 0 to 255 after the scratch argument. [reverse112.py](reverse112.py) checks the first requested class in a second order. It spends the sum of the deficits from length six, with rows in increasing order of deficit. A list of seven rows with 37 entries has deficit five. This reverses the choice of lengths and reuses the subset and outer tests. The default comparison covers only 136 cores in the forward direction and 34 in both directions. No full-branch result follows.

The earlier hash lists in this file are historical. For the exact tranche 111 record use commit `6adb0a67bc56`. Several previously unbuilt proofs and the generated transfer have since been corrected.

## Replaying tranche 111

[Verification](../../../VERIFY-179.md#tranche-111-2027-01-01) · [External record](tranche111-external.log) · [Source inspection](tranche111-static.log) · [Proof map](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-111)

Run from this directory. Give each mode its own unused absolute directory in private scratch outside the checkout. The driver uses the existing Python, C++17 compiler and OpenMP. Assertions must be enabled. By default three threads share the core lists within a branch. Set `OMP_NUM_THREADS=1` for a serial external search. Neither external mode runs Lean.

```bash
set -euo pipefail
umask 077
sed -n '3,23p' tranche111-external.log | sha256sum -c -
bash replay111.sh "$quick" --quick | cmp - <(sed -n '24,45p;48,53p' tranche111-external.log)
bash replay111.sh "$full" | cmp - <(tail -n+24 tranche111-external.log)
```

* [blank111.py](blank111.py) needs the §966 inequalities. It independently tests nonpositive gaps, the selection condition at gap zero and all 13 surviving tuples. [four111.py](four111.py) uses the two matchings on each pair at blank degree four. The latter proof of 86 also uses the earlier cover through 80. See [tranche 110](#replaying-tranche-110) for that separate computation.
* [separation111.py](separation111.py) checks all choices of five distinct labels, internal edges and degree assignments at 132. Its negative control drops the complementary label from separation. [tie111.py](tie111.py) checks the costs and possible neighbor sums used in §§1007–1008.
* [quiet111.py](quiet111.py) reads the numbered cores. The digest on line 45 covers its complete standard output in both modes. Each block starts with order, edges and number of tables. Each table is a line of decimal adjacency masks, with bit zero indicating the first vertex. The last five columns of [quiet111.cpp](quiet111.cpp) count compatible five-row choices with the degree-seven column restriction, compatible short pairs after partial degree checks, completed column degrees, both load tests and all common misses. Counts include multiplicity across inner lists. The cap-six input coverage and outer exclusions need separate formal proofs.
* Quick mode runs the first five branches. Full mode adds 18/32, 19/38 and 20/45. It also runs [direct111.cpp](direct111.cpp) on 18/30 and 18/31 before the eight-branch search. This shares the inner restoration and uses a second enumeration of sixes and sevens and an explicit partner graph. Its final column tests only the one-low-column rule. All candidates already fail there.

### Isolated source check for tranche 111

**UNVERIFIED.** [apply111.py](apply111.py) imports the isolated cover and includes the body of `RamseyBlank111` once. Importing its full predecessor directly would duplicate declarations from `RamseyCover110`. The selector generates 55 files and inspects the 273-module closure rooted at `RamseyApply111`. Compare both the source record and the unchanged sparse catalogue.

```bash
ERDOS151_TRANCHE=111 bash replay106.sh "$sources" --sources 2>&1 | cmp - <(tail -n+9 tranche111-static.log)
cmp "$sources/sparse.out" <(sed -n '64,102p' tranche110-external.log)
```

With adequate memory, cgroup and disk allowance and the existing pinned dependencies on `LEAN_PATH`, the separate fresh mode uses a single worker, `-M24576`, trust zero, warnings as errors and the named and transitive axiom checks. It did not run for this tranche.

```bash
ERDOS151_TRANCHE=111 bash replay106.sh "$fresh"
```

## Replaying tranche 110

**Historical hashes.** Use commit `1be62bee3a02` for the recorded checksum of `replay106.sh`. Tranche 111 adds another source selector.

[Verification](../../../VERIFY-179.md#tranche-110-2027-01-01) · [External record](tranche110-external.log) · [Source inspection](tranche110-static.log) · [Proof map](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-110)

Run from this directory. For `full`, `sources` and `fresh` use distinct unused absolute directory names in private scratch outside the checkout. The quick replay needs no scratch argument. The two external modes share 77 data lines. The last quick line checks the stored 80-edge layouts. The full mode regenerates the complete join before checking those layouts.

```bash
set -euo pipefail
umask 077
sed -n '3,25p' tranche110-external.log | sha256sum -c -
bash replay110.sh --quick | cmp - <(sed -n '26,102p;$p' tranche110-external.log)
bash replay110.sh "$full" | cmp - <(tail -n+26 tranche110-external.log)
```

* [pockets110.py](pockets110.py) reads both 79-edge adjacency lists, row lists and integer weights from Lean. It checks the two traversals, all subrows and six deliberately invalid price tests. The enumeration through 79 is recorded in [tranche 109](tranche109-external.log).
* [blank110.py](blank110.py) uses the common triple join of [short_pockets.py](short_pockets.py) with a callback that retains every feasible number of complementary edges. Full mode writes `$full/cuts80`, one line per record, starting with the number of pair edges and followed by 26 adjacency masks. Bit zero is vertex zero. [eighty110.py](eighty110.py) checks the permutations on every adjacency bit, compares the representatives with [eighty110.txt](eighty110.txt) and searches for disjoint signatures. For the stored tables alone use `python3 -IB eighty110.py`.
* [last109.py](last109.py) now uses the single-blank exclusion for the historical column labelled `loss`. The old subtraction omitted deleted low-to-high edges. [last110.py](last110.py) starts from all 189 orbits, independently of the expense placement filter. It checks the degree-four prices and the local gains at every ordered pair through a six at 42 incidences. Both calculations use the stated cut assumptions.
* [linked110.py](linked110.py) checks the degree sum and nine-price bounds. [linkedrows110.py](linkedrows110.py) and [linkedgraph110.py](linkedgraph110.py) check all simple eight-edge inventories on the marks and reconstruct their rows. Neither enumerates residual graphs.
* [sparse110.py](sparse110.py) with `--direct` repeats the search on all maximal rows before any removals. It checks each rejected pack, the forced bits and each exhibited reference permutation. The 31 layouts here have 25 vertices. They are independent of the 31 pocket layouts on 26 vertices. The deletion search does not establish forward coverage.

### Isolated source check for tranche 110

**UNVERIFIED.** Selector 110 generates 54 files. It scans the 268-module isolated closure rooted at `RamseyCover110`. The ordered digest of the 33 sparse modules includes the filename, a null byte and the binary SHA-256 of each body in emission order. The log records the individual source hashes as well.

```bash
ERDOS151_TRANCHE=110 bash replay106.sh "$sources" --sources 2>&1 | cmp - <(tail -n+9 tranche110-static.log)
cmp "$sources/sparse.out" <(sed -n '64,102p' tranche110-external.log)
```

[endpoint132_110.py](endpoint132_110.py) supplies the 132-edge application. [apply110.py](apply110.py) isolates the weighted contact proof and the 131-edge reduction. [cover110.py](cover110.py) adds the single-blank application and the 33 numbered graphs. The generated files reuse definitions from isolated predecessors. Keep them separate from the ordinary full import chain.

For a future build with sufficient memory, disk and cgroup allowance, set the existing pinned Lean 4.35.0 dependencies on `LEAN_PATH` as in tranche 106. The following mode uses one worker, `-M24576`, trust zero, warnings as errors and the extended named and transitive axiom audit. It did not run in tranche 110.

```bash
ERDOS151_TRANCHE=110 bash replay106.sh "$fresh"
```

## Replaying tranche 109

**Historical hashes.** Use commit `c421f8fdaf0e` for byte comparisons with the 109 records and earlier source logs. Tranche 110 corrects §967 in the paper and driver, generalizes the triple join, exposes two window lemmas and retains the local expense in the earlier row bound. The original §967 inference is withdrawn. Use the tranche 110 replay for the corrected count.

[Verification](../../../VERIFY-179.md#tranche-109-2027-01-01) · [External record](tranche109-external.log) · [Source inspection](tranche109-static.log) · [Proof map](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-109)

Run in this directory with a distinct unused absolute scratch path outside the checkout for each command. No prior generated stream is required. The quick calculation uses the eighteen saved pocket outputs. The full calculation repeats the entire join, checks the previous seven-row exclusion and compares the raw multiset. The first 49 data lines are common to both. The thread count applies only to the C++ search.

```bash
set -euo pipefail
umask 077
sed -n '3,20p' tranche109-external.log | sha256sum -c -
OMP_NUM_THREADS=3 bash replay109.sh "$quick" --quick | cmp - <(sed -n '21,69p' tranche109-external.log)
OMP_NUM_THREADS=3 bash replay109.sh "$full" | cmp - <(tail -n+21 tranche109-external.log)
```

* [cores109.py](cores109.py) supplies the seven strict departures at 27/84, adds 21/52 for the **selected** 85-edge run and checks one explicit witness by a separate independent-set recurrence. [cut109.cpp](cut109.cpp) uses [replay74.cpp](replay74.cpp) for exact rows. It first discards tables with no maximal extension even without a budget. To repeat the slower 84-edge run without this optimization after either build, use `python3 -IB cores109.py | OMP_NUM_THREADS=3 "$quick/cut" --exact` and compare with lines 24–31. Zero exact lists means the minimum comparison did no additional pruning.
* [last109.py](last109.py) repeats the four-group calculation of [last108.py](last108.py), checks the four-row exclusion at 22/60 through budget 21, then tests the blank, 85-edge and corrected 86-edge restrictions with both expense units placed simultaneously. The 42 survivors are inventories up to mark permutation.
* [linked109.py](linked109.py) checks all 2,625 labelled inventories by permutation orbits and gives the comparison using the four 21/51 tables and the 22/60 table. [elementary109.py](elementary109.py) checks the alternative using a cap-five minimum degree and the five independent rows. [pairs109.py](pairs109.py) checks the degree prices and the argument using the 85-edge floor. All three use the stated marked prices at 25 and 26.
* [pockets109.py](pockets109.py) checks actual permutations from [pockets109.txt](pockets109.txt) to the two adjacency lists in [RamseyContact109](../../../lean/MathProofs/Erdos151/RamseyContact109.lean), counts every compatible family and optionally calls [short_pockets.py](short_pockets.py) with an output collector. Each line is a 26-entry adjacency list of bit masks, starting with bit zero. These counts test compatibility externally. The two Lean Boolean equalities are open.

### Isolated source check for tranche 109

**UNVERIFIED.** The following source-only run generates 18 files outside the checkout and scans the isolated import closure of 224 modules. The recorded output after line eight includes stderr. [apply109.py](apply109.py) imports the prior isolated root, the new cut arguments and the list-based spoke test. It keeps the two pocket lemmas and the private-part definition from the ordinary chain. Keep these generated files separate from that chain.

```bash
ERDOS151_TRANCHE=109 bash replay106.sh "$sources" --sources 2>&1 | cmp - <(tail -n+9 tranche109-static.log)
```

For a future fresh build with adequate resources use the pinned Lean 4.35.0 and existing manifest dependencies on `LEAN_PATH` as in tranche 106. The selector also extends the named and transitive audit. The wrapper uses one worker, `-M24576`, trust zero and warnings as errors. The following mode did not run here.

```bash
ERDOS151_TRANCHE=109 bash replay106.sh "$fresh"
```

## Replaying tranche 108

[Verification](../../../VERIFY-179.md#tranche-108-2027-01-01) · [External calculations](tranche108-external.log) · [Source inspection](tranche108-static.log) · [Open inputs](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-108)

### External calculations for §§943–962

From this directory use a new absolute path outside the checkout for each scratch directory. Set `prior` to the existing absolute output directory from [replay99.sh](replay99.sh) containing `1940.cores` and `67.g`. Their SHA-256 digests are checked by the readers. The full 26/76 enumeration takes substantially longer than the other calculations. Use the quick mode for everything except the ten branches and the associated exact budget check.

```bash
set -euo pipefail
umask 077
sha256sum {weakrows,orders,partner,twins,ring,short,last,cores,strike}108.py rows107.cpp few106.cpp few106.py cut108.cpp replay74.cpp replay108.sh
bash replay108.sh "$quick" "$prior" --quick
OMP_NUM_THREADS=4 bash replay108.sh "$full" "$prior"
```

[replay108.sh](replay108.sh) builds the small scanners serially. The OpenMP setting applies to [cut108.cpp](cut108.cpp) and defaults to one. The quick output is lines 18–92 of the record. Compare the full output to lines 18–107. The full run also writes `counts` and `trace` in scratch. The order of trace rows can vary. [strike108.py](strike108.py) sorts the rows and normalizes whitespace before hashing. All counts include multiplicities. No Lean is invoked by this script.

* [weakrows108.py](weakrows108.py) uses [rows107.cpp](rows107.cpp) with `--two-floors` and repeats the run with `--full` to disable the early test. The two sets of 38 candidates must agree entry for entry. The ordinary run of [rows107.py](rows107.py) is compared with the previous log before these checks.
* [orders108.py](orders108.py) checks sixty pair cases. [partner108.py](partner108.py) uses [few106.cpp](few106.cpp) to recover the nine full placements and count every blank contact and private edge on their surviving doubles. It checks the arithmetic of the second good row at 132.
* [twins108.py](twins108.py) tests the two triples with all private groups full under §§862 and 936, including the deletion floor at six. The graph of the low vertices, allocation of excess, assignment of high labels and private matrices are separate steps. This test uses neither of the conclusions sought at 26/76.
* [ring108.py](ring108.py) checks the degree and load arithmetic, labelled graphs of independence cap two and the nine-profile filter. [short108.py](short108.py) enumerates row lengths, spare counts and overlaps for the five profiles with 40 or 41 incidences. [last108.py](last108.py) checks the remaining inventories against a separate subset enumeration and tests simultaneous demands on the two units of expense. Its two columns of outcomes use different marked prices at order 26.
* [cores108.py](cores108.py) derives the ten branches at 26/76. The scanner retains ties, counts independent quadruples leaving at most two blanks, and separately tests seven enlarged rows on every minimum. The trace must contain every pack passing all subsets and every independent quadruple leaving at most two blanks. To repeat only the final check use `python3 -IB strike108.py "$full/counts" < "$full/trace"`. It checks the ten input counts, reconstructs the branch of each trace row and compares multiplicities before testing the 48-entry budget. On the fifteen marked placements the same driver calls [check_rows](few106.py) for six enlarged rows back to order 33. None passes pairs. The marked price of 77 applies through a six. As in earlier replays, completeness of the numbered inputs is a separate mathematical obligation.

The recorded ten-branch run counted packs and placements. Trace output was then added to the scanner. Only 18/30 and 20/44 contributed trace rows. Both were rerun with tracing and reproduced their counts. The current full command emits both kinds of record in one pass.

### Isolated Lean replay

**UNVERIFIED.** Only the source mode ran. The selector below generates seventeen isolated sources, scans an import closure of 217 modules and prints digests. It neither elaborates Lean nor checks axioms. Run each mode in its own unused absolute directory outside the checkout.

```bash
ERDOS151_TRANCHE=108 bash replay106.sh "$sources" --sources
```

[weakfinish108.py](weakfinish108.py), [orders108.py](orders108.py), [pattern108.py](pattern108.py), [ring108.py](ring108.py) and [short108.py](short108.py) supply the five new isolated applications. The last one reuses the three six-row sources, substituting the earlier isolated union lemmas for the full imports. Keep the isolated copies separate from the original chains. The source scan records the original file digests as well. When the required resources are available, use the pinned Lean 4.35.0 and manifest dependencies on `LEAN_PATH` as in tranche 106. The build uses one worker, `-M24576`, trust zero, warnings as errors and a named and transitive axiom audit.

```bash
ERDOS151_TRANCHE=108 bash replay106.sh "$fresh"
```

## Replaying tranche 107

[Verification](../../../VERIFY-179.md#tranche-107-2027-01-01) · [External evidence](tranche107-external.log) · [Source inspection](tranche107-static.log) · [Open inputs](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-107)

### External calculations for §§931–940

Run here with Python assertions enabled. Use the existing numbered `67.g` in the absolute directory `$prior` from [replay99.sh](replay99.sh). Supply a fresh absolute path `$scratch` outside the checkout. [replay107.sh](replay107.sh) builds four small scanners there using one OpenMP thread. No new 25/67 stream is needed.

```bash
set -euo pipefail
umask 077
sha256sum few107.py marks107.{py,cpp} windows107.py rows107.{py,cpp} replay107.sh
python3 -IB few107.py
bash replay107.sh "$scratch" "$prior/67.g"
```

Compare the combined standard output to the [record](tranche107-external.log) after its two header lines.

* [few107.py](few107.py) reads the cap-eight table and checks the arithmetic on three sixes, the witness charges and the nonblank spare deductions.
* [marks107.py](marks107.py) uses the smaller inputs of §730 and checks the digest of the 8,652 cores restored by [outer96.py](outer96.py) and [restore94.cpp](restore94.cpp). [marks107.cpp](marks107.cpp) runs the exact-budget subset search in [replay74.cpp](replay74.cpp) before counting quadruples on every minimum including ties. The file `24` must be empty. There must be eight branch records in `log24`.
* [windows107.py](windows107.py) scans the 26-vertex literals and uses [few106.cpp](few106.cpp) and [few106.py](few106.py) on **all** 318 placements at 25/67. It checks the stream and scanner digests, every maximal row and the larger subsets of every six passing the pair tests. All placement results depend on the previous coverage assumptions.
* [rows107.py](rows107.py) checks the inventory orbits against a separate subset enumeration and pipes 97 representatives to [rows107.cpp](rows107.cpp) twice. The second invocation uses `--full` to omit the early row pruning. Both must agree on all counts after the first test and the full twelve candidate records. Python recounts missing targets from each adjacency list. The two output digests include the records in order. These checks require the stated floors and the frozen layer conditions.

### Lean status and replay

[finish107.py](finish107.py) imports both handwritten modules and applies the isolated declarations from tranche 106. Use [replay106.sh](replay106.sh) with the selector below. The default remains the previous scope. Keep the isolated declarations separate from original declarations with the same names. Use a distinct unused absolute directory outside the checkout for each mode.

```bash
ERDOS151_TRANCHE=107 bash replay106.sh "$sources" --sources
```

**UNVERIFIED.** Only the source mode ran. It generates twelve isolated files and scans 211 modules. It does not build or audit Lean. When resources allow, use the pinned Lean 4.35.0 executable and manifest dependencies alone on `LEAN_PATH` as in tranche 106. The full mode uses a single worker at `-M24576`, trust zero and warnings as errors, followed by the named and transitive axiom audit.

```bash
ERDOS151_TRANCHE=107 bash replay106.sh "$fresh"
```

## Replaying tranche 106

[Verification](../../../VERIFY-179.md#tranche-106-2026-12-31) · [External evidence](tranche106-external.log) · [Source inspection](tranche106-static.log) · [Open inputs](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-106)

### Finite checks for Sections 917–929

Run from this directory. Set `prior` to the existing absolute directory containing the numbered `67.g` from [replay99.sh](replay99.sh) and `scratch` to an unused absolute path outside the checkout. The 66-edge literals come directly from the repository. Python assertions must be enabled. The checks write their binaries and intermediate files only in scratch.

```bash
set -euo pipefail
umask 077
mkdir "$scratch"
export TMPDIR="$scratch" OMP_NUM_THREADS=1
for driver in restore94 spokes94; do
    g++ -std=c++17 -O3 -march=native -Wall -Wextra -fopenmp "$driver.cpp" -o "$scratch/$driver"
done
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt few106.cpp -o "$scratch/scan"
b="$scratch/1830"
python3 -IB outer96.py 18 30 > "$b.in"
"$scratch/restore94" < "$b.in" > "$b.g" 2> "$b.log"
"$scratch/spokes94" --68 < "$b.g" > "$b.out" 2> "$b.cnt"
python3 -IB branch96.py "$b"
python3 -IB critical106.py "$b"
python3 -IB prices106.py
python3 -IB loss106.py
python3 -IB few106.py "$scratch/scan" "$prior/67.g"
python3 -IB charge106.py
```

* [critical106.py](critical106.py) also runs with no argument, checking the literal graphs and the reference without requiring the 18/30 replay. The prefix adds a check against the first two lists on zero-based table 300. The two graphs refute the unrestricted `Next 56` premise in the alternative of tranche 105.
* [prices106.py](prices106.py) checks every slope and degree, the pair rates, the row count and all four prior inventory minima. [loss106.py](loss106.py) counts affordable graphs on the low vertices and handles the three equality cases. [charge106.py](charge106.py) checks the truncated load, the independent triple, rounding and the four comparisons. The local example at two sixes asserts no completion.
* [few106.cpp](few106.cpp) enumerates independent quadruples and emits each placement with at most two blanks. [few106.py](few106.py) checks the 67-edge file digest, tests the four private group sizes, enumerates compatible maximal rows and checks the two-row contradiction independently on the contact graphs. The hashes following each set of counts are of the scanner output, including its last line. The scan checks the supplied families. Coverage of all numberings remains a separate obligation.

### Isolated source generation and kernel replay

Use a fresh absolute path outside the checkout for each mode of [replay106.sh](replay106.sh). The recorded run used only the following mode, which invokes no Lean process.

```bash
bash replay106.sh "$sources" --sources
```

[scope104.py](scope104.py) and the previous four generators supply nine isolated prerequisites. [result106.py](result106.py) adds the census, both endpoint applications with individual floors and the proof on the doubles. [weak106.py](weak106.py) uses the charge at eights in the 131 comparison. It retains the small-graph statement `Weak106.Few` explicitly. Keep these isolated declarations separate from original modules that use the same names.

For a future full run use the pinned Lean 4.35.0 executable with only its existing manifest dependencies on `LEAN_PATH`. The driver runs one worker at `-M24576 --trust=0 -j1 -t0 -DwarningAsError=true -DElab.async=false` and calls [audit101.py](audit101.py) with 28 named declarations and the full import list. On nibbles defer under memory or disk pressure. A full run needs a different scratch directory from the source inspection.

```bash
export LEAN=/absolute/path/to/lean
export LEAN_PATH=/path/to/mathlib/.lake/build/lib/lean:...
bash replay106.sh "$fresh"
```

**UNVERIFIED.** Generating 11 isolated sources, listing 208 modules and checking forbidden tokens establish no kernel or axiom result. The tranche 105 audit applies only to its own scope.

## Replaying tranche 105

[Verification](../../../VERIFY-179.md#tranche-105-2026-12-31) · [Kernel log](tranche105-lean.log) · [Map counts](tranche105-stream.log) · [Three-blank comparison](tranche105-linked.log)

Run commands from this directory. For an isolated Lean replay supply the existing pinned executable, the manifest dependencies alone on `LEAN_PATH` and an unused absolute scratch path outside the checkout.

```bash
export LEAN=/absolute/path/to/lean
export LEAN_PATH=/path/to/mathlib/.lake/build/lib/lean:...
bash replay105.sh "$fresh"
```

[replay105.sh](replay105.sh) regenerates the five isolated prerequisites with [scope104.py](scope104.py), the previous reductions with [four104.py](four104.py) and the new applications with [four105.py](four105.py), [ledger105.py](ledger105.py) and [reduced105.py](reduced105.py). These isolated files redeclare names and must be kept separate from the original chains. The driver builds the complete 202-module local closure in dependency order with one worker, `-M24576`, trust zero and warnings as errors, then checks axioms. The recorded incremental run used 173 matching dependencies and 29 fresh builds. The drivers require assertions. No 25/67 graph stream is needed for these conditional implications.

### Second comparison on the copy stream

Use the streams in `$prior` from [replay99.sh](replay99.sh) and the files `14.g` and `layouts` in `$original` from [replay100.sh](replay100.sh). The paths below are absolute, with a fresh private `$ties` outside the checkout. Do not mix the two code families. The default stream retains its original digest.

```bash
set -euo pipefail
umask 077
mkdir "$ties"
export TMPDIR="$ties" OMP_NUM_THREADS=1
g++ -O3 -std=c++17 -march=native -fopenmp -Wall -Wextra -Werror maps100.cpp -o "$ties/maps"
g++ -O3 -std=c++17 -march=native -Wall -Wextra -Werror decode100.cpp -o "$ties/decode"
cp "$original/14.g" "$ties/14.g"
for n in 19 25; do
    "$ties/maps" "$n" "$prior/67.in" "$ties/14.g" "$prior/1940.cores" "$prior/67.g" --ties \
        < "$original/layouts" > "$ties/$n.codes"
done
python3 -IB stream100.py "$ties" "$prior" --ties
python3 -IB decode100.py "$ties" "$prior" --ties | "$ties/decode" --ties
python3 -IB decode100.py "$original" "$prior" | "$ties/decode"
```

[maps100.cpp](maps100.cpp) retains all cheapest ties at the original minimum. [stream100.py](stream100.py) generates sources in memory by default. The [extractor](decode100.py) and [decoder](decode100.cpp) read the emitted literals, recover the rows by inverse permutation, check both scores in tied mode, verify interval boundaries, strict list order and target coverage, and compare branch counts. This checks the recorded maps externally. It cannot establish that every completion passing the comparisons was recorded. The revised stream's 36,530 modules have no full kernel replay.

### Comparing the 25-vertex placements

With an existing private `$scratch` outside the checkout, use the same `$prior/67.g` as above. The 66-edge tables come from [linked104.py](linked104.py).

```bash
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt linked104.cpp -o "$scratch/linked104"
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt -mavx2 linked105.cpp -o "$scratch/linked105"
python3 -IB linked105.py "$scratch/linked105" "$scratch/linked104" "$prior/67.g"
```

[linked105.py](linked105.py) explains the assumptions and equations in §§914–915. It checks both placement digests, reconstructs the earlier projected records and compares the hashes of the two inputs to §903. [linked105.cpp](linked105.cpp) keeps all permutations of tied groups. The row search admits a table conservatively on a compatible diagonal or after 4,500 recursive calls. Each surviving placement needs sufficient compatible savings and a feasible private-edge interval. Pass the strengthened bounds through [linked104.cpp](linked104.cpp) and expect zero survivors for each profile. These are external necessary-condition checks under the preceding cut, numbering and placement assumptions.

## Replaying tranche 104

[Verification](../../../VERIFY-179.md#tranche-104-2026-12-31) · [Kernel log](tranche104-lean.log) · [External log](tranche104-linked.log)

Run [replay104.sh](replay104.sh) from this directory with an existing Lean 4.35.0, the manifest dependencies alone on `LEAN_PATH`, a new absolute scratch path outside the checkout and the tranche 99 stream `67.g`. The input digest is checked. The script uses a single worker, trust level zero, warnings as errors and `-M24576`. It writes no objects into the checkout. The recorded incremental build used 174 matching dependencies from tranche 103. The driver for a fresh directory includes those dependencies.

```bash
export LEAN=/absolute/path/to/lean
export LEAN_PATH=/path/to/mathlib/.lake/build/lib/lean:...
bash replay104.sh "$fresh" "$prior/67.g"
```

* [paint104.py](paint104.py) uses the same row and signature source as [cut104.py](cut104.py) and the colour option of [stream100.py](stream100.py). It checks [the witness](paint104.json) for ordinary table 192000. Each node records a list of colours, the increasing zero-based indices of the exceptions and a child per exception. At target k, colours 0 through k − 2 are ordinary and k − 1 marks exceptions. Each child uses the subsequence disjoint from that exception in the parent order. The emitter replaces the exceptional indices with literal signatures. Lean checks coverage, within-class intersections and the branches on the actual subsequences. The witness was found by local search. Replaying it requires no solver.
* [page104.py](page104.py) emits thirteen proof modules and the final `RamseyOut100P25553` for the zero-based indices 613272 through 613284. [page104.jsonl](page104.jsonl) has one tree in stream order per line. [RamseyColumns104](../../../lean/MathProofs/Erdos151/RamseyColumns104.lean) checks the unions and the intersections for each row from the 25 columns. The default page is compared before emission. Keep this replacement separate from the default module of the same name.
* The alternative `cut104.py` command emits a blockwise matrix comparison and a list-backed lookup search. The generic identities are included in the replay. Neither the matrix decision nor the lookup search is claimed for a real table. The witness route bypasses both.
* [scope104.py](scope104.py) regenerates the five prerequisites from [focus103.py](focus103.py), scans the local import closure and lists it for the build and audit. [four104.py](four104.py) keeps the hypotheses of the four tests, adding the derived bounds to the reduced cases. Keep the generated files isolated from the original chains which declare the same names. The conclusions are conditional.
* For the independent external check of §§901–903 use a private scratch directory, assertions enabled and an existing compiler supporting C++20 and POPCNT. [linked104.py](linked104.py) explains the bounds and invokes [linked104.cpp](linked104.cpp) against the 25/66 tables and the same 25/67 stream.

```bash
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt linked104.cpp -o "$scratch/linked104"
python3 -IB linked104.py "$scratch/linked104" "$prior/67.g"
```

The external check counts 401 and 210 inventories after the separate row minima. One common allocation leaves 308 and 175 inventories under the earlier external hypotheses. None of these counts proves existence of a graph.

The [external search](palette104.cpp) starts with every position uncoloured. A move assigns one position and displaces every conflicting neighbour of that colour. Each uncoloured position costs the order plus its degree in the disjointness graph. A temporary ban discourages immediate reversals. The best partial assignment supplies the exceptions, with a recursive call on each disjoint subsequence. The fixed seed reproduces the checked-in witness on this toolchain. [palette104.py](palette104.py) rechecks every proposed assignment against the signatures. It also covers the thirteen ordinary tables of page 25553 externally. See [the search log](tranche104-palette.log).

```bash
g++ -std=c++20 -O3 -Wall -Wextra -Werror palette104.cpp -o "$scratch/palette104"
python3 -IB palette104.py "$scratch/palette104" "$prior/67.g"
```

## Replaying tranche 103

[Verification](../../../VERIFY-179.md#tranche-103-2026-12-31) · [Kernel log](tranche103-lean.log) · [External replay](tranche103-external.log)

[replay103.sh](replay103.sh) uses an existing Lean 4.35.0 and the package objects of the pinned manifest. Put only those dependencies on `LEAN_PATH`, supply a **new absolute scratch path outside the checkout**, the directory holding the tranche 99 streams `67.g` and `1940.cores` and the directory holding the tranche 100 streams `19.codes` and `25.codes`. The scripts check their digests. Run from this directory.

```bash
export LEAN=/absolute/path/to/lean
export LEAN_PATH=/path/to/mathlib/.lake/build/lib/lean:...
bash replay103.sh "$fresh" "$prior" "$codes"
```

The script builds serially at trust level zero with warnings as errors and a 24 GiB cap. A fresh run starts with the full non-Seed100 framework. The recorded run continued the 159 framework objects and one colour module from tranche 102 after checking the source digests. See the kernel log for the exact split. The scratch build must stay isolated. Some generated modules use the same declaration names as the full import chain.

* [color103.py](color103.py) checks pages 0, 34, 1354 and 25553 of `stream100.py --color --page N` and emits the synthetic decisions and the five positive layouts. The page option uses only `67.g` and `guards100.txt`. Omitting `--color` and `--page` preserves the historical default stream.
* [focus103.py](focus103.py) reads the ordinary generated copy root and selected definitions and proofs in this checkout. The staged implication takes ten pairs of coverage and image hypotheses. It replays the independent domination proof and the small part of Seed100 on a shorter import chain. For the last ten blocks it selects the shortest theorem text in each block. These ten intervals do not provide full coverage.
* [endpoint103.py](endpoint103.py) and [sparse103.py](sparse103.py) keep the predicates of the long tests, including their earlier filters. The reduction to nineteen profiles uses [RamseyParity103](../../../lean/MathProofs/Erdos151/RamseyParity103.lean). [integer103.py](integer103.py) reads [contacts132.json](contacts132.json) and the original ordered systems from [contacts132.py](contacts132.py). The resulting inequalities are hypotheses about graph counts. Only their integer contradictions and their implications are checked here.
* [linked103.py](linked103.py) tests the inequalities of §§887–889 on inventories after §879. This is an external filter subject to the earlier placement and common-neighbor conditions.

The run writes only the root of the default 37,614-module stream, the isolated generated sources, objects and logs in scratch. It does not check a real ordinary colour decision or build the full copy stage or original bridge, contact and endpoint imports.

[Tranche 102](../../../VERIFY-179.md#tranche-102-2026-12-31) · [The colour-bounded spoke search](#the-colour-bounded-spoke-search) · [Build log](tranche102-lean.log) · [Node counts](tranche102-nodes.log)

[Tranche 101](../../../VERIFY-179.md#tranche-101-2026-12-31) · [Kernel checks of the copy framework](#kernel-checks-of-the-copy-framework) · [Build log](tranche101-lean.log)

[Tranche 100](../../../VERIFY-179.md#tranche-100-2026-12-30) · [Numberings and reserved rows](#numberings-and-reserved-rows) · [External log](tranche100-external.log)

## The colour-bounded spoke search

[Tranche 102](../../../VERIFY-179.md#tranche-102-2026-12-31) · [Build log and axiom audit](tranche102-lean.log) · [Node counts](tranche102-nodes.log) · [Proof map](../../../lean/docs/erdos151-h13.md#tranche-102--the-colour-bounded-spoke-search--verified--its-kernel-cost-unverified)

[replay102.sh](replay102.sh) rebuilds the framework closure of tranche 101 without the Seed100 blocks with one worker, then builds and audits [RamseyColor102](../../../lean/MathProofs/Erdos151/RamseyColor102.lean), then counts the nodes of the three searches. It takes a new private scratch directory outside the checkout and the directory holding `67.g` of [replay99.sh](replay99.sh). Set `LEAN_PATH` as for [replay101.sh](replay101.sh). Every lean call uses `--trust=0 -j1 -t0 -M24576 -DwarningAsError=true -DElab.async=false`. Nothing is installed or fetched. One lean process runs at a time.

```bash
export LEAN_PATH=/path/to/packages/mathlib/.lake/build/lib/lean:...
bash replay102.sh "$fresh" "$prior"
```

* [build101.py](build101.py) with `--workers 1` builds the 189 modules of [closure101.py](closure101.py) for the ten tranche 99–100 roots minus the Seed100 modules, then `RamseyColor102`. Tranche 102 built the first 159 framework modules and the new module; the remaining 30 were not built. [audit101.py](audit101.py) imports `RamseyColor102`, prints the axioms of eight named declarations and applies `collectAxioms` to each of its 103 constants.
* `RamseyColor102` keeps the signatures of `spokeSignatures k g`. Two positions are adjacent when each disjointness mask contains the other; `masksOf` builds the masks in list order. `grow` builds one colour class from the highest remaining candidate and drops its neighbours from the candidates, `sort` runs the classes in increasing colour order and returns the list beginning with the highest colour, `scan` ends a branch when the wanted clique size exceeds the colour at the head and otherwise follows the neighbours of the head with `noClique` for a clique of size one less. Fuel only produces `none`. `noClique_sound`, `excludes_of_noPack` and `spokeCheck_of_color` are the verified theorems; the last states `spokeCheck' k d g = true → spokeCheck k d g = true`.
* [color102.py](color102.py) replicates `rows`, `signatureAt` and `excludes`, the bit-mask form with the same branching order, and the colour-bounded search in Python with assertions on. On the 24 tables of the first cut page and every 12,000th table it asserts that every table has nonzero signatures and passes all three, and prints the filter steps, the scanned positions, the calls and scan steps of the new search and the colouring steps. It reads `67.g` by digest, runs no Lean and proves nothing.
* Not done: no decision of `spokeCheck'` on a real table ran in the kernel, so the kernel time and memory of a colour-bounded certificate are UNVERIFIED. [stream100.py](stream100.py) still emits the old certificates; a page proving `Settled g` from `spokeCheck_of_color` was not generated.

## Kernel checks of the copy framework

[Tranche 101](../../../VERIFY-179.md#tranche-101-2026-12-31) · [Build log and axiom audit](tranche101-lean.log) · [Proof map](../../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-101)

[replay101.sh](replay101.sh) runs the Lean checks of §§880–883 on a host with the pinned toolchain. It takes the two stream directories of [replay100.sh](replay100.sh) and a new private scratch directory outside the checkout. Set `LEAN_PATH` to the object tree of the manifest revision `56a005855ea17e0b0958f73ec801ae140b0a1679` of Mathlib on toolchain 4.35.0, with its dependencies, and nothing else. The script puts the private object tree first. Nothing is installed or fetched. Use `WORKERS` to set the number of parallel lean processes; the default is two.

```bash
export LEAN_PATH=/path/to/packages/mathlib/.lake/build/lib/lean:...
bash replay101.sh "$prior" "$data" "$fresh"
```

Every lean call uses `--trust=0 -j1 -t0 -M24576 -DwarningAsError=true -DElab.async=false`. The lane cap is not lowered. A run stopped by a lane limit is reported as a failure.

* [closure101.py](closure101.py) lists the local import closure of the ten hand-written roots in dependency order: 206 modules. [build101.py](build101.py) builds a list of stems in that order with at most `WORKERS` processes, each writing its object and one JSON record with elapsed seconds, peak resident memory and the source digest into the scratch directory. Built modules whose record matches the source are reused; a failed module blocks its dependents.
* The script then builds the 173 table modules of the 19/40 family and one interval page as a measurement. On the tranche host the table modules took 4,514 seconds in all and the page 1,461.9 seconds at 11,348,204 KiB. The remaining 943 pages at 19/40 and the 25/67 stage are not attempted: the first cut page `RamseyOut100P0` was stopped by the lane after 952.5 seconds at 8.0 GiB and completed nothing.
* [audit101.py](audit101.py) imports every built module, prints the axioms of named declarations and applies `collectAxioms` to each constant of every listed module. The audit passes only when `propext`, `Classical.choice` and `Quot.sound` are the only axioms and the `AUDITED` line is printed.

The log records the source digests, elapsed seconds and peak resident set of every fresh build. On the tranche host the load average was near 38 on 16 cores; the elapsed times are not a measure of the work.

## Numberings and reserved rows

[replay100.sh](replay100.sh) collects the individual commands used for §§864–879. It takes two absolute paths, the directory containing four prior streams and a new private scratch directory. It checks the prior digests before use and creates no Lean build tree. Use assertion-enabled Python 3.12 and C++17 with OpenMP. From this directory run

```bash
bash replay100.sh "$prior" "$fresh"
```

The four files are `67.in`, `67.counts`, `67.g` and `1940.cores` from [replay99.sh](replay99.sh). To regenerate just these from the checked-in sources in an empty private directory, set `checks` to the absolute path of this directory and run

```bash
export TMPDIR="$PWD" OMP_NUM_THREADS=4
g++ -O3 -std=c++17 -march=native -fopenmp -Wall -Wextra -Werror "$checks/restore94.cpp" -o restore94
python3 -IB "$checks/seeds94.py" >67.in
./restore94 <67.in >67.g 2>67.counts
python3 -IB "$checks/outer96.py" 19 40 >1940.in
./restore94 --cores <1940.in >1940.cores 2>1940.corelog
```

### What the replay checks

* [seed100.py](seed100.py) regenerates and compares fourteen Lean modules, with 807 smaller maps and the 45,917 lists at 14/23. It checks the exact order of the 1,588 outputs against the digest obtained from the older slope-eight window. [raw100.py](raw100.py) decodes 544,962 maps in the three transformed covers, including the serialized local indices.
* [maps100.cpp](maps100.cpp) matches all minimum roots to the input numberings. The five layout indices are replaced by their proved numberings before computing the maps. It checks every permutation and all adjacencies. [decode100.py](decode100.py) and [decode100.cpp](decode100.cpp) read the emitted numerals back, including the low ten bits indexing the local target. They reconstruct the row lists, check the target graph conditions and root comparison, verify interval continuity and ordering, and compare with the earlier forward minimum count separately on every branch. This uses the earlier forward enumeration for exhaustiveness.
* [pairs100.cpp](pairs100.cpp) enumerates maximal rows on all 613,285 tables and uses the full pool for each of 3,362 reservations. [guards100.py](guards100.py) without flags rebuilds the 454 tables with compatible lists on the nonempty tags and uses the C++ verdicts on the others. The `--full` option in the replay rebuilds all 2,639 exceptional tables by direct independent-set enumeration. Both produce [guards100.txt](guards100.txt). A line gives the zero-based table index, then either `layout` and its index, or `ban` and the reserved row masks followed by `test` and zero or one independent six in the original table numbering.
* [contact100.py](contact100.py) checks the allowed neighborhoods in the Lean source, recurses on uncovered targets, then enumerates independent subsets through size seven without that recursion.
* [endpoint100.py](endpoint100.py) counts independent quadruples on 25/65 and the two exceptions at 25/66 and checks the four gain comparisons. [triples100.py](triples100.py) takes the §730 stream from [endpoint95cuts.py](endpoint95cuts.py). It checks all independent quadruples on the 24/56 and 24/57 tables, then the 3,591 inventories and all 422 private assignments. The equality of the load on each private group to twice its size is essential. [linked100.py](linked100.py) tests the subset inequalities in §878. [bounds100.py](bounds100.py) independently checks the nineteen-profile partition and the incompatibility of the proposed upper and lower numerical bounds. The graph estimates and their dependencies remain external.

### Generating the copy proof

The default [stream100.py](stream100.py) pass checks dependency order, uniqueness of module names, use of all targets and absence of prohibited proof shortcuts, and hashes the source without saving it. The digest covers the UTF-8 stem followed by LF followed by the UTF-8 module text, in emission order. For inspection after a replay use

```bash
python3 -IB stream100.py "$fresh" "$prior" --module RamseyCopy100
```

The optional `--write` takes a new absolute directory outside the checkout. This would produce 37,614 modules totaling 415,051,762 source bytes. The dry run here created no such tree. The proposed root imports earlier sources plus the generated families and interval proofs. The independent decoder validates finite data. Only successful Lean compilation and a fresh axiom audit could establish formal coverage. Tranche 101 completed the first such compilation for the framework, the 19/40 tables and one interval page; see [the preceding section](#kernel-checks-of-the-copy-framework). The remaining generated modules are **UNVERIFIED**.

## Previous tranche links

[Tranche 99](../../../VERIFY-179.md#tranche-99-2026-12-30) · [Unrestricted copy test and high branches](#unrestricted-copy-test-and-high-branches) · [External log](tranche99-external.log)

[Tranche 98](../../../VERIFY-179.md#tranche-98-2026-12-30) · [Order-free proof](#replaying-the-order-free-proof) · [Layouts](#the-five-layouts-and-a-negative-sample) · [Last spoke](#a-last-spoke-on-the-two-remaining-branches)

[Tranche 97](../../../VERIFY-179.md#tranche-97-2026-12-30) · [Budget certificates](#price-certificates-and-spanning-maps) · [18/33](#completing-the-1833-stream) · [19/40](#all-minimum-roots-at-1940) · [25/67](#fewer-maximal-rows-on-four-of-the-five-layouts)

[Tranche 96](../../../VERIFY-179.md#tranche-96-2026-12-30) · [Four earlier streams](#four-more-branches-at-2568) · [Row intervals](#first-row-intervals-at-1938-and-2045) · [Score 76](#the-two-branches-at-score-76) · [Partial samples](#the-four-higher-score-samples)

Run the Python 3 checks with assertions enabled. The initial thirteen are listed here. See also the [tranche 35 checks](#active-vertices-and-four-marks), the [tranche 36 checks](#prescribed-stars-and-six-rows), the [tranche 37 checks](#two-centers-and-blank-contacts), the [tranche 38 checks](#row-masks-rooted-cuts-and-endpoint-lists), the [tranche 39 checks](#sixteen-vertices-and-focused-coverage), the [tranche 40 checks](#checking-coverage-from-the-emitted-masks), the [tranche 41 checks](#cutoff-23-and-upper-budgets), the [tranche 42 checks](#the-73-edge-family-and-the-126-edge-threshold), the [tranche 43 checks](#order-61-and-the-60-vertex-witness), the [tranche 44 checks](#five-blanks-and-four-cliques), the [tranche 45 checks](#two-low-degrees-and-vertex-restoration), the [tranche 46 checks](#cut-tables-and-block-restoration), the [tranche 47 checks](#screened-cuts-and-eight-blanks), the [tranche 48 checks](#walks-and-singleton-counts), the [tranche 49 checks](#degree-deficits-and-triple-contacts), the [tranche 50 checks](#intervals-and-the-126-edge-floor), the [tranche 51 checks](#four-pockets-and-the-order-22-minimum), the [tranche 52 checks](#numbering-batches-and-eight-blanks), the [tranche 53 checks](#opposite-cuts-and-forty-incidences), the [tranche 54 checks](#adjacent-leaves-and-five-triples), the [tranche 56 checks](#four-units-and-opposite-marks), the [tranche 57 checks](#two-triples-and-seven-doubles), the [tranche 58 checks](#six-blanks-force-forty-incidences), the [tranche 59 checks](#degree-deficits-at-39-incidences), the [tranche 60 checks](#two-partitions-of-the-six-marks), the [tranche 61 checks](#private-groups-at-seven-and-eight-blanks), the [tranche 62 checks](#row-unions-and-full-private-groups), the [tranche 63 checks](#seven-blanks-and-nineteen-private-vertices), the [tranche 64 checks](#edges-between-triples-at-40-and-41-incidences), the [tranche 65 checks](#seven-triples-and-four-restored-marks), the [tranche 66 checks](#a-repeated-pair-and-a-four-cycle), the [tranche 67 checks](#isolated-edges-and-repeated-contacts), the [tranche 68 checks](#four-spare-degrees-at-127-edges), the [tranche 69 checks](#a-matching-at-six-blanks), the [tranche 70 checks](#free-places-at-six-blanks), the [tranche 71 checks](#seven-blanks-at-forty-incidences), the [tranche 72 checks](#three-exclusions-at-forty-incidences), the [tranche 73 checks](#five-and-six-blanks-at-127-edges), the [tranche 74 checks](#contacts-at-five-and-six-blanks), the [tranche 75 checks](#five-blanks-at-39-incidences), the [tranche 76 checks](#two-exclusions-and-the-three-double-fork), the [tranche 77 checks](#five-blanks-through-128-edges), the [tranche 78 checks](#five-blanks-at-129-and-130-edges), the [tranche 79 checks](#three-full-groups-at-five-blanks), the [tranche 80 checks](#seven-blanks-at-128-edges), the [tranche 81 checks](#six-triples-at-126-edges), the [tranche 82 checks](#the-last-two-tight-cases-at-126-edges), the [tranche 83 checks](#four-rows-on-22-vertices), the [tranche 84 checks](#deletions-at-83-edges), the [tranche 85 checks](#forced-entries-at-83-edges), the [tranche 86 check](#weighted-walks-at-126-edges), the [tranche 87 check](#two-trees-on-five-triples), the [tranche 88 check](#fifteen-neighbors-for-three-sixes), the [tranche 89 checks](#six-rows-at-74-edges), the [tranche 90 checks](#two-uses-of-the-19-vertex-family), the [tranche 91 checks](#seven-rows-at-75-edges), the [tranche 92 checks](#eight-rows-at-66-edges), the [tranche 93 checks](#the-last-profile-at-132-edges), the [tranche 94 checks](#forty-incidences-and-six-sparse-exclusions), the [tranche 95 checks](#seven-rows-at-equality) and the [tranche 96 checks](#four-more-branches-at-2568). The four generators `gen_trees.py`, `double_graphs.py`, `gen_leaves.py` and `gen_cover.py` write the Lean modules of the trees, of the 352 multigraphs, of the 4497 representatives at 131 edges and of their match with all profiles, as described in the sections on Lean below. The first five checks generate the objects they inspect. The next three read literal data from the mirrored Lean sources. `label_classes.py` and `silent_classes.py` read integer witnesses and exact certificates from `label_classes.json` and `silent_classes.json`, and the edge floors from the Lean sources. The last three do the same at 131 edges and for a refinement of the alternative. None reads the research dossier. Lean checks its proofs independently.

* `python3 -IB mixed_links.py`
* `python3 -IB wagner.py`
* `python3 -IB short_rows.py`
* `python3 -IB edge_floors.py`
* `python3 -IB boundary.py`
* `python3 -IB frozen_extensions.py`
* `python3 -IB base_coverage.py`
* `python3 -IB floor_cascade.py`
* `python3 -IB label_classes.py`
* `python3 -IB silent_classes.py`
* `python3 -IB count_triples.py`
* `python3 -IB base_refutations.py`
* `python3 -IB hit_floor.py`

## Edge minima and contact counts

[Finite cross-check](edge_floors.py) · [Lean proof](../../../lean/MathProofs/Erdos151/RamseyFortyThreeEdges.lean) · [Paper, §§47–57](../paper.pdf)

The program checks all five lines of the exact-deletion table and the five slack values in the 119-edge argument. It also reproduces the counts of 22, 17 and 15 scalar triples at 132 edges. These counts impose successive necessary inequalities. They do not certify that any of the triples can occur.

Two enumerations test the combinatorial steps at order twenty.

* With three independent groups of four, renumber along two perfect matchings. The third matching is a permutation on four letters. Exactly nine choices avoid triangles, and all nine give an independent six.
* With the two squares of §53 fixed, label each side's three matching edges by the opposite middle pair they meet, or by the absence of a middle contact. Each of the four pair-to-edge assignments has two orientations. On each side the six cluster vertices still need degrees 1, 1, 2, 1, 1, 2 across to the other side. Generate every simple bipartite graph with these two degree lists, including possibilities that violate additional restrictions of the proof. Of the 34,752 labeled completions, 8,704 avoid triangles. A direct search for seven independent vertices succeeds for each of these. These counts precede any isomorphism reduction beyond the fixed numbering.

## Short rows

[Independent enumeration](short_rows.py) · [Lean classification](../../../lean/MathProofs/Erdos151/RamseyFour.lean) · [Paper, §43](../paper.pdf)

For each choice of the short mark w, enumerate every choice of the possible deficient private group, every triple away from w or none, and every set of distinct pairs of the required size. Check the incidence total and the six row lengths. For each mark on a triple, at most six vertices with that mark can have their labels contained in the triple. Compare the resulting set with the four constructions in §43, including the names of the marks.

| Pattern | Inventories for fixed w |
| --- | ---: |
| One pair omitted | 20 |
| Two pairs at w | 10 |
| All ten long pairs | 5 |
| One triple | 30 |

Both constructions give the same 65 inventories for each w. The check counts multiplicities of labels before assigning them to vertices. It tests neither the edges of Q nor existence of a valid graph. Lean proves the necessary classification independently.

## Frozen extensions of the 129-edge base

[Coverage table](../../../VERIFY-179.md#additional-frozen-certificates) · [Independent replay](frozen_extensions.py)

For each of the 23 additional inputs, start with the 34 masks from [Ramsey34](../../../lean/MathProofs/Erdos151/Ramsey34.lean) and add the specified edges. Check triangle freedom and the degree bound at each step. A pair demand requires two distinct nonadjacent vertices with no common neighbor. The initial demands conflict pairwise, so a permutation can name their marks. In the five-mark checks, start the last row empty. For a further pair try all six marks. For an independent eight-set try placing each member into each of the two specified rows, since the set must meet at least one of them. Discard a branch only when a row would contain adjacent vertices. Every final list of possible states is empty.

For a separate coverage calculation, enumerate all choices of two or three additional edges from the 13 positions, retaining triangle freedom and maximum degree eight. Compare each candidate with the corresponding certificates by simultaneous color refinement and branching on tied classes. At a discrete coloring, check the resulting bijection on every neighborhood. The counts are for sets of added edges on this fixed vertex numbering. At 131 edges the eleven certificates match 54 of 66 candidates. At 132 the twelve certificates match 66 of 166. These counts refer to the original 23 certificates alone.

[Base coverage](base_coverage.py) replays the 30 further proofs with ordinary sets and the actual degree at each vertex. It reconstructs all 15 initial choices up to permutation for the largest tree. An independent eight-set must meet at least one of each two distinct marks. Every closed neighborhood must meet every mark. A binary split considers both possible answers about one incidence. A pair demand tries all viable names including one fresh name if available. Closed branches are checked against these rules.

The script verifies the six permutations on all neighborhoods of the base and applies them to the 53 representatives. Their images give exactly the 66 and 166 admissible sets of extra edges. The corresponding Lean coverage proofs are independent of both Python programs. This still leaves the graphs without a spanning copy of the base.

## Mixed links at order 63

[Mixed proof](../../../research/erdos151-order63-complete/MIXED_FINISH.md) · [Independent enumeration](mixed_links.py)

Deleting the last vertex preserves triangle freedom and the upper degree bound four. From a smaller representative we try each independent neighborhood of at most four vertices with spare degree. We drop a graph if even reaching order ten would leave a degree below two. To identify isomorphic outputs, refine a partition by the number of neighbors in each cell and branch over individualizations in a smallest nonsingleton cell. Equal open neighborhoods allow swapping the corresponding vertices. Taking the minimum adjacency word over the remaining branches gives the same representative for isomorphic inputs. Equal words exhibit an isomorphism.

For a link at b, mark x by its F-codegree with b, which equals its degree in the link. Degrees two, three and four are low, middle and high. The dossier's deletion arguments forbid two configurations.

* Two nonadjacent high marks and a third vertex nonadjacent to both.
* An independent four-set containing a high mark and another high or middle mark, where every pair touches a high mark or has a shared link neighbor. Under the ambient codegree cap and K₄ exclusion, every such pair is also an ambient nonedge.

| Link order | Generated | Passing both tests | Negative deficit |
| ---: | ---: | ---: | ---: |
| 8 | 71 | 44 | 0 |
| 9 | 305 | 122 | 2 |
| 10 | 1,853 | 392 | 0 |

The two negative links each have one high mark and no lows. At orders nine and ten, a link containing a high mark adjacent to three or more lows has deficit strictly greater than the number of such marks. To turn this into the Lean capacity condition one still needs the overlap argument. A source has four middle neighbors at its high mark. At the receiving endpoint their other neighbor sets are nonempty and pairwise disjoint. These sets lie outside the sending mark and its four neighbors because the link is triangle-free. At order eight there are only three available places, which is impossible. At orders nine and ten there are at most five, so at least three sets must be singletons. Each incoming charge thus identifies a distinct high mark with at least three low neighbors. The checked strict bound on their number would then give capacity.

In the balanced links, mark a chosen high vertex in every way. The ten resulting objects give 100 ordered pairs. The dossier identifies a pair with its reversal, giving 55 pairs including self-pairs and 1,320 matchings. Here both orientations are tested. Match the four common vertices in all 24 ways. Reject a pair of middle vertices on either side only when their non-root neighborhoods on the opposite side intersect. Of 2,400 matchings, 64 survive, distributed across four ordered pairs, with one link type. Every surviving matching has exactly one vertex low on both sides. The two low vertices within the surviving link are nonadjacent. The checker compares this link to the specific drawing on page 9.

## Locally Wagner cores

[Order-63 argument](../../../research/erdos151-order63-complete/PROOF.md) · [Rooted square argument](../../../research/erdos151-h13-remaining/SQUARE34.md) · [Independent enumeration](wagner.py)

The dossier credits the [earlier locally Wagner classification](https://erdosproblemaday.com/day/151-k10-the-core-is-locally-wagner). This check uses a distance-two construction. It needs neither a graph-order cutoff nor a uniqueness assertion for a cone over a square.

Choose an active vertex p. Its eight neighbors induce W, the cycle on 0,…,7 with opposite chords. Every vertex y at distance two gives a nonempty mask B of neighbors in W. For x in B, consider the link at x, labeling p by 0. The three W-neighbors of x occupy positions 1, 4 and 7 in some order. Each remaining position has a different set of neighbors among those three positions. Two sets have size one and two have size two. These sets are precisely the possible intersections of B with the W-neighborhood of x. Thus two masked vertices cannot have identical masks.

Exactly 90 masks pass this size test. At each x demand two witnesses of each size. For each of the 12 edges of W demand two masks containing it, since that edge has three common neighbors, one of them p. For each pair of masks intersect the allowable adjacency decisions over their shared positions x, trying all six labelings of the three W-neighbors. Disjoint masks impose no decision. Reject incompatible pairs. At any unmet demand, every completion has a first remaining contributing mask in numerical order. Branch on that mask and remove earlier contributors only from that branch. This gives 4,510 distinct covers.

Keep forced edges and forced nonedges separately. At a vertex with s known neighbors compare their induced partial graph with the first s positions of all 2,520 labeled Wagner graphs. These include every placement because all permutations were used. Discard an empty domain. Otherwise decide only pairs on which all remaining graphs agree. A vertex with eight neighbors is saturated. Repeat to stability.

* **4,505** covers contradict these necessary conditions.
* **Two** have a completely decided graph on 17 vertices, with the eight vertices at distance two each of degree seven. They induce a connected cubic graph which is not Wagner. A further neighbor z of any one of them must lie outside this ball. The edge to z needs three common neighbors, none in W. This forces z adjacent to all three of that vertex's neighbors in the outer layer. By connectedness and the unique missing neighbor at each vertex, z must see the entire outer layer. It would have a non-Wagner link.
* **Three** covers are saturated throughout, giving two labeled graphs on 17 vertices and one on 21. No other vertex can lie in the root component. The supplied binary color strings index edges in lexicographic order. The checker verifies every link, the string length and both colors on every triangle. Each component therefore admits a good coloring. This excludes the locally Wagner alternative for a minimal noncolorable core.

For the order-64 square calculation, a rotation puts the chosen square at positions 0, 1, 4, 5. An additional cone must have mask 51, since no larger admissible mask contains it. There are **1,361** such covers. The deleted core vertices are the square, p and every masked vertex touching the square. A witness outside this set must lose at least five neighbors into it. At each anchor the witness is either a retained neighbor or a forced nonneighbor joined by a known two-edge path. In the second case an ambient edge would violate the assumed equality of ambient and core codegrees on the path. There are 1,342 direct witnesses. Propagation using only saturated links rejects 18 further covers and produces a witness in the last one. The ambient justification of the deletion and the residual transfer are distinct from this finite calculation.

## Endpoint counts

[Arithmetic check](boundary.py) · [Lean reduction](../../../lean/MathProofs/Erdos151/RamseyBoundary.lean) · [Paper, §§58–65](../paper.pdf)

The new check enumerates histograms for the 26-vertex graph at 70 edges. It subtracts the least possible costs of all second deletions from the available sum. Spending each remaining unit on one of the two tight degrees leaves at least 14 tight cuts across each of the 43 histograms. The orientation check independently compares the two residual edge counts. There are 33 ordered choices of the smaller edge count and the two incidence totals after requiring 120–130 edges at the chosen end.

The five-blank check distributes at most 36 incidences among the six private groups and doubles, then tries every subset of silent partners. The six-blank check reserves one whole smaller row. A silent pair can survive the numerical budget in 99 combinations of costs and indices, all of which fail the final full-row inequality at 36 incidences. The seven-blank check varies the internal degree sum and private costs. It finds no silent double and leaves at most two incidences to doubles. The last check independently lists the 13 remaining triples at 132 edges. These are tests of the inequalities alone. Graph existence and nonexistence outside the proved cases remain open.

### Two smaller groups

Run `python3 -IB partners.py` to check the additional exclusion in [§§68–71](../paper.pdf). At (t,p,s) = (5,22,36) the smaller groups are named 0 and 1. There are 82 possible multisets of pairs with the required row lengths and multiplicity limits. Distributing the blank contacts leaves 285,064 budgets before pricing the edges between private groups. None passes the degree inequalities. The last step lists the twelve remaining triples at 132 edges. The earlier `boundary.py` check stops one exclusion earlier. Lean proves the exclusion separately in [RamseyPartnerTests](../../../lean/MathProofs/Erdos151/RamseyPartnerTests.lean).

## Floor cascade

[Arithmetic check](floor_cascade.py) · [Lean floors](../../../lean/MathProofs/Erdos151/RamseyEdges.lean) · [Lean improvements](../../../lean/MathProofs/Erdos151/RamseyFortyThreeEdges.lean)

Lean proves at least 119 edges on 34 vertices, which excludes 118. This check reads the floor tables, cutoffs and separately proved floors from the Lean sources. It repeats the neighborhood-deletion averaging that `checkLine` certifies. The tables alone give 118, and the proved floors of 70 edges at 26 vertices and 78 at 27 give 119, as in `Thin.no118`.

[RamseyFifty](../../../lean/MathProofs/Erdos151/RamseyFifty.lean) raises the 21-vertex floor to 50. The script recomputes the eight lifted bounds of §87 and five counts of tight cuts. With these bounds, the 44-edge floor on 20 vertices alone would give 121 edges on 34 vertices. The script also checks the earlier pairs of sufficient hypotheses. [RamseyCutFloors](../../../lean/MathProofs/Erdos151/RamseyCutFloors.lean) proves the single-floor implication independently of the script.

## Limits of label-class counts

[Exact check](label_classes.py) · [Witnesses](label_classes.json) · [Lean inventory](../../../lean/MathProofs/Erdos151/RamseyPartnerTests.lean) · [Paper, §§60–72](../paper.pdf)

Count the residual vertices carrying each set of marks, and treat the numbers of edges between two such classes and inside the blanks as unknowns. The check states necessary conditions on these numbers: the edge total, the degree caps, disjoint labels at adjacent vertices, and Lean's cutoffs and edge floors for the vertices with labels inside each of the 64 sets of marks, together with those marks. It adds the blank contacts at private groups, the edges between two private groups, a blank neighbor for each double with fourteen vertices in its graph, and a neighbor in every other row at each vertex. For short rows it adds the degree sum of at least 38 and the orientation bound. Each witness is a list of nonnegative integers satisfying every condition exactly.

* At 132 edges each of the twelve remaining triples has a label configuration satisfying `PartnerInventory`, conjunct by conjunct, with a witness.
* Each of the four short patterns of §43 has a witness at every order from 120 to 130 edges.
* Witnesses also exist for (5,23,36), (5,23,37) and (5,22,36) at 132 edges and for (4,24,36) at 133. Lean excludes these four by the five-blank and four-blank arguments, which follow single blanks and doubles. Each configuration satisfies every other conjunct.

These counts alone therefore cannot close any open field, and they do not recover all the exclusions already proved. A witness is not a graph and says nothing about realizability. A further exclusion needs structure at single vertices, as in §§60–71, or a search over graphs. The next section adds one such condition.

## One alternative at each class

[Exact check](silent_classes.py) · [Certificates and witnesses](silent_classes.json) · [Lean group sizes](../../../lean/MathProofs/Erdos151/RamseyTwinRows.lean) · [Paper, §§60–72](../paper.pdf)

Take a class of residual vertices with the same nonempty label. Either every member has a blank neighbor, or some member z has none. In the second case z has no neighbor among the vertices whose labels lie inside its own, since each of those labels meets the label of z. Every independent set of the other vertices extends by z, so the others have independence number at most two more than the size of the label. The check adds this alternative to every condition of the previous section. Either at least one edge per member joins the class to the blanks, or the vertices other than z with labels inside the label meet Lean's cutoff and edge floor for independence number two more than the label size. Since z is isolated among them, the floor also counts the edges with z included. The edge counts are integers, so a split into x ≤ k and x ≥ k + 1 is also exhaustive.

* For (t,p,s) = (6,20,36) at 132 edges, Lean proves that the private groups have sizes 4, 4, 3, 3, 3 and 3. The eight remaining labels are doubles, and all six rows have length six. Their pairs form one of 352 multigraphs with degrees 2, 2, 3, 3, 3, 3 on the marks, or 21 up to renaming within the groups of equal size. For each of the 21 the file gives a tree of cases. The trees have 127 leaves in all. Each leaf is a Farkas certificate, a list of rational multipliers that combine the conditions into a contradiction for nonnegative unknowns. The trees use 104 alternatives at double classes and two integer splits. The check verifies every certificate in exact arithmetic and confirms that the representatives cover all 21 classes.
* Each of the other eleven triples has a configuration satisfying `PartnerInventory` and integer counts meeting every condition, with one case of the alternative at every nonblank class.

These conditions therefore exclude (6,20,36) and no other remaining triple. The next two sections describe how Lean proves this exclusion from the same 21 trees.

## The trees in Lean

[Generator](gen_trees.py) · [Trees](../../../lean/MathProofs/Erdos151/RamseySilentTrees.lean) · [Soundness](../../../lean/MathProofs/Erdos151/RamseyClassSound.lean) · [Paper, §§76–77](../paper.pdf)

The generator converts the 21 trees of `silent_classes.json` into the Lean modules `RamseySilentTree00d` to `RamseySilentTree20`, and checks every certificate again in exact arithmetic on the way. The unknowns are the ordered pairs of label classes with disjoint labels, and their values are the numbers `links` of edges from one class to another. Each unordered pair of classes therefore appears twice, and the pair of the blanks carries the degree sum of the blanks. Every Python row is doubled and normalized to `coeff · val ≥ bound`: a lower bound `x ≥ q` becomes `2x ≥ 2q`, an upper bound `x ≤ q` becomes `−2x ≥ −2q`, and the total becomes its two inequalities. The rational multipliers of each leaf are scaled to integers.

* The `d` module of a configuration holds the configuration, its unknowns and the rows and multipliers of every leaf. The kernel also checks there that the configuration lists the blank, the six singletons and its double labels, each once, and that its labels are distinct.
* The `p` modules hold the kernel checks of the leaves in groups. Each leaf is checked in parts: the entries are well-formed base rows or rows on the path of the leaf, the combined coefficients are nonpositive on every unknown in chunks of 32, and the multipliers are nonnegative with a positive combined bound. `Leaf.check_of` joins the parts, and the last module of a configuration assembles its tree from the checked leaves. The unused-argument linter is off for that assembly, because whether `simp` uses `List.mem_singleton` varies between runs.
* [RamseyClassSound](../../../lean/MathProofs/Erdos151/RamseyClassSound.lean) proves that each kind of row follows from the frozen layer conditions and that a tree with checked leaves refutes its configuration. [RamseyFarkas](../../../lean/MathProofs/Erdos151/RamseyFarkas.lean) proves the refutation rule.

The generator writes the 89 files of the trees byte for byte as committed:

```
python3 -IB gen_trees.py <empty directory>
```

## The 352 multigraphs in Lean

[Generator](double_graphs.py) · [Enumeration](../../../lean/MathProofs/Erdos151/RamseyDoubleGraphs.lean) · [Pieces](../../../lean/MathProofs/Erdos151/RamseyDoublePieceA.lean) · [Cover](../../../lean/MathProofs/Erdos151/RamseyDoubleCover.lean) · [Exclusion](../../../lean/MathProofs/Erdos151/RamseySilentClasses.lean) · [Paper, §§75–79](../paper.pdf)

Lean enumerates the multigraphs by the pairs of marks (a, b) with a < b in lexicographic order. The remaining degrees of the marks form a state. The multiplicity of the first pair runs from zero to the smaller remaining degree of its two marks, and a state is dropped when a mark has fewer pairs to come than a third of its remaining degree. `Multi.mem_enum` proves the enumeration complete. The first five pairs, those of the mark 0, split it into 21 pieces with at most 29 multigraphs.

The generator repeats the recursion and checks the result against `multigraphs` of the previous section. For every multigraph it finds a permutation of the marks that maps {0, 1} onto itself and carries the multigraph to the multigraph of double labels of one of the 21 configurations. It writes seven piece modules with three pieces each, and the cover module with the encodings of the 352 multigraphs, the totals and the case analysis over the five pairs of the mark 0. The kernel checks every piece: its length, its encodings, and the permutation and representative of each of its multigraphs. `Multi.covered_all` joins the pieces.

[RamseySilentClasses](../../../lean/MathProofs/Erdos151/RamseySilentClasses.lean) proves the exclusion. With six blanks, twenty singletons and 36 incidences every other label is a double, and exactly two rows have four private vertices. After one renaming the doubles form a multigraph of the list, after a second renaming they are the double labels of a representative, and the tree of that representative refutes the labeling. Lean renames the marks of the labeling by the inverse of the listed permutation.

The generator writes the eight files byte for byte as committed:

```
python3 -IB double_graphs.py <path for RamseyDoubleCover.lean>
```

## The count triples at 131 edges

[Arithmetic check](count_triples.py) · [Lean inventory](../../../lean/MathProofs/Erdos151/RamseyPartnerTests.lean) · [Paper, §80](../paper.pdf)

The first open long-row test concerns 131 edges. The check repeats the scalar restrictions of `PartnerInventory` at 262 ordered edges: the row lengths, the three bounds with the ordered edge count, the incidence bound, the caps at six and more blanks, the contact bounds at the smallest private group, the restrictions at six, seven and eight blanks with 21, 20 and 18 private vertices, and the exclusions of the single-blank arguments. A triple (t, p, s) remains when some sizes of the six private groups, at most four each, and some numbers of double labels meet all of them together. The non-singleton labels have two to six marks. At 132 edges the result is the twelve triples of the earlier sections. At 131 edges 62 triples remain: 4 with zero or one blank, 6, 10, 15, 12, 8, 5 and 2 with 2, 3, 4, 5, 6, 7 and 8 blanks. The list does not place the labels on the marks, so it is a superset of the triples with a configuration satisfying `PartnerInventory`.

## Three triples refuted at the level of the classes

[Exact check](base_refutations.py) · [Certificates](base_refutations.json) · [Paper, §81](../paper.pdf)

Take the three triples with the most blanks: (8, 16, 36), (8, 17, 36) and (7, 19, 36). A configuration of a triple gives the size of each private group and the labels of the other vertices, with rows of six to eight vertices. The check enumerates every multiset of labels with the incidences of the triple and the degrees allowed by the rows. It keeps one configuration per class under the renamings of the marks, as the least sorted multiset over the renamings that keep the nonincreasing vector of the group sizes: 932, 2834 and 731 classes. These are all the classes of the three triples. The earlier revision kept only the 656, 895 and 482 classes whose configurations satisfy `PartnerInventory` at the level of the classes; the other 2464 classes fail a scalar restriction of that inventory, and their configurations are refuted by the same rows.

For every class the file lists its least member and rational multipliers for rows of `label_classes.system` at 131 edges. Each certificate is a Farkas certificate: the multipliers are nonnegative on lower bounds and nonpositive on upper bounds, their combination has coefficients at most zero on every unknown, and their combined bound is positive. The rows are the upper bound of 262 on the edge total, the degree caps, the caps between two classes and inside the blanks, the cutoffs and edge floors inside the 64 sets of marks with their marks, the blank contacts of private groups, the edges between two private groups, a blank neighbor for a double with fourteen vertices in its graph, and a neighbor in every other row. No certificate uses the lower bound on the edge total, and no other row depends on it, so each class is refuted at every total of at most 131 edges. Class 35 of (8, 16, 36) needs one alternative of `silent_classes.py`, at the double (0, 4); its entry is a tree with two leaves. The check verifies all 4498 certificates in exact arithmetic and confirms that the listed members are exactly the classes of renamings. So no nonnegative counts of edges between the classes satisfy the rows for any configuration of these three triples.

These are the rows whose counterparts `Tree.sound` proves sound. Since the present revision a configuration of Lean carries the class sizes and the ordered edge total as data, the contact rows cover private groups of two, three and four vertices, and two further kinds of rows give the edge floor of the labeled vertices inside a set of marks without the marks, or note that they reach the cutoff; the 21 trees of (6, 20, 36) at 132 edges are unchanged except for their 21 configuration modules. Lean also proves that a labeling whose classes have the sizes of a representative's labels is refuted by a checked leaf of the representative, and that the enumeration of the profiles of the labels of two or three marks is complete. Lean checks the certificates and proves that the representatives cover every labeling with these counts (the next two sections). The certificates were found with the linear solver `lp_solve` and the exact rational simplex of the search tools; only the verification needs the standard library.

The search tools also built trees of cases, as in the previous section and with the refinement of the next section, for six more triples at 131 edges. They refuted every configuration of (7, 19, 37): 10,488 classes, 10,446 by one certificate and 42 by a tree. They left 5, 281, 100, 4 and 314 configurations at (7, 18, 36), (7, 17, 37), (7, 18, 37), (6, 20, 36) and (6, 19, 37). These trees are not in the repository, since the files would be too large. The triples (6, 18, 38), (6, 19, 38), (6, 20, 37), (6, 21, 37) and (6, 21, 38), the triples with at most five blanks, and the edge counts from 119 to 130 were not enumerated.

## The 4497 leaves in Lean

[Generator](gen_leaves.py) · [Certificates](base_refutations.json) · [First module](../../../lean/MathProofs/Erdos151/RamseyBase131T0M000.lean) · [Last module](../../../lean/MathProofs/Erdos151/RamseyBase131T2M036.lean) · [Fast check](../../../lean/MathProofs/Erdos151/RamseyClassFast.lean) · [Match](../../../lean/MathProofs/Erdos151/RamseyClassMatch.lean)

The generator reads `base_refutations.json` and writes one representative per class of renamings: a configuration with a leaf whose certificate the kernel has checked, or for class 35 of (8, 16, 36) a tree with two leaves. A configuration lists the blank, the singletons of the private groups that are not empty and the distinct labels of two or three marks with the sizes of their classes, and the ordered edge total 262. The singleton of an empty private group is not listed, as for 834 of the 4497 representatives: its class has no vertices, no unknowns and no rows, exactly as in the check's system of rows. The representatives fill 226 modules of at most twenty: `RamseyBase131T0M000` to `RamseyBase131T0M046` for (8, 16, 36), `RamseyBase131T1M000` to `RamseyBase131T1M141` for (8, 17, 36) and `RamseyBase131T2M000` to `RamseyBase131T2M036` for (7, 19, 36), in the order of the file.

Every Python row is doubled and normalized as for the trees. The kernel checks each leaf in parts, since a leaf has up to 185 unknowns: the unknowns are listed once as the ordered pairs of positions with disjoint labels; the combined coefficients are checked nonpositive in chunks of 32 unknowns, with the coefficients of a row read from the bit masks of its lists of positions (`RamseyClassFast`); the multipliers are checked nonnegative with a positive combined bound; and `Leaf.check_ofM` joins the parts. In the fresh build a leaf module compiled in 9 to 37 seconds; the largest resident size of a leaf compile in the lane was 2.9 GB. In all the leaves have 75,231 rows.

`Main` does not import the 226 modules: their objects take 1.7 GB, more than a lane holds next to Mathlib. The audit and the census of [VERIFY-179.md](../../../VERIFY-179.md) cover them in chunks.

The generator writes the 226 files byte for byte as committed, in about two minutes:

```
python3 -IB gen_leaves.py base_refutations.json <empty directory>
```

## The match of the profiles

[Generator](gen_cover.py) · [Match](../../../lean/MathProofs/Erdos151/RamseyCountMatch.lean) · [First module](../../../lean/MathProofs/Erdos151/RamseyCover131T0V00.lean) · [Last module](../../../lean/MathProofs/Erdos151/RamseyCover131T2V05.lean) · [Conclusion](../../../lean/MathProofs/Erdos151/RamseyBase131.lean)

With 36 incidences every row has six entries, no label has more than three marks, and at most one vertex carries three marks. After a renaming the sizes of the private groups do not increase. The sizes and the label of three marks then fix the degrees of the multigraph of the doubles. For each of the 29 sorted vectors and each label of three marks, `gen_cover.py` enumerates the multigraphs in the order of `Cnt.enum` and finds a representative and a renaming for each: 7,218, 28,585 and 10,102 profiles for the three triples, 45,905 in all. The kernel repeats the enumeration, in pieces of at most 6,000 states, and checks every match. Listing the images of the representatives under all 720 renamings would give 2.3 million profiles; one witness for each profile of the enumeration avoids that list.

The generator writes the 29 files byte for byte as committed:

```
python3 -IB gen_cover.py <empty directory>
```

## The refined alternative at 132 edges

[Exact check](hit_floor.py) · [Witnesses](hit_floor.json) · [Paper, §82](../paper.pdf)

The alternative of `silent_classes.py` asks whether every member of a class has a blank neighbor. Refine the first case by the number v of edges between the blanks and the class. With v blank edges some member has at most ⌊v/|C|⌋ blank neighbors. For this member z the vertices with labels inside the label of z, apart from z and its blank neighbors, have independence number at most two more than the label and need Lean's floor for their order; the floor is impossible when the order reaches the cutoff. The removed blanks had an edge to z and one to each full private group of the label. In the edge counts of `label_classes.py` this gives a lower bound on the edges inside the label: the least, over the numbers d of blank neighbors at most ⌊v/|C|⌋ with the order below the cutoff, of the floor for the order n − 1 − d plus d times one more than the number of full groups. The case d = 0 is the silent row.

For each of the eleven triples that remain at 132 edges the file gives a configuration satisfying `PartnerInventory` with integer counts that meet every row of `label_classes.system` and, at every class of two or more marks, the rows of one case: the silent row when the number of blank edges allows a member without one, or the equality with a number v ≥ 1 of blank edges together with the row above at ⌊v/|C|⌋. A tree of cases splits at the alternative of a class and at integer values. For these counts it follows one path, and the rows of its leaf hold, so no certificate can refute them.

The refinement therefore excludes none of the eleven triples at 132 edges. At (4, 24, 37), (4, 24, 38) and (5, 22, 37) the configurations of the earlier witnesses are refuted, and the file lists other configurations of the same triples. A further exclusion needs a condition beyond the classes and their blank edges, or a search over graphs. Nothing in this section describes a graph, and Lean proves nothing from it.

## The first groups of (7,19,37)

Run `python3 -IB count_seven.py` for the six private-size vectors and their unrestricted counts. The script treats the two triples as a multiset. Run `python3 -IB gen_seven.py OUTPUT_DIRECTORY` to regenerate 789 leaf modules, 324 cover modules and RamseySevenPending from `seven_groups.json`, `seven_distinct.json`, `seven_equal_quad.json`, `seven_overlap.json`, `seven_repeated.json`, `seven_last.json`, `seven_shifted.json`, `seven_disjoint.json`, `seven_quad.json`, `seven_outer.json`, `seven_middle.json`, `seven_anchor.json`, `seven_sixth.json`, `seven_twins.json`, `seven_fours.json`, `seven_zero.json`, `seven_one.json`, `seven_three.json`, `seven_long.json`, `seven_tail.json` and `seven_remaining.json`. Each batch starts at a new module boundary, so the representative indices contain gaps. The generator writes 8,670 enumerations and matches. The order lemma supplies the other 6,270 ordered groups. The last batches cover 26 orbits at 444322, 19 at 443332 and 16 at 433333. At 433333 a permutation moves the long mark too. The final matches take the 105 fields of `Cnt.ContactCases` in the order of the contact trees in `seven_remaining.json`.

Run `python3 -IB gen_contact.py OUTPUT_DIRECTORY` to regenerate RamseyContactProof00 through RamseyContactProof104 and their assembly RamseyContactProofs. A four-way split on a singleton class uses three binary splits at 0, 1 and 2. Its endpoints use nonnegativity and the degree bound. Every supporting line is checked against all four possible degrees below the cutoff. The kernel checks all 211 leaves of these trees. Import RamseySevenComplete for the exclusion without any coverage hypotheses.

### Independent cover through 131 edges

Run `python3 -IB check_seven.py` here. The check reads all twenty-one batches listed above. It expands disjoint orbits of valid profiles, compares their sizes and counts with `count_seven.py`, and checks 15,761 leaves over all 15,647 classes. The total row is an upper bound throughout. The additional file supplies 6,709 classes, including 105 using §84. For those entries `contacts` adds the supporting lines in mark-label order. A `split` enumerates all counts of edges to blanks from zero to three per member in aggregate. A `var` node separates two consecutive integer values. Each leaf indexes the rows on its path starting at zero. The independent checker and both generators read the same certificates.

## Three cap-six floors

Run `python3 -IB floor_extensions.py` for §§90–93. It lists one core each on 14 vertices with 20 edges and 15 vertices with 25 edges. It checks all four tight extensions, repeats the full 19-, 20- and 21-vertex exclusions by minimum-degree deletion, and prints adjacency masks of positive witnesses at 37, 44 and 51 edges. The code needs the Python standard library and uses the cap-zero through cap-five floors and cutoffs of RamseyEdges.lean. Use normal assertion checking. The formal reductions and the scope of the external computation are in [VERIFY-179](../../../VERIFY-179.md#tranche-34-2026-12-25).

Run `python3 -IB floor_witnesses.py` to check the strengthened floors on all subsets of marks in each of the eleven stored 132-edge witnesses. Ten witnesses violate a floor, and the witness at (3,23,39) passes. The output counts violated inequalities per stored witness. It does not enumerate all configurations or alternative edge counts of a triple.

## Active vertices and four marks

Run these standard-library checks from this directory with assertions enabled. They use no external graph data. See [§§94–105](../paper.md) and the [recorded stdout digests](../../../VERIFY-179.md#tranche-35-2026-12-26).

```sh
python3 -IB tight_catalogue.py
python3 -IB seven_extensions.py
python3 -IB check_active.py
python3 -IB active_examples.py
python3 -IB mark_sums.py
```

1. `tight_catalogue.py` chooses a root at or below the deletion average. It uses `floor_extensions.py` for the smaller graphs and extensions. It excludes order 23 at cap six and checks nine catalog sizes at orders 19–21, including three empty families.
2. `seven_extensions.py` builds the catalogs in memory and tests all required extensions through the budgets at orders 25–29. It maintains the independent sets missed by at least a given number of selected rows.
3. `check_active.py` uses the same catalogs and independent-set list but tests subsets of rows directly. It also checks the deletion lines, the two active-vertex limits, the remaining space in each case and positive and negative controls on an edgeless six-set.
4. `active_examples.py` reads the masks in [RamseyActiveExamples](../../../lean/MathProofs/Erdos151/RamseyActiveExamples.lean). It inspects symmetry, degrees, triangles and every forbidden-size subset without the recursive independent-set generator.
5. `mark_sums.py` checks all disjoint pairs of labels against the fifteen mark choices, the per-vertex inequality and the cap-seven line. It applies the result to the lists from `count_triples.py` at 125 through 132 edges. It compares the two endpoint exclusion lists with [RamseyMarkSums](../../../lean/MathProofs/Erdos151/RamseyMarkSums.lean). A separate check of `hit_floor.json` rejects all eleven stored examples using the individual four-mark floors. The sum inequality excludes five of the original twelve count triples at 132, including the one excluded in Lean before tranche 35.

The enumerations are external. The eight new Lean modules are **UNVERIFIED**. The proposed reductions expose the six finite hypotheses explicitly.

## Prescribed stars and six rows

Run the four standard-library checks from this directory with assertions enabled. They create the catalogues in memory. The [verification record](../../../VERIFY-179.md#tranche-36-2026-12-26) gives stdout hashes. See also [§§106–117](../paper.md).

```sh
python3 -IB quiet_stars.py
python3 -IB six_rows.py
python3 -IB row_cores.py
python3 -IB two_floors.py
```

* `quiet_stars.py` exercises the construction on all labeled K₄-free graphs of orders one through six. For each center it tries the singleton and every pair containing the center with no live edge. It checks every final edge and both colors. It also checks the degree cases, anchor costs and two deletion lines. These small examples do not establish the general coloring lemma.
* `six_rows.py` uses `tight_catalogue.py` for the six families. Bron–Kerbosch search in the complement gives all maximal independent sets, including every independent six-set. Enlarge each row to a maximal one. Each still misses some six-set, so duplicate rows fail. Two distinct rows are compatible if the lists of six-sets they miss are disjoint. An exact maximum clique search gives size four on 70 graphs and five on 19.
* `row_cores.py` reads the small edge table from [RamseyEdges](../../../lean/MathProofs/Erdos151/RamseyEdges.lean) and regenerates all six families by averaged deletions at every level. For each independent core set I it allows up to k − |I| misses by the new rows at cap k. It lists subsets by combinations and tracks the remaining capacities as it grows the graph. The two generators share the canonical relabeling in `floor_extensions.py`. The comparison uses the full sorted lists of adjacency masks.
* `two_floors.py` enumerates every cut at or below the deletion average for each total through 80 edges at order 27 and 101 at order 29. It reuses the two earlier extension algorithms and the first catalogue. Both algorithms reject all 89 cores even after enlarging rows. They also search all 15 cores at order 27 with the edge budget. The script checks the numerical bounds at orders 36 and 42.

The two extension checks and the pair test share catalogue data. None of these outputs supplies a proof term for `ActiveCuts.NoSix`.

## Two centers and blank contacts

Run both checks here with assertions enabled. Neither writes files. The [verification record](../../../VERIFY-179.md#tranche-37-2026-12-26) gives the output hashes.

* `python3 -IB active63.py` tries the construction of §§118–125. On every labeled K₄-free graph through order six it prescribes two nonadjacent centers in every possible way. Through order five it also tries each triangle-free exceptional set with each of its vertices as center. It extends the block coloring in decreasing vertex order and checks the resulting edge partition, both triangle conditions and the absence of red spokes. It exercises the pool and first-link choices through order six, the two possible cross choices on four vertices and the anchor budgets. The scalar check tries all high degree types at the two thresholds. At 41 five ordered degree assignments for a red fork survive the two-deletion bounds before switching, and none survive afterward.
* `python3 -IB blank_charge.py` counts the four-mark supersets of every disjoint pair of labels. It checks the directed inequality of §127 and compares both necessary conditions on the lists from `count_triples.py`, using `mark_sums.py` for the first margin. At 131 edges only (6,20,38) drops out of the previous 45. At 132 all seven remain. These counts assume the cap-seven floors in §102 and only impose necessary restrictions.

These are finite checks of individual arguments. Only the earlier proof route uses the 89-graph catalogue. Neither check verifies any Lean declaration.

## Row masks, rooted cuts and endpoint lists

Run these from this directory. The default commands check the committed files without writing. See the [tranche 38 record](../../../VERIFY-179.md#tranche-38-2026-12-26) for stdout hashes. The new Lean calculations are UNVERIFIED.

```sh
python3 -IB row_masks.py
python3 -IB row_cuts.py
python3 -IB endpoint_lists.py
```

* [row_masks.py](row_masks.py) compares the two catalogue generators of §113, which share a canonical relabeling routine. It enumerates independent dominating sets by descending vertex index and compares each full row list, including sizes, with the Bron–Kerbosch search. It rejects zero signatures and searches for six pairwise disjoint signatures. The maxima agree with the older clique search. The signature bit order may be reversed without changing either test. It checks the nine batches and [combined catalogue](../../../lean/MathProofs/Erdos151/RamseyRowCatalogue.lean) byte for byte. To regenerate just those ten sources in an existing empty scratch directory use `python3 -IB row_masks.py --write OUTPUT_DIRECTORY`. The only input data in the batches are the adjacency masks.
* [row_cuts.py](row_cuts.py) reads the masks from the Lean batches and derives the 15 cut cases from the six supporting lines in §129. It uses the minimum-degree recursion in `floor_extensions.py` to generate the smaller graphs. The completion at the distinguished root has no minimum-degree restriction. Each completion is renumbered and looked up in the catalogue. Images from different cuts may overlap. The union is all 89 graphs. This reproduces the original version of §129. The [later check](#sixteen-vertices-and-focused-coverage) uses the revised intervals.
* [endpoint_lists.py](endpoint_lists.py) checks §130 by replacing each vertex of positive integer weight by that many independent copies, with all edges between the copies of adjacent vertices. This preserves triangle freedom and the weighted edge sum. An independent triple of original vertices without a common positive neighbor would still give such a triple after expansion. Fix a maximum-degree vertex and its neighbor set. Enumerate the triangle-free graphs on the remaining vertices and all independent choices of neighbors there for each neighbor of the root. At 9 and 10 vertices the thresholds of 19 and 24 edges leave 16 and 22 graphs respectively with this fixed numbering convention. The check tries every independent set of size at least three and includes counterexamples one edge below both thresholds.
* The same check reads the four-mark floors, tests rate nine on the layer degree range and tries 936 choices of row lengths, large mark and avoiding label. It compares the [two Lean lists](../../../lean/MathProofs/Erdos151/RamseyEndpointLists.lean) with both the older scalar search and a search using only the bounds required by `MarkSums.Fits`. These 42 and seven triples are necessary candidates under the floor assumptions. The calculation does not establish feasibility.

## Sixteen vertices and focused coverage

Run both checks here with assertions enabled. They use the standard library and the existing in-memory generator. The [tranche 39 record](../../../VERIFY-179.md#tranche-39-2026-12-26) lists output hashes. No script writes Lean files.

* `python3 -IB sixteen.py` checks the neighbor-degree possibilities in §§134–135, the tight twelve-vertex core, and all 5,724 labeled choices of a triangle-free distant set of order four or five with cap two and a row of size two or three sending at most one edge per member to that set. Only 108 pass the cap-three test on their union. All have four distant vertices and a two-member row with two different contacts. The check uses the original 31-edge floor in `floor_extensions.py` to enumerate the empty family at 31 and five graphs at 32. It reads the witness from [RamseyActiveExamples](../../../lean/MathProofs/Erdos151/RamseyActiveExamples.lean), checks the adjacency masks and tests all 8,008 six-sets by combinations.
* `python3 -IB focused_rows.py` reads the six supporting lines from [RamseyRowCuts](../../../lean/MathProofs/Erdos151/RamseyRowCuts.lean), derives the 13 cases of §138, then computes the list of ordinary cuts in §139 and compares it with [ordinaryCuts](../../../lean/MathProofs/Erdos151/RamseyFocusedRows.lean). It checks all degree multisets and the local neighbor sums for the exception. For the isolated edge it compares two generations of the smaller cores, first by filtering the order-14 family and then by adjoining the edge to the order-12 family at cap four. The completion search tests the unique degree-six restriction only in this special case. The union of ordinary images is the full 89-graph catalogue. The script also checks the ordinary cut sizes directly on every listed mask.

The smaller graph generation and canonical numbering use `floor_extensions.py`, as in `row_cuts.py`. These are external checks. Tranche 40 adds Lean source for coverage. The coordinator audit is pending.

## Checking coverage from the emitted masks

Run the following checks with assertions enabled from this directory. Each default command reads the committed sources and writes only to stdout. See the [verification record](../../../VERIFY-179.md#tranche-40-2026-12-26) for hashes. These computations do not run Lean.

```sh
python3 -IB tight_chain.py
python3 -IB cut_families.py
python3 -IB cut_replay.py
```

* [tight_chain.py](tight_chain.py) checks §§140–144. It checks the four distant-set bounds, the line at order fifteen and the 23 small numberings. The four floor searches and four further empty searches have no surviving lists. At 44 edges the 144 lists over (14,20) map to twelve entries. The script compares [RamseyTightOrders](../../../lean/MathProofs/Erdos151/RamseyTightOrders.lean) and [RamseyTightImages](../../../lean/MathProofs/Erdos151/RamseyTightImages.lean) with generated text. The flags `--lean` and `--catalogue` print those sources respectively.
* [cut_families.py](cut_families.py) selects the pairs in §145 with the deletion lines, then enumerates each extension by the row search from the first script and the earlier routine in [floor_extensions.py](floor_extensions.py). Those routines share the smaller graphs and independent sets. They must agree on labeled completions before renumbering. The generator looks up the target under canonical relabeling, finds a bijection by a separate adjacency search, and checks every pair of positions. At tranche 40 it compared seven Lean files for the smaller families and the last five branches. Tranche 41 adds `RamseyCutSixteen` to the byte comparisons. For regeneration use `python3 -IB cut_families.py --write OUTPUT_DIRECTORY` in an existing empty scratch directory. The isolated-edge case includes all 140 completions. The unique-six restriction in the earlier check would reject them all.
* [cut_replay.py](cut_replay.py) imports none of those routines. It reads the masks, budgets, family lists, empty claims and certificates from Lean. On the vertex subsets of each input graph it tabulates the independence number by branching on a vertex of the subset. For every group of rows it checks the independence number outside their union. It removes the corresponding row tuple once per certificate, requires no tuples left and checks each numbering directly against the target adjacency masks. At tranche 40 it checked 73 searches, 28 empty, and 2,031 numberings. See below for the expanded run. The 1,495 numberings at cap six reach all 89 targets. This replay checks the emitted data and the finite searches. The structural selection of roots, the logical implication to coverage and the Lean decisions require separate verification.

The [maximal-row checks](#row-masks-rooted-cuts-and-endpoint-lists) are still needed on the 89 graphs. The generalization in [RamseyRowMasks](../../../lean/MathProofs/Erdos151/RamseyRowMasks.lean) retains that search and allows all independent sets when constructing extensions.

## Cutoff 23 and upper budgets

Run from this directory with Python 3 and assertions enabled. Each default run works in memory and reads the checked-in files. These are external calculations. The [verification record](../../../VERIFY-179.md#tranche-41-2026-12-26) describes the pending Lean and PDF builds.

```sh
python3 -IB tight_chain.py
python3 -IB cut_families.py
python3 -IB cut_replay.py
python3 -IB spokes16.py
python3 -IB packed_cuts.py
python3 -IB packed_replay.py
python3 -IB budget_rows.py
python3 -IB budget_rows.py --earlier
python3 -IB floor_extensions.py
python3 -IB active_examples.py
python3 -IB endpoint_lists.py
python3 -IB restored_orders.py
```

* The first three checks now cover 83 searches, including 29 empty searches, with 2,987 numberings. The additional 956 are eight at (12,20) and 948 at (16,33). [spokes16.py](spokes16.py) reads the families of five and 39 graphs in §§148–149. It compares the mask traversal against maximal clique enumeration in the complement. Two searches on disjoint signatures agree on the largest compatible sets. It also compares the generated statements with [RamseySpokes16](../../../lean/MathProofs/Erdos151/RamseySpokes16.lean).
* [packed_cuts.py](packed_cuts.py) emits seven modules for §§150–152. It uses [floor_extensions.py](floor_extensions.py) to adjoin rows and return a canonical order along with the graph. Each ordered tuple of masks gets one natural number, in lexicographic order across tuples. [packed_replay.py](packed_replay.py) instead uses the induced independence numbers from [cut_replay.py](cut_replay.py), matches each search against the ordered sequence, decodes its targets and checks every entry of the adjacency matrix. It read 53,499 numberings in 428 searches, of which 124 were empty. The empty family at (17,24) is intentional. The family at (14,22) has 177 graphs here. The isolated-edge search of §146 needed just two.
* [budget_rows.py](budget_rows.py) derives all cuts of §154 from the lines and reads the actual masks. It uses the two search routines of [seven_extensions.py](seven_extensions.py) and [check_active.py](check_active.py). Both use the same independent sets. One counts how often each set is missed, the other checks subsets of the chosen rows. They agree on the pass used for every graph and exclude every extension. The default compares the five `RamseyBlock` roots for orders 25–28 and the [two interval chains](#first-row-intervals-at-1938-and-2045). The `--earlier` run compares the five `RamseyEarlier` files named by order and size for orders 22–24. Both keep the order of the families. Four cuts use the earlier six-row bound directly and two have zero input graphs.
* [active_examples.py](active_examples.py) checks loops, symmetry, triangle freedom, degree sums and every subset one above the cap, using the three old witnesses and five [additional examples](../../../lean/MathProofs/Erdos151/RamseyEarlierExamples.lean). The 22-vertex examples have different caps. [restored_orders.py](restored_orders.py) reads the old coefficients and count list, checks the new gains and tests every multiset of fifteen orders left by the arithmetic of §§156–157. It uses the common-neighbor implication checked in [endpoint_lists.py](endpoint_lists.py). None of the four surviving histograms proves that a layer exists.

For regeneration append `--write OUTPUT_DIRECTORY` to the commands for `cut_families.py`, `spokes16.py`, `packed_cuts.py` and both modes of `budget_rows.py`. Use an existing scratch directory. The generators always read their smaller inputs from the repository. The two replay programs likewise read the committed sources in place.

## The 73-edge family and the 126-edge threshold

[Manuscript, §§158–169](../paper.md) · [Proof map](../../../lean/docs/erdos151-h13.md#tranche-42--partial--lean-unverified) · [Verification record](../../../VERIFY-179.md#tranche-42-2026-12-26)

Run from this directory with Python 3 and assertions enabled. The default commands read the committed sources without changing them.

* `python3 -IB twenty_six.py`
* `python3 -IB replay26.py`
* `python3 -IB spokes26.py`
* `python3 -IB deep_tests.py`

[twenty_six.py](twenty_six.py) starts from the cap-six families of orders 18–20. The four pairs (order, edges) are (20,44), (19,37), (18,30) and (19,38). For degree d and cut size c it enumerates rows of exact total size 73 − d − c. It keeps repeated rows when a row hits every independent six. For each j from three to d an independent set of size 8 − j cannot be missed by j rows. Canonical numbering gives the list of targets and the position codes. The program compares the generated [RamseyPackTwentySix](../../../lean/MathProofs/Erdos151/RamseyPackTwentySix.lean) byte for byte.

[replay26.py](replay26.py) reads the smaller graphs and independently recomputes the survivors by bounding independence numbers on induced subsets. It sorts by the traversal order, decodes each certificate and tests distinctness, range and every ordered adjacency. No canonical numbering routine is used in the replay. Of 444 searches, 420 are empty. The remaining 24 give 320 numberings at (20,44) and 458 at (19,38), reaching all 62 targets.

[spokes26.py](spokes26.py) reads those targets, checks their orders, edge counts, symmetry, triangle and independence constraints, and compares the two enumerations of maximal independent sets. The 51,096 sets are all sevens. Two searches agree that four is the maximum number of rows whose missed-seven families are pairwise disjoint, on every graph. Each family is nonempty. The program also compares the generated [RamseySpokes26](../../../lean/MathProofs/Erdos151/RamseySpokes26.lean) byte for byte. For either generator, `--write DIRECTORY` instead writes its module to an existing directory.

[deep_tests.py](deep_tests.py) checks the ten-vertex bound, forced cuts, sixteen lines, the order after the first deletion, the two vertex inequalities and the complementary triples. For the endpoint tables it evaluates the slope-nine condition on the old lists separately from the uniform 39-incidence bound. Both routes leave 33 and three candidates. None of these checks shows that any candidate is realizable. All new Lean sources remain UNVERIFIED.

## Order 61 and the 60-vertex witness

These four commands read the committed sources or work entirely in memory. They test the finite steps in [§§170–179](../paper.md). The [verification record](../../../VERIFY-179.md#tranche-43-2026-12-26) distinguishes these results from the pending Lean audit.

```sh
python3 -IB active63.py
python3 -IB active61.py
python3 -IB witness60.py
python3 -IB replay60.py
```

* [active63.py](active63.py) checks the two scales (33,40) and (34,41). The augmented degree and switch tests leave no triangle of high vertices. It checks the sizes at both anchors and exhausts the labeled K₄-free hosts on at most six vertices for the two-center construction. As before, the single-center tests run through order five.
* [active61.py](active61.py) checks the three rows in §174 on all 244 triples of possible host and live degrees. For a fixed link edge it assigns each other vertex to at most one of its endpoint neighborhoods. It checks all 9,477 assignments at orders eight through ten, then every triangle-free edge pattern on three chosen nonneighbors at each eligible end. The final test uses X and Y for exclusive candidates and C for a common core candidate. With the center, leaves, retained vertex and displayed candidates fixed, enumerate all candidate edges and contacts with the retained vertex. Among K₄-free completions, exactly one each on XY and XYC forces every safe pair to form a triangle. None does on XXY, XYY or XYCC. These patterns test uniqueness and the common-pool bound. They assume an exclusive candidate on each side, supplied by §124 under the failed-exchange hypothesis. The noncore contacts enter separately in the count of at most 24 vertices.
* [witness60.py](witness60.py) reads the matrix in [RamseyWitness60](../../../lean/MathProofs/Erdos151/RamseyWitness60.lean). The source is [Nagda, Raghavan and Thakurta, §1.1](https://arxiv.org/abs/2603.09172) and their [graph file](https://github.com/google-research/google-research/blob/master/ramsey_number_bounds/improved_bounds/R%283%2C%2013%29%20%3E%3D%2061.txt), Git blob `679cfa6be993281e74844c2e0fd82d9b2e1cfd0d`. Bit 60i + j gives entry (i,j) with indices from zero. The script tests symmetry, the diagonal and disjoint links along edges. It excludes thirteen independent vertices by branching on the largest remaining index and pruning only by cardinality. A different search branches on maximum degree and uses a greedy matching to cover the remaining vertices by edges and singletons. It reproduces [RamseyWitness60Tree](../../../lean/MathProofs/Erdos151/RamseyWitness60Tree.lean) byte for byte. The optional `--write` flag regenerates just that module.
* [replay60.py](replay60.py) imports neither search. It parses all 209 emitted statements and the 105 trees, uses ordinary sets for the available vertices and checks both children of every split. Two base-60 digits are consumed per cover entry, least significant first. Equal digits denote a singleton. Each leaf must cover every available vertex within the remaining budget. The sole root must exclude no vertices and allow twelve.

## Five blanks and four-cliques

Run these commands here with assertions enabled. Both programs use the Python standard library, have no data downloads and write no files.

* `python3 -IB five_load.py` checks the constants of [§§180–183](../paper.md), generates 61,086 profiles and tests the weight available from pairs of disjoint labels. The per-mark restriction is imposed for every subset of the six marks. The bound on contacts counts distinct double labels with multiplicity handled within each label. The search branches on the three ways to delete an edge of a triangle. No profile with 21 through 24 private vertices passes. With 20 and 19 private vertices respectively 300 and 4,714 pass. Each is only a necessary candidate. No isomorphism count is claimed. The two exclusions at 21 and 22 are external to [RamseyFiveLoad](../../../lean/MathProofs/Erdos151/RamseyFiveLoad.lean).
* `python3 -IB clique_reduction.py` fixes a four-clique on seven labeled vertices and tries all 32,768 choices for the remaining 15 edges. For each four-clique examined it compares the local pair rule with a direct maximal-clique calculation and checks the live-degree implication. Of the 31,316 passing inputs, 29,647 also have a private edge in every four-clique. It inspects every original maximal clique after each of 76,980 deletions and checks that no four-clique survives. The examples at the beginning of the check distinguish the two pair rules and show why live degree five can fail. [CliqueReduction](../../../lean/MathProofs/Erdos151/CliqueReduction.lean) uses no data from this run.

The [tranche 44 record](../../../VERIFY-179.md#tranche-44-2026-12-26) also covers two historical replays. `label_classes.py` uses the named floor modules from `461aa3e3a` and `floor_cascade.py` those from `9d750b596`, alongside the floor tables in `RamseyEdges`. Searching all later modules had changed the inequalities used to check the archived witnesses and introduced the final 126-edge bound as an input to an earlier calculation. The original assertions and certificates are unchanged.

## Two low degrees and vertex restoration

Run in this directory with Python 3 and assertions enabled. These four checks have no downloads or generated outputs. They use the standard library and local modules. See [§§188–203](../paper.md), the [TeX inequalities](../active-transfers.tex) and the [verification record](../../../VERIFY-179.md#tranche-45-2026-12-26).

```sh
python3 -IB low_pairs.py
python3 -IB four_full.py
python3 -IB five_rows.py
python3 -IB clique_links.py
```

[low_pairs.py](low_pairs.py) independently builds every labeled triangle-free graph on three triples and four doubles by trying each edge in order. After imposing the common neighbor bounds from §189, the maximum unordered product sums are 18, 20 and 21 for zero, one or two edges among the triples. The ordered lower bound for (5,22,39) is 44. [RamseyPairLoad](../../../lean/MathProofs/Erdos151/RamseyPairLoad.lean) gives a direct argument without invoking this enumeration.

The two larger searches at 131 edges use [five_load.py](five_load.py) for the label ordering and slot restrictions. Both must match six rows of private contact counts using [private_rows.py](private_rows.py). Each column sum is prescribed by a positive vertex's remaining degree. Each row's incident surplus is computed from its contacts. Each pair is checked against the lower bounds on private edges for the two groups. Failing even these relaxed constraints excludes the inventory.

| Program | Triple | Profiles or orbits | Positive graphs | Assignments | Compatible |
| --- | --- | ---: | ---: | ---: | ---: |
| [four_full.py](four_full.py), 432222 | (4,24,39) | 141 | 4,658 | 1 | 0 |
| [four_full.py](four_full.py), 333222 | (4,24,39) | 174 | 5,499 | 1,092 | 0 |
| [five_rows.py](five_rows.py), 322222222 | (5,20,39) | 11,767 | 1,676 | 4,746 | 0 |

The four-blank counts are orbits under mark permutations. Each assignment fixes the graph on positive vertices, the unique deficient vertex, the blank edge count and the counts from each positive vertex to the blanks. The private-to-blank counts are then tried. The five-blank counts are profiles as in §183, possibly with isomorphic copies. Graphs must also meet the common neighbor and weight bounds. Branch on the edges of a triangle or on the two edges to each of one too many common neighbors. After these tests pass, continue trying deletions down to the weight threshold. Assignments here include private-to-blank counts, and no vertex has a deficit.

Together with (5,21,39) from §183 these two external exclusions leave **28** triples at 131 and **three** at 132. All three exclusions are outside Lean. The 31 and three in the new Lean source are UNVERIFIED.

[clique_links.py](clique_links.py) revisits the seven-vertex inputs of [clique_reduction.py](clique_reduction.py), this time allowing vertex restoration. All original nonsingleton maximal cliques retain a triangle or lone edge, including in the 1,452 cases that previously failed the determining pair test. Among 4,096 six-vertex links containing a fixed triangle, the only ones without a strong independent set are six prisms and eighteen five-cycles with adjacent twins. The check also verifies the coloring and the lone edges in all fifteen maximal cliques of the line graph of K₅. This last argument in §§200–203 is written only.

## Cut tables and block restoration

Run from this directory with assertions enabled. The programs use only the Python standard library and local files. See [§§204–213](../paper.md), the [supplement](../active-transfers.tex) and the [tranche 46 record](../../../VERIFY-179.md#tranche-46-2026-12-26).

```sh
python3 -IB cut_tables.py
python3 -IB four_split.py
python3 -IB two_centers.py
```

[cut_tables.py](cut_tables.py) reads the supporting lines and branch lists from the Lean calls to `assemble` and `from_cuts`. It reads the cutoffs and ordinary and improved floors independently of [checkCuts](../../../lean/MathProofs/Erdos151/RamseyCutFamily.lean). At degree d from zero through k + 1 and residual edge count c from zero through e, set q = max(0, n − d − 1). Test the order cutoff, floor and degree upper bound before the strict supporting line inequality. Every required pair (d,c) occurs in the corresponding list.

| Source | Tables | Cells | Required pairs |
| --- | ---: | ---: | ---: |
| [RamseyCutSmall](../../../lean/MathProofs/Erdos151/RamseyCutSmall.lean) | 8 | 379 | 11 |
| Other exact edge counts | 21 | 3,737 | 62 |
| Upper budgets | 7 | 3,688 | 21 |

[four_split.py](four_split.py) fixes a labeled four-clique Q. The six pairs have six distinct contacts, or three pairs on a triangle share a contact. Fill the remaining places at each vertex with private outsiders. Include each edge forced by a missed pair, then try all other edges among outsiders. There are eight graphs with six live outsiders and 16,384 with seven. All 73,752 choices across the three balanced splits and all eligible spokes pass.

[two_centers.py](two_centers.py) fixes two centers x,y in Q. Their triples of live outsiders intersect only in the contact w of xy. Assign contacts to the four pairs from these centers to the other two vertices, then try every optional edge on the five outsiders. Of 2,176 choices on 1,088 distinct graphs, 1,152 use different vertices missed by w. In the remaining choices w misses only b. In 512 it sees the contact of xb and in 512 it misses that contact. The latter 512 also pass with the optional edge xy included, matching [SideChoice.select](../../../lean/MathProofs/Erdos151/CliqueTwo.lean). The program separately checks all five four-cliques of the example in §212 and the failure of both pair tests on its distinguished star.

Both restoration checks append one pendant edge per center, enumerate maximal cliques meeting the centers and check that every such clique contains a chosen edge. They retain every original edge off the centers when testing that each chosen edge has no common neighbor. These checks concern the local constructions. Lean elaboration and the full reduction still await verification.

## Screened cuts and eight blanks

Run these from the checks directory. All use local files, the Python standard library and assertions. The generators compare committed sources by default. See [§§214–219](../paper.md) and the [verification record](../../../VERIFY-179.md#tranche-47-2026-12-26).

```sh
python3 -IB cut_families.py
python3 -IB packed_cuts.py
python3 -IB cut_replay.py
python3 -IB packed_replay.py
python3 -IB cut_screens.py
python3 -IB replay26.py
python3 -IB sparse_eight.py
```

* [cut_witnesses.py](cut_witnesses.py) takes the pair-compatible tuples from [tight_chain.py](tight_chain.py). A set of size i rejects a tuple if k + 2 − i rows miss it. For each unwanted tuple compute the masks that reject it, then greedily take a mask covering the most remaining tuples. The Lean source checks each mask and size against the enumeration. A missed rejection can only add a numbering obligation.
* [cut_families.py](cut_families.py) orders records by the tuple of masks in the four branches at 51 and 52 edges. [packed_cuts.py](packed_cuts.py) splits the Fourteen, Fifteen, Nineteen and Twenty modules by the first mask, targeting 96 codes and 2,048 rejections per interval. Never split one first mask. This can exceed either target. The last upper endpoint zero means unbounded. Each interval has a separate witness list.
* [cut_replay.py](cut_replay.py), [packed_replay.py](packed_replay.py) and [replay26.py](replay26.py) all permit equal masks on distinct spokes when pair compatibility permits it. The first two validate the new certificate data and the third checks the unchanged order-26 data. [cut_screens.py](cut_screens.py) checks the four-cycle with two identical rows, both lists of thirteen cut windows and all 1,050 screened intervals. It enumerates tuples by the pair test, applies the emitted masks and compares with a search testing every subset of spokes. The two lists must agree in order with multiplicity.
* [sparse_eight.py](sparse_eight.py) checks the two-sided contact identity on all 729 ordered disjoint pairs of labels, the uniform vertex inequality and the minimum of ten edges on the blanks. With weights sorted on each side it finds 52 weight patterns and 3,827 bipartite graphs of weight at least 40 on nine or more positive vertices. None satisfies all common-neighbor bounds. The final count uses the same scalar tests as [deep_tests.py](deep_tests.py) before excluding eight blanks with 39 incidences.

These checks do not establish Lean elaboration, kernel acceptance, peak memory or axiom dependencies.

## Walks and singleton counts

Run `python3 -IB sparse_seven.py` from this directory with assertions enabled. The [program](sparse_seven.py) uses the standard library and local data. See [§§220–227](../paper.md) and the [verification record](../../../VERIFY-179.md#tranche-48-2026-12-26).

* For seven blanks and 39 incidences, check the vertex charges, the outside cutoffs and the three local inequalities. Maximize the adjusted ordered weight by the scalar inequalities. Independently enumerate multisets of the degrees n into the triples. For each multiset start at d = n and spend the remaining mixed moment on increments of d in order of increasing n. Each increment has equal benefit and costs n, so this maximizes the degree sum before applying the outside bound. Both methods give 53, 57, 59, 58, 58, 58 and 59 for zero through six triples. Sixty is required.
* Of all 198,440 labeled seven-vertex graphs with at most seven edges, 252 with six edges and 2,880 with seven are triangle-free with independence number at most three. Each has at most one vertex of degree three.
* On the ten-edge graph `tight8`, enumerate multisets of independent neighborhoods for a private group of size g. For every independent set of blanks, its size plus the number of group members missing the set must be at most four. For g from zero through four the surviving multiset counts are 1, 39, 137, 48 and 2. The minimum contact counts, counting the degree-two blanks twice, are 0, 0, 4, 12 and 20. The analytic proof needs no graph classification.

Apply the three restrictions after [sparse_eight.py](sparse_eight.py). Seven blanks at 39 incidences remove 28 combinations of edge count and count triple. At higher incidence totals twenty singletons with seven blanks remove 20 more, and seventeen or eighteen with eight blanks remove another 32. The remaining scalar totals include any realizable labelings but do not certify realizability.

## Degree deficits and triple contacts

Run `python3 -IB deficit.py` here with assertions enabled. The [program](deficit.py) uses the standard library and the earlier scalar tests. See [§§228–235](../paper.md) and the [verification record](../../../VERIFY-179.md#tranche-49-2026-12-26).

* Check the per-vertex bounds at every permitted label size and degree. Enumerate multisets of the five neighbor degrees of a four-mark vertex. Compare both inequalities in the paper to their degree-sum forms in Lean source on every combination left by §227.
* At five blanks and six full groups choose the distinct triples from the twenty possible labels. Allow all complementary edges. The maximum ordered weights by number of four-mark vertices are 16, 16, 8, 8, 0 and 0. Test both lower bounds at every residual edge count from 126 to 131.
* On all triangle-free graphs of orders four and five, let each vertex be outside the endpoint set, an uncharged endpoint or a charged endpoint. Keep every assignment satisfying the common-neighbor bound. Test the walk inequality on all middle sets and the link inequality whenever the middle set contains the endpoints.
* At five blanks and 23 singletons enumerate all 32,768 graphs on four triples and two doubles. There are 5,789 triangle-free graphs, of which 3,367 meet the triple load bound. With the walk restriction the maximum ordered weights at charges zero through four are 26, 34, 40, 40 and 40. At six blanks check the bounds at every charge for both 20 and 21 singletons.

Apply the exclusions in sequence to avoid counting overlaps. Starting from 1,737 combinations of edge count and count triple, the two degree tests remove 130 and six. The full groups remove seven more, followed by five and ten at 39 incidences. The 1,579 survivors satisfy necessary scalar conditions. Graph realizability and Lean verification remain open.

## Intervals and the 126-edge floor

Run in this directory with assertions enabled. The default generator runs compare the committed sources. See [§§236–241](../paper.md) and the [verification record](../../../VERIFY-179.md#tranche-50-2026-12-27).

```sh
python3 -IB tight_chain.py
python3 -IB cut_families.py
python3 -IB budget_rows.py
python3 -IB cut_replay.py
python3 -IB cut_screens.py
python3 -IB interval_work.py
python3 -IB floor39.py
```

[cut_witnesses.py](cut_witnesses.py) counts the pool entries compared by the pair test below each eligible first mask, even on branches with no leaves. The targets are 200,000 comparisons on exact and enlarged searches and 500,000 on fully charged upper budgets. The ordinary catalogue searches also target 24 numberings per interval. A single first mask stays intact and can exceed a target. [tight_chain.py](tight_chain.py) reproduces the tight images and the generated sections of TightFloors and TightRows. The optional `--empty` mode rewrites just those two sections.

[cut_screens.py](cut_screens.py) replays the exact searches with the emitted independent sets. [interval_work.py](interval_work.py) reads all six partitions without importing the generators. It uses induced independence numbers to reconstruct pair compatibility, allowing repeated masks, and tests the upper-budget leaves by every subset of spokes. The work model counts a full filter even on the last choice. It measures neither time nor memory.

| Module after Ramsey | Searches | Intervals | Largest search | Largest interval | Pair leaves |
| --- | ---: | ---: | ---: | ---: | ---: |
| TightFloors | 4 | 14 | 1,051,426 | 199,762 | 94 |
| TightRows | 4 | 35 | 3,773,542 | 199,942 | 1,264 |
| TightImages | 1 | 13 | 2,052,125 | 199,906 | 1,516 |
| CutTo52From14 | 2 | 139 | 12,487,811 | 244,061 | 7,525 |
| CutTo52From15 | 7 | 65 | 1,656,604 | 199,946 | 1,448 |
| Block19E37 | 33 | 1,598 | 62,402,086 | 663,731 | 135 |

The independent upper-budget replay rejects all 135 leaves. The largest intervals of TightImages, CutTo52From14 and CutTo52From15 contain 24, 16 and 36 numberings respectively. The original total of 2,987 numberings over 83 exact searches is unchanged.

[floor39.py](floor39.py) computes the gains directly for the fourteen possible degree and label-size pairs. It checks the walk bound on 208,010 instances on four and five vertices. At three through six blanks the minimum shortfalls over the relaxed degree sums and charges are 2, 2, 1 and 3. At 126 edges and 39 incidences the thirteen prior pairs reduce to (3,23), (4,21), (5,19) and (6,17). The new long-row counts at 126–130 edges are 495, 434, 332, 210 and 99. The total of 1,570 is an upper bound.

## Four pockets and the order-22 minimum

Run these commands from this directory. They make no changes to the checked-in sources. The full four-pocket enumeration takes several minutes. The [verification record](../../../VERIFY-179.md#tranche-51-2026-12-27) gives the stdout digests.

```sh
python3 -IB cut_families.py
python3 -IB cut_replay.py
python3 -IB cut_screens.py
python3 -IB interval_work.py
python3 -IB tight22.py
python3 -IB replay22.py
python3 -IB rounded.py
python3 -IB complementary_triples.py
python3 -IB short_pockets.py
```

### Three more interval partitions

All five cap-six branches into the earlier catalogue now use `split_search`. The newly partitioned 44-, 51- and 52-edge branches have 18, 48 and 27 intervals over seven, seven and five searches. The interval replay covers 1,957 intervals in 70 searches. As before, `cut_replay.py` reconstructs all 2,987 numberings across 83 searches. `cut_screens.py` compares the ordered tuples inside each interval. The workload estimate includes comparisons on final choices. It does not predict kernel memory.

### Exact extensions at order 22

`tight22.py` reads seven 15-vertex and five 16-vertex inputs from RamseyCutFive and the explicit example from RamseyActiveExamples. It checks their graph conditions and reproduces RamseyExact22 byte for byte. To regenerate that file after a source change, use `python3 -IB tight22.py --write ../../../lean/MathProofs/Erdos151`.

`replay22.py` uses induced independence numbers and slot-by-slot checks independent of the generator. It reconstructs the supporting lines, interval work, pair leaves, independent-set screens and survivors. It also compares maximal rows against a complement search. There are 82 and 292 rows on the two graphs. Each graph has a maximum of four pairwise compatible rows.

| Edges | Input order | Searches | Intervals | Pair leaves | Numberings |
| --- | --- | --- | --- | --- | --- |
| 59 | 15 | 7 | 47 | 16 | 0 |
| 59 | 16 | 5 | 18 | 0 | 0 |
| 60 | 15 | 7 | 41 | 80 | 2 |
| 60 | 16 | 5 | 17 | 4 | 4 |

All six numberings give the existing 60-edge graph. The largest total for one search is 1,601,859 modeled comparisons. The largest single interval has 199,934. These 123 intervals are additional to the 1,957 above.

### Two long-row counts

`rounded.py` checks 381 admissible neighbor multisets, fourteen degree and label-size cases and the scalar census of §246. At 126 edges the excess s + 2t + p − 68 is at most eight. This leaves 484, 434, 332, 210 and 99 combinations. `complementary_triples.py` checks the extremal degree profiles, the block sizes, all 45 pairs of complementary partitions and the final blank degree count of 50 against a budget of 48. The written argument in §§247–249 supplies the implications between these checks. It removes 23, four and six further combinations at 126, 127 and 128 edges. The two totals are 1,559 in the conditional source reduction and 1,526 with the written exclusions.

### The two short-row searches

`short_pockets.py` uses §§250–253 to start with four centers, four private pockets of size four and six pair vertices, one for each pair of centers. For a triple of pockets let x count edges between pockets and y count contacts with the three corresponding pair vertices. Two normalized matchings leave two possible cycle types for the third. For x from 12 to 18, the numbers of triangle-free pocket graphs visited are 2, 48, 504, 3,036, 11,568, 29,004 and 48,278. The contact test considers every independent subset of size at least four. At gaps x + 2y − 24 equal to 0, 1 and 2 it gives 100, 2,664 and 31,332 records before simultaneous permutations. Larger gaps needed by the join use direct enumeration.

After ordering the four triples by gap, identify the first three by their shared relations. Choose a single numbering of the first triple up to simultaneous permutation, keeping all compatible contact masks. Check the fourth in the resulting numbering, undoing any normalization. A pair vertex may meet only an independent set in the two opposite pockets. The 79-edge search allows all affordable edges between disjoint pairs. At 80 edges only the case in §252 is required. It has no edges between pair vertices, and at least one private vertex misses all six. Equal gaps there can be sorted by decreasing x by permuting omitted centers.

| Test | Initial gap triples | Joins | Triangle-free combinations | After special and degree tests | Cap-seven records | Seven-row survivors |
| --- | --- | --- | --- | --- | --- | --- |
| Through 79 | 9 | 133,765 | 9,272 | 9,272 | 18 | 0 |
| Special 80 | 15 | 746,781 | 48,668 | 47,431 | 0 | 0 |

Counts refer to records with the stated symmetries, without claiming distinct isomorphism classes. At 79 edges each surviving cut is checked with the centers restored. An empty missed-set signature may be reused. Otherwise the seven-row search requires pairwise disjoint signatures. At 80 edges the 22 outsiders alone already violate the independence cap in every remaining case. These are external computations. The Lean theorem still takes `PocketTest` as a hypothesis.

## Numbering batches and eight blanks

Run in this directory with assertions enabled. All commands below read the working tree without rewriting it. See [§§256–265](../paper.md) and the [verification record](../../../VERIFY-179.md#tranche-52-2026-12-27).

```sh
python3 -IB tight_chain.py
python3 -IB cut_families.py
python3 -IB cut_replay.py
python3 -IB cut_screens.py
python3 -IB interval_work.py
python3 -IB rounded.py
python3 -IB complementary_triples.py
python3 -IB short_pockets.py
python3 -IB eight_private.py
```

### Two separate partitions

The generator [cut_witnesses.py](cut_witnesses.py) splits the tuple search at first masks. It can now check the numberings independently in consecutive groups of eight. A suffix is validated from a short initial part and the next suffix. The last decision checks the full tail even for an empty list. [cut_screens.py](cut_screens.py) checks each offset and proof link, every interval's use of validity at offset zero, and the reconstructed tuples in order. [cut_replay.py](cut_replay.py) checks the target and slots of each numbering.

| Module after Ramsey | Intervals | Largest modeled work | Numberings | Batches |
| --- | ---: | ---: | ---: | ---: |
| CutTo44From15 | 40 | 63,987 | 180 | 27 |
| CutTo51From15 | 145 | 63,972 | 72 | 14 |
| CutTo52From16 | 61 | 63,970 | 333 | 45 |

The interval replay now checks 2,110 intervals in 70 searches. The cost counts modeled pool comparisons. The new batch bound applies to the three modules above. Their largest groups of numberings on a single first mask have sizes 16, 8 and 36.

### Eight blank vertices

[eight_private.py](eight_private.py) enumerates the blank graphs in degree order. At ten, eleven and twelve edges the lists of 72, 360 and 2,520 labeled graphs agree with the degree-preserving orbits of the representatives from [floor_extensions.py](floor_extensions.py). For one private group choose independent neighborhoods in the blank graph with repetition. For each independent set of blanks, its size plus the number of group members missing it is at most four. This gives the table in §260.

* With sixteen private vertices the two contact counts in §§261–262 force four groups of three and two of two, at ten blank edges. Only nine group patterns remain. Every one of the 93 possible choices of two patterns and a double mask forces an independent five disjoint from that mask. Together with the double it would use only two marks. Without doubles the incidence total would be at least 46.
* With fifteen private vertices, order by decreasing size, sort ties by mask list and minimize the initial run of largest groups under the blank automorphisms. A blank with m missed groups needs at least one positive slot per four, rounding up. Also reserve one for internal degree three or a repeated contact. For the total contact count C and its part A on degree-two blanks, use the separate minima of C, A, C + A, C + 2A and 2C + A for the remaining sizes. Reject pairs forcing a six even without a double.
* Keep independent masks of doubles hitting the blank part of every forced five. Check available slots and require all missing marks at a blank with one slot left. Charge doubles meeting a chosen set S to the slots there. For each pair with an allowed mask avoiding S, bound the copies avoiding S by the order cutoffs in §264. This uses the union of all allowed masks avoiding S, so can overestimate the available copies.

| Sizes | Empty S suffices | One blank | Two blanks | Last argument |
| --- | ---: | ---: | ---: | ---: |
| 3,3,3,2,2,2 | 22,623 | 279 | 7 | 2 |
| 3,3,3,3,2,1 | 117 | 0 | 0 | 31 |

These are records after the specified symmetry reductions. In the last two records of the first type every double must meet the set of blanks 2, 4, 7 in the emitted zero-based numbering. Seven doubles would have to repeat a pair, whose two masks cannot reach enough blanks. In the other 31 records seven doubles would fill the last row together with its one private vertex. The four degree-two blanks would then force four distinct doubles on the two smallest groups, impossible by §35. At most six doubles among eleven positive vertices gives at least 42 incidences.

The final census applies the three excess exclusions first. At eight blanks it removes all cases with sixteen private vertices and all those below 42 incidences with fifteen. The sole overlap is (126,8,16,44) in the order (edges, blanks, singletons, incidences). The count falls from 1,526 to 1,506. The eight-blank proof uses external computation and has no Lean certificate here.

## Opposite cuts and forty incidences

Run with assertions enabled from this directory. These two checks cover [§§266–273](../paper.md). The earlier [full search](#four-pockets-and-the-order-22-minimum) and [eight-blank test](#numbering-batches-and-eight-blanks) are separate.

```sh
python3 -IB pocket_gap.py
python3 -IB forty126.py
```

[pocket_gap.py](pocket_gap.py) checks the identity in §267 one edge at a time for 364 possible edges among the outsiders and 246 possible contacts with the two sets of centers. It then tests the sum bound for two cuts at every pair of link counts from seven through thirteen and every affordable pair of even masses. Of 600,250 ordered choices five require the special 80-edge case. The check then normalizes the three pocket matchings, verifies both orbits of the derangement and inserts all possible triangle-free extra edges up to sixteen edges in total. It checks independence using all 6,435 seven-subsets of the fifteen vertices directly. The normalized counts by edge count from twelve to sixteen are 2, 48, 504, 3,036 and 11,568.

Three contacts would leave nine vertices with cap three. With at least four contacts, only the cases through sixteen edges can have nonpositive gap. The script finds no negative gap. Equality at (edges, contacts) equal to (12,6), (14,5) and (16,4) gives 4, 48 and 48 records. It also checks the separate charges at four contacts and the five independent sets in the chord argument at five. These are normalized records before any further symmetry reduction.

[forty126.py](forty126.py) checks the vertex inequalities and all 90 admissible neighbor-degree multisets after degree five is excluded. For each number t of blanks and every possible degree sum S on the doubles, it computes the least internal degree sum M from both gain bounds. It compares this with the walk bound, then uses the deletion budget. In each remaining case it tests every M from zero to S against the original exterior sum inequality as well as its simplified form.

| Blanks | Lower and walk upper at deficit 7 | Lower and exterior upper at 8 | At 9 |
| --- | --- | --- | --- |
| 3 | 28, 27 | 22, 21 | Impossible at minimum degree six |
| 4 | 36, 34 | 30, 26 | 24, 22 |
| 5 | 46, 42 | 40, 32 | 34, 28 |
| 6 | 56, 51 | 50, 37 | 44, 33 |

The census reconstructs the 1,526 prior combinations, checks the exact four removed and applies the separate eight-blank exclusions for a second count. The results are 1,522 and 1,502. These are counts of necessary scalar conditions. The [verification record](../../../VERIFY-179.md#tranche-53-2026-12-27) gives stdout digests and the pending Lean checks.

## Adjacent leaves and five triples

Run both scripts from this directory with assertions enabled.

```sh
python3 -IB pocket_leaves.py
python3 -IB forty_cost.py
```

[pocket_leaves.py](pocket_leaves.py) checks §§274–277 using the eight possible size and contact counts in the concentrated case. For the 2,2,1 split it enumerates all 82,160 labeled graphs on seven vertices through six edges. Exactly 252 are triangle-free with independence number at most three. All have adjacent leaves. Testing every set of at most two contact endpoints gives 7,308 choices. In each graph only the two leaves together leave cap two. The two marked pairs occupy different pockets, forcing their common contacts into the third. This checks the local argument for a triple. The two searches over all four pockets are in [short_pockets.py](short_pockets.py).

[forty_cost.py](forty_cost.py) checks §§278–281. It tests 294 ordered row lengths from six through eight with sum at most 41. Just 75 have a pair of eights. It checks the fourteen vertex cases, the private-group bounds and all 1,024 graphs on five vertices. The 378 triangle-free graphs with at most two common neighbors per pair have at most five edges.

For each excluded combination the program generates degree multisets separately by label size, including four-mark labels. It uses degree sum 252, the deletion budget 18 and the original gain formula. The profiles satisfy necessary conditions only. The ordered weight floor shown omits the additional eight per four-mark label. The last column counts profiles meeting the weighted triangle-free bound before the internal walk test.

| Blanks | Singletons | Profiles | Minimum gain less four per quad | Minimum contacts | Weight floor | Weight cap | Through cap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 5 | 23 | 224 | 29 | 35 | 61 | 60 | 0 |
| 6 | 21 | 257 | 26 | 42 | 72 | 72 | 1 |
| 7 | 19 | 229 | 22 | 45 | 77 | 84 | 7 |

All eight remaining profiles fail the internal weight bound. The script also checks the relaxed scalar argument directly. With A the gain, eliminating the degree-five count gives 5Q + 12z + 174 ≤ 3A + 19u. This bounds Q even before choosing degree profiles. The relaxed inequalities at seven blanks allow Q = 10, so the walk proof covers that value as well. Replaying the preceding restrictions leaves 1,519 scalar combinations in source, or 1,499 with the separate eight-blank exclusions. The [verification record](../../../VERIFY-179.md#tranche-54-2026-12-27) includes stdout hashes and pending Lean targets.

## Four units and opposite marks

Run these commands here with assertions enabled. The first two replay [§§282–289](../paper.md). The last three cover the earlier interval changes. All read the sources in place.

```sh
python3 -IB forty_slots.py
python3 -IB four_units.py
python3 -IB interval_work.py
python3 -IB budget_rows.py
python3 -IB budget_rows.py --earlier
```

[forty_slots.py](forty_slots.py) checks the original three cases with four, five or six blanks. It lists the graphs on four triples and the possible numbers of adjacent doubles, keeping the opposite-mark bounds at each vertex and at both ends of each edge. There are 540, 2,260 and 6,256 surviving records. At five blanks, twelve contacts force a matching on the triples. For six blanks the proof uses the two walk counts and the old exterior bound when no degree can be five. The intermediate census is 1,516 or 1,496 after the separate eight-blank test.

A quad has five neighbors whose degrees total at most 126 − 93 = 33. They contribute at least **two** units missing below seven. The [Lean form of §228](../../../lean/MathProofs/Erdos151/RamseyFourDeficit.lean) doubles both sides, so its four corresponds to two missing units. Using two in the degree profiles keeps 268 one-quad profiles across the first three cases. Separate deletion of the quad excludes them. Two quads already exceed the deletion budget.

[four_units.py](four_units.py) checks the full boundary independently of the first script's scalar comparisons. Both scripts share the degree-profile generator. The second checks the gain and cost at all fourteen vertex types, the exterior estimate at 30 degree splits and the crossing inequality at 21 splits. It evaluates the original sums for every even M through the ambient degree sum on the support, then tests the two projected bounds on w. At four and five blanks it uses the slot bounds directly.

| Blanks | Private | One quad | Quad gap | Four triples | Weight floor | Q,b pairs | Four-triple gap |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 24 | 80 | 14 | 245 | 36 | 32 | 2 |
| 5 | 22 | 95 | 14 | 291 | 50 | 32 | 1 |
| 6 | 20 | 93 | 14 | 274 | 58 | 33 | 4 |
| 7 | 18 | 74 | 12 | 215 | 58 | 34 | 1 |
| 8 | 16 | 55 | 6 | 156 | 68 | 34 | 1 |

The one-quad and four-triple columns count degree multisets by label size. Each gap is the minimum lower bound minus upper bound in the relaxed scalar comparison for that case. The checks remove five combinations from 1,519. One, (8,16,40) at 126 edges, was already excluded by [eight_private.py](eight_private.py). The two totals become 1,514 and 1,495. These are necessary conditions only.

[interval_work.py](interval_work.py) independently replays 1,218 first-mask intervals across the 30 searches in RamseyBlock20E44. Of the 550 degree-four intervals none exceeds 250,000 modeled comparisons. Of the 668 degree-five intervals 32 exceed 250,000, each due to a single first mask. None of the 367 degree-four leaves passes and there are no degree-five leaves. Both modes of [budget_rows.py](budget_rows.py) reproduce the committed files. See the [verification record](../../../VERIFY-179.md#tranche-56-2026-12-27) for the distinction between modeled comparisons and the pending memory check.

## Two triples and seven doubles

Run `python3 -IB two_triples.py` here with assertions enabled. The [replay](two_triples.py) checks [§§290–297](../paper.md) in three ways. It supplies no data to Lean.

* It recomputes the contribution of each pair of label sizes by counting the four-mark sets containing their union. It checks the blank identity per edge and the charge at a repeated double for 90 choices of a group profile and two positions. The minimum of mark contacts plus positive load is 42. It also checks deletion of a four-mark vertex.
* It compares the scalar bounds on the ordered mass of the seven doubles. The 75 nonadjacent comparisons have minimum gap one. The 29 adjacent comparisons have minimum gap two. Those bounds allow some impossible neighborhoods.
* For an independent enumeration, assign each double its subset of the two triples as neighbors, up to permutations of the doubles. For 70 choices including the triple degrees and adjacency, it tries 459,682 sets of edges on the doubles. Four combinations of neighborhoods and edge count survive the graph bounds. All have adjacent degree-five triples. In each graph a double outside both neighborhoods sees at least three vertices in their union. The separate label check covers 324 choices of an outside pair, distinct neighbor pairs and degree charges. It forces repetition for the surviving graphs. None reaches the weight required after the extra charge.

| First side | Second side | Edges among doubles | Ordered weight | Required with repetition |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 11 | 46 | 50 |
| 2 | 2 | 12 | 48 | 50 |
| 2 | 3 | 9 | 46 | 50 |
| 3 | 2 | 9 | 46 | 50 |

The census starts from [rounded.py](rounded.py) and the [complementary cases](complementary_triples.py), applying the later 126-edge restrictions. It asserts removal of exactly (6,19,39) at each of 127, 128, 129 and 130 edges. The source counts become 449, 429, 325, 209 and 98, totaling 1,510. With the external [eight-blank exclusions](eight_private.py) the counts are 444, 422, 320, 207 and 98, totaling 1,491. These are necessary conditions. See the [verification record](../../../VERIFY-179.md#tranche-57-2026-12-27) for replay results.

## Six blanks force forty incidences

Run `python3 -IB six_floor.py` here with assertions enabled. The [replay](six_floor.py) checks [§§298–305](../paper.md) without supplying data to Lean.

* For 17 and 18 singleton labels, it tries 150 and 135 choices of a sorted group profile and two mark positions. The smallest ordered weight required by a repeated pair is 47 and 48 respectively, before degree charges.
* It checks the slack in the outside count at each internal degree from zero to seven. With one triple it tries every internal degree at both allowed ambient degrees. The minimum excess over 290 is four at degree five and eighteen at degree six.
* For distinct double labels it checks the walk count in all 64 neighborhoods at each of the fifteen possible centers. It also uses an independent edge bound. Every two disjoint pairs belong to exactly one perfect matching of the six marks. In a matching with k selected pairs there are at most max(0,k − 1) edges, since three edges would form a triangle. The sum over matchings bounds the edge count. The triple, if present, can be fixed by permuting the marks.

| Doubles | Label sets | Edge bound on doubles | Weight bound by matchings | Weight bound by walks | Required |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 1,365 | 19 | 38 | 38 | 44 |
| 9 | 5,005 | 14 | 40 | 42 | 44 |

The census compares the cases remaining after [rounded.py](rounded.py) and later restrictions with a direct application of the scalar formulas to the same [initial inventory](count_triples.py). The two sets agree at each edge count. At 126 edges §272 already forces forty incidences. At each of 127–130 edges exactly (6,17,39) and (6,18,39) disappear. At 39 incidences the replay checks the ten remaining pairs (t,p) for each of those edge counts. Three blanks allow p = 23–24, four allow 21–24 and five allow 19–22.

| Edges | Before | After | With [external exclusions](eight_private.py) |
| ---: | ---: | ---: | ---: |
| 126 | 449 | 449 | 444 |
| 127 | 429 | 427 | 420 |
| 128 | 325 | 323 | 318 |
| 129 | 209 | 207 | 205 |
| 130 | 98 | 96 | 96 |
| Total | 1,510 | 1,502 | 1,483 |

The counts give necessary conditions only. See the [verification record](../../../VERIFY-179.md#tranche-58-2026-12-27) for the replay results and pending Lean audit.

## Degree deficits at 39 incidences

Run `python3 -IB deficient_blanks.py` in this directory. The [replay](deficient_blanks.py) checks [§§306–315](../paper.md) independently of the [new conditional theorem](../../../lean/MathProofs/Erdos151/RamseyDeficientBlanks.lean). Lean imports no data from the replay.

* For every number of degree-five vertices and matched pairs, compare the deficit in the neighborhoods plus the unmatched deficit with the total available. This bounds the count by two through 129 edges. The same comparison allows four at 130.
* Recompute the gains from the binomial coefficients and check the 56 choices of label size, degree and number of blank neighbors. Compare the lower and upper weight bounds for eighteen profiles with three excess marks.
* Among all 1,024 labeled graphs on five blanks, keep triangle-free graphs with at least five edges and independence number at most three. All 72 with five edges and ten with six pass the independent-triple complement check. Try all multisets of four independent neighborhoods for the private group. Enforcing the one-mark independence cap leaves 1,920 extensions, all on five-edge graphs.
* At ten doubles the only surviving values of (gain, load) are (3,2), (4,1) and (5,0), all at 128 edges with nineteen edges on the doubles. The fifteen perfect matchings give at most seventeen edges over all 3,003 sets of ten distinct labels. For repeated labels, three choices of a sorted private group list and two positions meet the budget. In each, forcing an extra contact on the larger row exceeds it.

The replay compares the [previous direct formulas](six_floor.py) applied to the [initial inventory](count_triples.py) with a separate sequence of restrictions starting from [rounded.py](rounded.py). It checks the exact differences and all surviving pairs at 39 incidences. The last column includes the separate [external exclusions](eight_private.py).

| Edges | Before | Removed (t,p,s) | After | With external exclusions |
| ---: | ---: | --- | ---: | ---: |
| 126 | 449 | None | 449 | 444 |
| 127 | 427 | (4,24,39), (5,19,39), (5,22,39) | 424 | 417 |
| 128 | 323 | (5,19,39), (5,22,39) | 321 | 316 |
| 129 | 207 | None | 207 | 205 |
| 130 | 96 | None | 96 | 96 |
| Total | 1,502 | Five combinations | 1,497 | 1,478 |

The counts give necessary conditions only. The [verification record](../../../VERIFY-179.md#tranche-59-2026-12-27) separates the Python results from the pending Lean audit.

## Two partitions of the six marks

Run `python3 -IB triple_partitions.py` here. The [tranche 60 replay](triple_partitions.py) checks §§316–329, taking the earlier edge floors, common-neighbor bounds and private group estimates as inputs. Lean imports no replay data.

* At 126 edges the raw and rounded degree constraints admit twenty triples of internal and crossing counts with seven sixes, and just one with eight sixes. At 127 edges the replay distributes two spare degrees over a pair of disjoint neighborhoods.
* Among the 1,099 labelled graphs on one through five vertices, 1, 2, 7, 41 and 378 are triangle-free with at most two common neighbors per pair. Their maximum internal degree sums are 0, 2, 4, 8 and 10. For all 45 pairs of complementary partitions the replay forms the row supports directly from the permitted labels.
* At five through eight blanks the 24, 84, 135 and 150 choices of sorted private group sizes and internal degree sum give upper bounds 6, 8, 10 and 10 for contacts to triples. Requiring at least t + 3 forces seven blanks, eighteen private vertices and eight edges among the blanks.

The replay reconstructs the previous census from [six_floor.py](six_floor.py) and §314 and the new one from the staged filters in [rounded.py](rounded.py) and later sections. It compares the sets at each edge count. At 126 edges, six of 34 combinations with excess seven remain. They have (t,p,s) = (7,18,43) or 4 ≤ t ≤ 8, p = 31 − 2t and s = 44. At 127 edges all 16 with excess eight are excluded. Twelve exceed 44 incidences. The others need at least 12, 13, 14 and 14 contacts.

| Edges | Before | Removed | After | With external exclusions |
| ---: | ---: | ---: | ---: | ---: |
| 126 | 449 | 28 | 421 | 417 |
| 127 | 424 | 16 | 408 | 402 |
| 128 | 321 | 0 | 321 | 316 |
| 129 | 207 | 0 | 207 | 205 |
| 130 | 96 | 0 | 96 | 96 |
| Total | 1,497 | 44 | 1,453 | 1,436 |

One removal at each of 126 and 127 edges overlaps the [external exclusions](eight_private.py). The counts are necessary conditions only. See the [verification record](../../../VERIFY-179.md#tranche-60-2026-12-27) for the pending Lean audit.

## Private groups at seven and eight blanks

Run `python3 -IB blank_partitions.py` here. The [replay](blank_partitions.py) checks [§§330–341](../paper.md) independently of the [conditional theorem](../../../lean/MathProofs/Erdos151/RamseyBlankPartitionTests.lean). The Lean argument uses no replay data.

* Try all 120 allocations of seven copies to the four sides of each of the 45 pairs of partitions. For each allocation allow the deficient private group at any of the six marks. If all other groups have size four, one pair of intersecting sides violates §35. At seven blanks the inequality 24g ≤ 6C + x + 26 holds in 638 scalar cases with equality only at (g,C,x) = (3,5,16).
* Use the [eight-blank generator](eight_private.py) to check the three orbits with 72, 360 and 2,520 graphs in degree order. On one representative each, check the 227, 191 and 134 allowed group patterns against the local inequalities. Joining their costs directly under the two degree budgets leaves only two groups with (g,C,A) = (2,4,0) and four with (3,7,5).
* One small and eight large patterns attain these costs. For the 64 ordered pairs of large patterns, delete each of the two blanks missed by the first group. In all 128 cuts the other missed blank has degree below four. The four high blanks with the small group contain an independent triple. The silent-double inequality permits only the small pair.
* Apply the [direct formulas](six_floor.py) and the [previous restrictions](triple_partitions.py) to the [initial inventory](count_triples.py). Compare with a separate sequence of filters from [rounded.py](rounded.py) through §340. The exact differences include (4,23,44) and (7,18,43) in (t,p,s) order at 126 edges. All other removals have t = 8 and p = 16, so overlap the external calculation of §§260–262.

| Edges | Before | Removed s at (8,16) | Further removals | After | With §§263–264 |
| ---: | ---: | --- | ---: | ---: | ---: |
| 126 | 421 | 41, 42 | 2 | 417 | 415 |
| 127 | 408 | 40–43 | 0 | 404 | 402 |
| 128 | 321 | 40–42 | 0 | 318 | 316 |
| 129 | 207 | 40 | 0 | 206 | 205 |
| 130 | 96 | None | 0 | 96 | 96 |
| Total | 1,453 | Ten combinations | 2 | 1,441 | 1,434 |

The seven remaining external exclusions have eight blanks, fifteen private vertices and fewer than 42 incidences. The counts give necessary conditions only. See the [verification record](../../../VERIFY-179.md#tranche-61-2026-12-27) for the separate pending Lean audit.

## Row unions and full private groups

Run `python3 -IB row_unions.py` with assertions enabled. The [replay](row_unions.py) checks §§342–349 independently of the [Lean reduction](../../../lean/MathProofs/Erdos151/RamseyRowUnionTests.lean).

* Orient the two partitions in 4,680 allocations. Each of the 45 pairs has 120 allocations of seven copies, of which sixteen leave one block empty. Check all edge subsets between complementary sides after selecting sides with at least four copies in total. Under the common-neighbor bound, all 3,040 two-block graphs have a selected vertex with at most one triple neighbor. Allowing a single block gives 156 counterexamples to this local conclusion.
* The cutoff at 29 permits only row lengths seven and seven with intersection four. Try every edge subset between the two exclusive triples of entries and every spare amount from zero to six in the union. Even using the most generous restoration bound, only 57 pairs of an edge set and an amount can reach 93 edges. Try all distributions of the remaining amount on the six neighbors of a shared triple with at most one triple neighbor. All exceed the degree sum allowed by the 83-edge floor.
* Use the [triangle-free generator](deficit.py) on six vertices. In each of 5,789 graphs at most two vertices have degree at least four and they are independent. For three specified triples and three doubles, imposing the place and common-neighbor bounds leaves 6,822, 9,597 and 3,448 graphs with charge assignments of totals one, two and three. The maximum ordered weight is 28 in each class. Deleting a four-mark vertex gives the separate bound of 24.
* Test the doubled payment at 48 local degree, label and contact counts. Of the 256 ways to send four blanks to one private vertex each in a full group, 24 meet the one-mark bound. The gain and contact inequalities force equality at 128 edges, which the doubled payment excludes.
* Compare the [previous direct formulas](blank_partitions.py) on the [initial inventory](count_triples.py) with a separate sequence of filters from [rounded.py](rounded.py). Require equality of the remaining sets after removing precisely the combinations below, in (t,p,s) order. Check the [external restrictions](triple_partitions.py) separately.

| Edges | Before | Removed combinations | After | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 417 | (5,21,44), (6,19,44), (7,17,44), (8,15,44) | 413 | 411 |
| 127 | 404 | None | 404 | 402 |
| 128 | 318 | (4,24,39) | 317 | 315 |
| 129 | 206 | None | 206 | 205 |
| 130 | 96 | None | 96 | 96 |
| Total | 1,441 | Five | 1,436 | 1,429 |

These are necessary conditions. No removed combination overlaps the seven external exclusions. See the [verification record](../../../VERIFY-179.md#tranche-62-2026-12-27) for the pending Lean audit.

## Seven blanks and nineteen private vertices

Run `python3 -IB seven_blanks.py` here. The [replay](seven_blanks.py) checks [§§350–357](../paper.md) independently of the [Lean proof](../../../lean/MathProofs/Erdos151/RamseySevenEighteen.lean).

* Generate all 828 triangle-free graphs on seven numbered blanks with no independent four and nondecreasing degrees. Relabel within equal degrees. At six through ten edges the numbers of orbits are 1, 2, 3, 2 and 1.
* Use the [independent masks](eight_private.py) to enumerate private groups of sizes zero through four on each representative. The 2,782 patterns meet the one-mark bound. Try all six sorted partitions of nineteen into six such sizes. Accumulate contacts at each blank, recording whether any group was missed. Allow a single additional contact to supply all missing marks. Even under this relaxation no complete assignment fits.
* At six edges exactly five group patterns of size three use six contacts with one per leaf. In each, the repeated contact lies next to the two nonleaves with one contact each. As a control, joining six of these patterns at eighteen private vertices gives five possible final states. This checks only the contact budget.
* Check the local degree inequality for each permitted contact count. At degree two there are 148 choices for a full group and five ordered smaller groups. Among the 2,385 ordered pairs meeting every small group there are 555, 1,160, 610 and 60 with zero through three repeats. None has four.
* Use the [direct inventory formulas](blank_partitions.py) on the [initial triples](count_triples.py) and separately apply the restrictions to the [staged inventory](rounded.py). Check equality of the resulting sets after removing exactly the triples with seven blanks, nineteen private vertices and the incidences below.

| Edges | Tranche 62 | Incidences removed | Tranche 63 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 413 | 41 | 412 | 410 |
| 127 | 404 | 40, 41, 42 | 401 | 399 |
| 128 | 317 | 40, 41, 42 | 314 | 312 |
| 129 | 206 | 40, 41 | 204 | 203 |
| 130 | 96 | None | 96 | 96 |
| Total | 1,436 | Nine combinations | 1,427 | 1,420 |

The counts give necessary conditions. None of these nine removals overlaps the seven [external exclusions](eight_private.py). See the [verification record](../../../VERIFY-179.md#tranche-63-2026-12-27) for the pending coordinator audit.

## Edges between triples at 40 and 41 incidences

Run `python3 -IB forty_one.py` here. The [replay](forty_one.py) checks [§§358–367](../paper.md) separately from the [Lean source](../../../lean/MathProofs/Erdos151/RamseyFortyOneTests.lean). Lean imports no replay output.

* Enumerate the degree multisets of four-mark vertices, triples and doubles and the degree counts outside their union. Keep the deletion cost, the degree-five bound and both neighbor deficits at four-mark vertices. In the order (e,t) = (126,5), (126,6), (127,5), (127,6) there are 5, 8, 40 and 48 profiles without four-mark vertices. Their minimum gains are 31, 28, 18 and 12. At 127 edges there are also 32 and 33 profiles with one four-mark vertex, with minimum gains 22 and 16.
* Minimize the row cost over private group sizes. At five blanks it is 35 and at six it is 42. Check the weight after deleting a four-mark vertex for each possible count of its positive neighbors. Two such neighbors at six blanks repeat the opposite pair, raising the row cost plus blank load to at least 46.
* Generate [all triangle-free graphs](deficit.py) on the triples with endpoint degree sum at most three on every edge. Add every independent neighborhood for each double, allowing an edge between two doubles only for disjoint neighborhoods. Split the 57,749 labeled graphs according to whether some triple edge attains three. In that class at least six units of blank load must be added to the last column below.

| Triples | Doubles | All sums ≤ 2 | Some sum = 3 | Maximum weight in the two classes | Required before blank load |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 0 | 76 | 330 | 24, 32 | 37 |
| 6 | 1 | 2,809 | 10,050 | 36, 48 | 48 |
| 5 | 1 | 542 | 1,050 | 28, 36 | 39 |
| 5 | 2 | 15,982 | 26,910 | 40, 48 | 44 |

The [direct formulas](blank_partitions.py) on [initial triples](count_triples.py) and a separate filter of the [staged inventory](rounded.py) agree after imposing 2t + p ≤ 32 at the two indicated edge and incidence counts. Exactly (t,p) = (5,23) and (6,21) disappear at each. Both remaining lists still reach 32.

| Edges | Tranche 63 | Incidences removed | Tranche 64 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 412 | 41 | 410 | 408 |
| 127 | 401 | 40 | 399 | 397 |
| 128 | 314 | None | 314 | 312 |
| 129 | 204 | None | 204 | 203 |
| 130 | 96 | None | 96 | 96 |
| Total | 1,427 | Four combinations | 1,423 | 1,416 |

These are necessary conditions only. The seven [external exclusions](eight_private.py) at eight blanks remain separate. See the [verification record](../../../VERIFY-179.md#tranche-64-2026-12-27) for the pending coordinator audit.

## Seven triples and four restored marks

[Independent replay](seven_fork.py) · [Lean source](../../../lean/MathProofs/Erdos151/RamseyForkTests.lean) · [Manuscript, §§368–379](../paper.md) · [Supplement](../active-transfers.tex)

Run `python3 -IB seven_fork.py` here with assertions enabled. The SHA-256 of stdout is `820539fa106d3ebd3f16a032980fbf189310c3fdd315c83a151bcdfeae8c1725`. Lean imports no replay data.

* Check 204 allocations of the spare deficit between the union of the two rows and its complement. Check the local inequalities against the four original deletion floors. Enumerate the 105 partitions of seven labeled triples into blocks of sizes 3, 2 and 2. Exactly 315 triangle-free graphs within those partitions have no isolated vertices.
* Fix the path center by permuting marks. For the 288 orientations of the two remaining blocks, try all multisets of two doubles. The 72 fits have maximum private count 22 under the restricted row bounds. In all 10,368 splits of four doubles on the first isolated edge, fewer than three doubles can fit in the center label.
* Fix the missed triple and try 2,160 choices of two centers and four doubles. Of those passing the two leaf tests, 18 fail the second triple contact required at each double. In the remaining nine, a row union has size below ten even with every private group filled to its individual maximum.
* Fix the missed double. The two partitions must both split its marks, since otherwise §369 applies. The three doubles on the remaining marks must fit in the center of the three-vertex block. Try all 360 choices with the three possible multiplicities on the other block, retaining 144 after the leaf test there. The maximum incidence count under the row bounds is 46.
* Compare the [direct formulas](blank_partitions.py) applied to the [initial inventory](count_triples.py) with the [staged inventory](rounded.py) filtered through the two new numerical bounds. Check the exact removed sets and disjointness from §§263–264.

| Edges | Tranche 64 | Removed (t,p,s) | Tranche 65 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 410 | None | 410 | 408 |
| 127 | 399 | (4,19,48), (5,18,47) | 397 | 395 |
| 128 | 314 | (2,23,48) | 313 | 311 |
| 129 | 204 | None | 204 | 203 |
| 130 | 96 | None | 96 | 96 |
| Total | 1,423 | Three combinations | 1,420 | 1,413 |

Fourteen combinations at 128 edges and four at 129 require the path and two isolated edges. Three at 127 require a missed double and forbid isolated edges among the triples. These counts describe necessary conditions only. See the [verification record](../../../VERIFY-179.md#tranche-65-2026-12-27) for pending coordinator checks.

## A repeated pair and a four-cycle

[Independent replay](missed_pair.py) · [Lean source](../../../lean/MathProofs/Erdos151/RamseyMissedTests.lean) · [Manuscript, §§380–387](../paper.md) · [Supplement](../active-transfers.tex)

Run `python3 -IB missed_pair.py` here with assertions enabled. The SHA-256 of stdout is `5e8b7e815602af16ec08d236e577c4b4d0a6e23cd61869303013d5ded9569f89`. Lean imports no replay data.

* Fix the missed double X. Count both orientations and all three multiplicities on the four-vertex block. The three other doubles fit the smaller center and avoid X, forcing one repeated pair. Of 360 choices, 72 place this pair on one side of the larger block. Even filling both rows to their restricted maxima leaves a union of fewer than ten vertices in these 72 cases.
* In the other 288 choices no double sees the larger block. Requiring at least two neighbors in the opposite class leaves 96 choices. Each has private group ceilings 1, 2, 3, 3, 4, 4 in increasing order. Their sum is seventeen.
* Enumerate the bipartite graphs on the exclusive entries, fixing two triples on each side and all four edges among them. Apply the common-neighbor bound to each pair of triples in one class. This leaves 27 graphs when the union has ten vertices and 108 when it has eleven. Eight of the latter reach nine edges. Apply the order-28 and order-27 floors of 93 and 83 edges. The only surviving (t,p,s,u,M) is (6,17,46,11,9).
* Compare the [direct formulas](blank_partitions.py) on the [initial inventory](count_triples.py) with the filtered [staged inventory](rounded.py). Check the exact two differences and disjointness from the external exclusions of §§263–264.

| Edges | Tranche 65 | Removed (t,p,s) | Tranche 66 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 410 | None | 410 | 408 |
| 127 | 397 | (7,16,45), (8,15,44) | 395 | 393 |
| 128 | 313 | None | 313 | 311 |
| 129 | 204 | None | 204 | 203 |
| 130 | 96 | None | 96 | 96 |
| Total | 1,420 | Two combinations | 1,418 | 1,411 |

These counts give necessary conditions only. The private group conclusion in §386 is written only. See the [verification record](../../../VERIFY-179.md#tranche-66-2026-12-27) for pending coordinator checks.

## Isolated edges and repeated contacts

[Independent replay](repeat_contacts.py) · [Lean source](../../../lean/MathProofs/Erdos151/RamseyRepeatTests.lean) · [Manuscript, §§388–395](../paper.md) · [Supplement](../active-transfers.tex)

Run `python3 -IB repeat_contacts.py` here with assertions enabled. The SHA-256 of stdout is `f2d96e0f62fd88b80f536f0b600d39ae3c0332af204f09c389187707badae215`. Lean imports no replay data.

* Fix the center label and choose the two oriented isolated edges and one double. Of 4,320 choices, 576 place the double on a side of each isolated edge. Bound each private group over every restriction of its row. The sums of these ceilings are 22 in 216 cases and 23 in 360. Each placement has a mark on the leaves with at most three private places.
* On three triples and four doubles, generate all 133,501 labeled triangle-free graphs by adjoining independent neighborhoods. For each graph choose one or two of the triples to have degree six in the full graph. Allow degree seven on every double when testing common neighbors. Impose the lower bound on the ordered weight and the common neighbor bounds inside the seven vertices.
* Of the 5,550 surviving graph and charge assignments, none has independent triples. In the 288 with a single edge, the isolated triple shares doubles with both ends, impossible by the label constraint in §394. In the 5,262 with a path, at least three doubles meet it, impossible by §393.
* Apply the filters to the [initial inventory](count_triples.py) and compare the result as a set with the [preceding inventory](missed_pair.py) less the three listed combinations. Check that none overlaps the [external exclusions](triple_partitions.py) of §§263–264.

| Edges | Tranche 66 | Removed (t,p,s) | Tranche 67 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 410 | None | 410 | 408 |
| 127 | 395 | None | 395 | 393 |
| 128 | 313 | (2,24,47) | 312 | 310 |
| 129 | 204 | (5,22,39) | 203 | 202 |
| 130 | 96 | (5,22,39) | 95 | 95 |
| Total | 1,418 | Three combinations | 1,415 | 1,408 |

The seventeen remaining combinations that require the path and two isolated edges are necessary conditions only. See the [verification record](../../../VERIFY-179.md#tranche-67-2026-12-27) for pending coordinator checks.

## Four spare degrees at 127 edges

Run `python3 -IB spare_rows.py` here with assertions enabled. The [replay](spare_rows.py) checks the counts in [§§396–403](../paper.md). Lean imports no replay data.

* Distribute the four spare degrees between a vertex missing the triples, its neighbors and the rest. The deletion floors leave only a degree-seven double paying one or a degree-six triple paying zero. In both cases nothing remains outside the closed neighborhood.
* Fix the center label and try 230,400 placements of the two isolated edges and two or three unordered double labels, allowing repetition. Require both partitions to fit every pair. With three doubles require one pair in the center label. The [restricted rows](seven_fork.py) give a private ceiling of at most 22 for all 864 passing placements with two doubles and at most 20 for all 216 with three.
* For a missed triple check that two distinct pairs on its complementary marks fix a unique partition. In the separate calculation with two remaining paths, 108 choices with two distinct pairs and 468 with three pairs satisfy the second-neighbor requirement. Their incidence ceilings are at most 46. This last calculation covers only the indicated shapes.
* Compare the filtered [tranche 66 inventory](missed_pair.py) with the [tranche 67 inventory](repeat_contacts.py) less the two exclusions, as sets. Neither exclusion overlaps the [seven external exclusions](triple_partitions.py).

| Edges | Tranche 67 | Removed (t,p,s) | Tranche 68 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 410 | None | 410 | 408 |
| 127 | 395 | (2,23,48) and (3,21,48) | 393 | 391 |
| 128 | 312 | None | 312 | 310 |
| 129 | 203 | None | 203 | 202 |
| 130 | 95 | None | 95 | 95 |
| Total | 1,415 | Two combinations | 1,413 | 1,406 |

At 127 edges with s + 2t + p = 75, t + p ≤ 25 and s = 47 the inventory retains (3,22,47) and (4,20,47). These are necessary conditions only. See the [verification record](../../../VERIFY-179.md#tranche-68-2026-12-27) for the pending coordinator checks.

## A matching at six blanks

Run `python3 -IB six_matching.py` here with assertions enabled. The [replay](six_matching.py) checks the arithmetic in [§§404–411](../paper.md). It uses the deletion floors, the group bounds and the block charges as inputs. Lean imports no replay data.

* For the private sizes 3, 3, 3, 4, 4, 4, vary the even degree sum on the blanks from 6 to 18. The maximum number of contacts to positive vertices is four, or two with a silent double. Two copies of a pair require at least four.
* At 40 incidences the possibilities for the numbers of four-mark vertices, triples and doubles are (0,5,2), (1,3,3) and (2,1,4). Through 128 edges the lower bounds on ordered weight are 41, 49 and 57. The latter two exceed the bound after erasing a four-mark vertex. At 129 and 130 edges the neighboring deficit excludes that vertex.
* Check all 105 choices of two distinct pairs. In 60 cases only one triple label can meet both and the pairs cannot serve opposite ends. In the other 45 cases no triple can meet both.
* Enumerate matchings on five labeled triples, both double neighborhoods and the optional edge between doubles. After enforcing triangle freedom and excluding simultaneous common and opposite contacts, the counts for zero, one and two matching edges are 1,267, 6,910 and 6,225. For every possible pair of degree-five triples test the forced degree profile against the common-neighbor and deletion bounds. The maximum ordered weight is 40. Repetition would require 42. At weight at least 36, common neighbors violate the copy or block bound and disjoint neighborhoods require two blank contacts where at most one fits.
* Apply the last two scalar restrictions to the [tranche 67 list](repeat_contacts.py) and compare as sets with the [tranche 68 list](spare_rows.py) minus the three indicated combinations. None overlaps the [external exclusions](triple_partitions.py).

| Edges | Tranche 68 | Removed (t,p,s) | Tranche 69 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 410 | None | 410 | 408 |
| 127 | 393 | None | 393 | 391 |
| 128 | 312 | (6,21,40) | 311 | 309 |
| 129 | 203 | (6,21,40) | 202 | 201 |
| 130 | 95 | (6,21,40) | 94 | 94 |
| Total | 1,413 | Three combinations | 1,410 | 1,403 |

The remaining combinations meet necessary conditions only. The [verification record](../../../VERIFY-179.md#tranche-69-2026-12-27) gives the replay digests and pending Lean checks.

## Free places at six blanks

Run `python3 -IB six_places.py` here with assertions enabled. The [replay](six_places.py) independently checks local consequences of [§§412–419](../paper.md). It takes the Ramsey bounds, the deficit and restoration inequalities and the dense fork result as inputs. Lean imports no replay data.

* Enumerate all graphs on six blanks. Triangle freedom and independence cap three leave 2,812 labeled graphs in 15 orbits. For each representative, choose the independent blank neighborhoods of each member of a private group, allowing repeated neighborhoods. For every independent subset of blanks, adding the group members it misses must give at most four vertices.
* Combine three groups of size three and three of size four. Keep the used degree and the number of missing groups at each blank. At a miss require space to cover the missing mark. The neighbors outside the positive support are independent, so the used degree plus the number of missing groups is at most nine. With one labeling per orbit this leaves eight distinct states. At three blank edges one state has no free blank and three have two. At four edges four states have two. Each free pair is adjacent, and every state contains an edge between two blanks with no room left.
* Check the two bounds on the sizes of the complementary sides of a fork and the fourteen local gain inequalities. For 127 edges and 41 incidences the deficit and gain bounds require ordered weight at least 36 with no quad and 40 with one quad. For each matching size fix one representative and enumerate the double neighborhoods, a possible edge on doubles and the number of quad hits. Of 175 cases without a quad, eight attain 36. Each requires a perfect matching and zero blank load, so the lossless restoration requires 38. Of 1,348 cases with a quad, four attain 40. All require adjacent silent doubles on three marks.
* Apply the two incidence exclusions to the [tranche 69 inventory](six_matching.py) and compare the differences as sets. All three removed combinations pass the [external filter](triple_partitions.py). The surviving combinations satisfy necessary conditions only.

| Edges | Tranche 69 | Removed (t,p,s) | Tranche 70 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 410 | None | 410 | 408 |
| 127 | 393 | (6,21,41) | 392 | 390 |
| 128 | 311 | (6,21,42) | 310 | 308 |
| 129 | 202 | (6,21,42) | 201 | 200 |
| 130 | 94 | None | 94 | 94 |
| Total | 1,410 | Three combinations | 1,407 | 1,400 |

## Seven blanks at forty incidences

Run `python3 -IB local_prices.py` here with assertions enabled. The [replay](local_prices.py) reads only the multipliers from [RamseyLocalPrices](../../../lean/MathProofs/Erdos151/RamseyLocalPrices.lean) for the inequalities of [§§420–425](../paper.md). It takes the deletion floors, coverage, the blank cap, the restoration bound and the excess bound as inputs. Lean imports no replay data.

* Generate the fourteen types independently. Recover the neighborhood deficit requirements from the four floors and compute the gain directly by label size. Check all fourteen vertex inequalities. Use the signed product (i − 1)(j − 1) on the 191 ordered pairs with i + j ≤ 6 and compare with the restoration formula. Exactly 45 edge inequalities are tight.
* Check the coefficients after eliminating the directed sums, then run through 3,228 choices of blank count, private count, triple count and ordered triple mass at forty incidences. The loop allows every split of the excess into triples and four-mark vertices and even allows odd masses under the triangle-free square bound. At seven or more blanks only (7,14) passes.
* Apply the inequality through 41 incidences at 126 edges to the [tranche 70 list](six_places.py), allowing the largest even ordered mass consistent with the excess and triangle freedom. Compare the differences as sets. Of the seven removals, only (8,15,40) at 126 edges was already covered by the [external filter](triple_partitions.py).

| Edges | Tranche 70 | Removed at s = 40 | Tranche 71 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 410 | t = 7, p = 15–17 and t = 8, p = 12–15 | 403 | 402 |
| 127 | 392 | None | 392 | 390 |
| 128 | 310 | None | 310 | 308 |
| 129 | 201 | None | 201 | 200 |
| 130 | 94 | None | 94 | 94 |
| Total | 1,407 | Seven combinations | 1,400 | 1,394 |

The entries meet necessary conditions only. The [verification record](../../../VERIFY-179.md#tranche-71-2026-12-28) gives the replay digests and pending coordinator checks.

## Three exclusions at forty incidences

Run `python3 -IB contact_prices.py`, `python3 -IB seven_prices.py` and `python3 -IB forty_limits.py` here with assertions enabled. These check [§§426–437](../paper.md). The price checks read the multiplier rows from Lean source. The Python programs supply no data to Lean.

* [contact_prices.py](contact_prices.py) takes the fourteen rows of [RamseyContactPrices](../../../lean/MathProofs/Erdos151/RamseyContactPrices.lean) and checks all 191 ordered type pairs, with 30 tight. It charges the marks seen by blanks separately. At six blanks it tests 305 scalar cases including odd ordered masses. From nineteen private vertices on, the smallest gap is 81.
* [seven_prices.py](seven_prices.py) takes the two tables from [RamseySevenPrices](../../../lean/MathProofs/Erdos151/RamseySevenPrices.lean). Each has eleven types, 121 ordered pairs and 36 tight edge comparisons. The two resulting bounds exclude all 4,114 choices of the number n of degree-seven doubles, their ordered mass M with 7M ≤ n(n + 19), and zero through ten blank edges. In every case at least one inequality of §433 fails by eight units or more.
* [forty_limits.py](forty_limits.py) checks the fourteen vertex cases for [the gain bound](../../../lean/MathProofs/Erdos151/RamseyFive128Gain.lean) and 66 degree lists on the six positive vertices. Of 32,768 graphs on five triples and a double, 1,592 pass triangle freedom and the degree sum bound along each edge of triples. Of these 542 have a matching on the triples, including 60 at ordered weight 28. None of the 60 has an independent set of four. This limits the positive entries in a row and permits the [lossless restoration](../../../lean/MathProofs/Erdos151/RamseyFive128.lean).
* Compare the new list with the [tranche 71 list](local_prices.py) as sets at each edge count. All three removals pass the [external filter](triple_partitions.py). The remaining counts are necessary conditions only.

| Edges | Tranche 71 | Removed (t,p,s) | Tranche 72 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 403 | (6,19,40) and (7,14,40) | 401 | 400 |
| 127 | 392 | None | 392 | 390 |
| 128 | 310 | (5,23,40) | 309 | 307 |
| 129 | 201 | None | 201 | 200 |
| 130 | 94 | None | 94 | 94 |
| Total | 1,400 | Three combinations | 1,397 | 1,391 |

The [verification record](../../../VERIFY-179.md#tranche-72-2026-12-28) lists replay digests and pending Lean checks.

## Five and six blanks at 127 edges

Run `python3 -IB blank_limits.py` and `python3 -IB spare_pair.py` from this directory with assertions enabled. These replay [§§438–449](../paper.md). Lean imports no data from either program.

* [blank_limits.py](blank_limits.py) checks the gain on fourteen vertex types. For one triple and eight doubles it tests 389 choices of the two degree sums after the preliminary bounds. Three possibilities remain before equality forces every outside degree to be eight. Each gives a support degree sum of at least 55 where only 54 fit.
* For two triples the same program tests the scalar inequalities on 160 nonadjacent and 39 adjacent cases, then 21 choices of the three edge counts when four doubles see the triples. It separately enumerates all 5,789 labeled triangle-free graphs on six doubles. It fixes the two neighborhoods up to permutation in 84 ways. The weight and overlap tests leave 68 nonadjacent and 459 adjacent cases. The common-neighbor constraints with the triples rule out all 68. In the adjacent case thirteen assignments of the double degrees pass those constraints and the degree budget. Each violates the common-neighbor bound between two doubles.
* [spare_pair.py](spare_pair.py) distributes four units of deficit across a matching on seven triples. There are 290 assignments when the matching and the order of the payments are fixed up to symmetry. Testing contacts with the closed blanks leaves eight orientations of a three-edge matching with two vertices carrying two units each. Among 866 ordered pairs of disjoint triple neighborhoods meeting both vertices, the minimum total size is three.
* The same check uses [six_places.py](six_places.py) to enumerate blank graphs and contacts with private groups of size three. It checks all choices of the free edge in each representative. At blank masses six and ten, respectively 450 and one choices of the three small groups reach the final place and coverage tests. None survives.

The inventory is compared as a set with [forty_limits.py](forty_limits.py). Here t counts blanks, p counts private vertices and s counts incidences.

| Edges | Tranche 72 | Removed (t,p,s) | Tranche 73 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 401 | None | 401 | 400 |
| 127 | 392 | (5,20,39), (5,21,39), (6,21,42) | 389 | 387 |
| 128 | 309 | (5,21,39) | 308 | 306 |
| 129 | 201 | None | 201 | 200 |
| 130 | 94 | None | 94 | 94 |
| Total | 1,397 | Four combinations | 1,393 | 1,387 |

Each removed combination passed the external filter. The counts are necessary conditions only. The 128-edge list still contains (5,20,39) and (6,21,41). The [coordinator audit](../../../VERIFY-179.md#pending-coordinator-verification-for-tranche-73) and both PDF builds are pending. **Lean UNVERIFIED.**

## Contacts at five and six blanks

Run the following four commands here with Python 3 and assertions enabled. They cover [§§450–467](../paper.md) and the [corresponding supplement](../active-transfers.tex). None of the output is imported by Lean.

* `python3 -IB eight128.py` checks the 128-edge case with one triple and eight doubles. Of 706 comparisons, 33 tuples in eleven shapes pass. There are 17 cycle cases, one path case and fifteen star cases. The independent graph check tries 155 choices of shape and graph, 754 labeled layouts and 29,124 assignments of degrees on the triple’s side. Each of the 7,404 extensions fails a pair bound after deletion.
* `python3 -IB six41.py` starts with the [six-blank profiles](six_places.py). The 2,812 graphs give fifteen orbits, twelve layouts of private contacts and 510 choices of layout, pair of marks and contacts of a proposed double. Fourteen pass the degree and coverage tests. All 252 pairs of private-group neighborhoods then fail the independent-triple test. Separate checks count 192 full-group assignments satisfying the independence bound on a path and a separate edge, and reject 2,304 ordered pairs of colorings on the matching.
* `python3 -IB six_pairs.py` checks 56 private profiles and the extra weight hypothesis w ≥ P + R + 2 + 4q at (5,21,39). The graph checks cover 795 nonedges among the six doubles with at least eight edges, 210 scalar cases for nonadjacent triples and 52 graph cases for adjacent triples. None survives **under that extra hypothesis**. The two combinations at 129 and 130 edges remain, subject to the degree and weight bounds in [RamseySixPairs](../../../lean/MathProofs/Erdos151/RamseySixPairs.lean).
* `python3 -IB contact_limits.py` checks the arithmetic after excluding a double at six blanks, the gain formula for each vertex type and the inventory change from [blank_limits.py](blank_limits.py). It preserves both two-triple cases because testing the new condition needs the graph and labels.

| Edges | Tranche 73 | Removed (t,p,s) | Tranche 74 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 401 | None | 401 | 400 |
| 127 | 389 | None | 389 | 387 |
| 128 | 308 | (5,20,39), (6,21,41) | 306 | 304 |
| 129 | 201 | (6,21,41) | 200 | 199 |
| 130 | 94 | None | 94 | 94 |
| Total | 1,393 | Three combinations | 1,390 | 1,384 |

All three removals passed the earlier external filter. The six additional exclusions in the final column still have (t,p) = (8,15). The tables list necessary conditions only. Both searches of §255 remain external. The endpoint inventories are unchanged. See the [verification record](../../../VERIFY-179.md#tranche-74-2026-12-28) for the full replay list and digests. Lean is UNVERIFIED.

## Five blanks at 39 incidences

Run both commands here with assertions enabled. [Sections 468–479](../paper.md) take t, p and s to count blanks, private vertices and incidences. The [Lean proof](../../../lean/MathProofs/Erdos151/RamseySixReachBound.lean) uses no replay data.

* `python3 -IB six_reach.py` fixes the two neighborhoods among six doubles up to permutation, retaining every labeled triangle-free graph on the doubles. It tests 3,744 layouts including choices of triple degrees and adjacency. Among 230 layouts with separated triples and at least one of degree six, four pass the relaxed label test alone. For both edge counts the full check assigns degrees, bounds common neighborhoods, deletes closed neighborhoods and bounds the number of distant vertices. When exactly two are possible at a five, each of the five groups with a single contact must be full. No assignment surviving these tests admits pair labels.
* `python3 -IB reach_limits.py` checks the numerical bounds for the separated triples with at least one six. All three alternatives before the final degree and label tests have a five with two double neighbors and a six with three. It then applies the private bound to [the preceding list](contact_limits.py), checks the exact difference and recovers the two inventories in [`five39_shapes`](../../../lean/MathProofs/Erdos151/RamseyReachLimits.lean).

| Edges | Degree assignments | Common neighbors | Deletion | Distance | Full groups | Labels |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 129 | 91,538 | 19,982 | 14,128 | 4 | 4 | 0 |
| 130 | 6,084 | 4,635 | 4,196 | 252 | 104 | 0 |

| Edges | Tranche 74 | Removed (t,p,s) | Tranche 75 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 401 | None | 401 | 400 |
| 127 | 389 | None | 389 | 387 |
| 128 | 306 | None | 306 | 304 |
| 129 | 200 | (5,21,39) | 199 | 198 |
| 130 | 94 | (5,21,39) | 93 | 93 |
| Total | 1,390 | Two combinations | 1,388 | 1,382 |

Both removals passed the external filter. The six additional exclusions concern eight blanks and fifteen private vertices. The inventories give necessary conditions only. The endpoint counts are unchanged. See the [verification record](../../../VERIFY-179.md#tranche-75-2026-12-28) for the commands and digests. Lean is UNVERIFIED.

## Two exclusions and the three-double fork

Run the following checks from this directory with assertions enabled. [Sections 480–495](../paper.md) and the [supplement](../active-transfers.tex) give the arguments. The replays supply no data to Lean.

* [`python3 -IB low127.py`](low127.py) checks the allocations around two vertices of degree five when at most ten vertices have degree below eight. None of the six separated or 100 joined allocations survives. The 153 degree allocations for (4,23,39) give minimum restoration gain eleven. The quad gives weight at most 24. Among all 388 triangle-free graphs on five labeled doubles the maximum weight is 32 for either adjacency choice on the two triples. The lower bound is 34.
* [`python3 -IB low_limits.py`](low_limits.py) compares the sparse lists with [tranche 75](reach_limits.py) and reads the literal 131-edge list from [RamseyEndpointLists](../../../lean/MathProofs/Erdos151/RamseyEndpointLists.lean). At 131 edges none of the 14 surviving degree assignments at (5,21,39) passes the label check. The source count decreases from 31 to 30. The external count stays at 28 because §183 already removed this combination. The 132-edge list stays at three.
* [`python3 -IB missed_centers.py`](missed_centers.py) fixes the missed label at 012 and enumerates unordered pairs of centers on distinct partitions and multisets of three pairs avoiding 012. Each double must meet another triple, and each center label must contain a double label. Of the 63 layouts, nine have incidence ceiling 44 and 54 have ceiling 46. In the fork the center is fixed at 012 and the two isolated edges are ordered and oriented. Of 195,840 trials, 144 pass the label checks. In 72 the inside pair is repeated, and in 72 the crossing pair is repeated. This leaves a structural restriction at (4,20,47). No graph realization follows from the count.

| Edges | Tranche 75 | Removed (t,p,s) | Tranche 76 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 401 | None | 401 | 400 |
| 127 | 389 | (4,23,39) | 388 | 386 |
| 128 | 306 | None | 306 | 304 |
| 129 | 199 | None | 199 | 198 |
| 130 | 93 | None | 93 | 93 |
| Total | 1,388 | One combination | 1,387 | 1,381 |

The [audit record](../../../VERIFY-179.md#tranche-76-replay-evidence) gives the stdout digests and the preceding nineteen replays. Lean is UNVERIFIED.

## Five blanks through 128 edges

The three checks for [§§496–507](../paper.md) enumerate the 5,789 triangle-free graphs on six labeled vertices among the 32,768 possible edge sets. Run with assertions enabled in this directory. No replay results enter Lean.

* [`python3 -IB five127.py`](five127.py) checks the fourteen local gain comparisons. At (5,23,41) and 127 edges it enumerates degree counts and support graphs separately. The relaxed minima and maxima below suffice even if the assignments attaining them differ. The proof uses weaker bounds in two places, requiring 34 in the first row and allowing 38 in the third.
* [`python3 -IB quad_reach.py`](quad_reach.py) treats the four-mark label at (4,24,39). Of 1,940 graphs after the neighbor restrictions, the maximum weight is 24. At equality there are 41 candidate degree assignments of even total. The two degree-five vertices have no common neighbor, and two vertices must be beyond distance two from the four-mark vertex. This reduces the maximum to 22.
* [`python3 -IB five128_41.py`](five128_41.py) charges each connected component of triples for blank contacts. With no four-mark vertex, 316 graphs and 57 degree assignments per graph give 18,012 trials. The distance and spare bounds remove 17,456 and the gain bound removes 541. The last 15 perfect matchings fail restoration without loss. With a four-mark vertex all 470 × 42 trials fail the distance and spare bounds.

| Four-mark vertices at 127 | Blank load | Degree profiles | Graphs | Minimum gain | Maximum weight | Required |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 0 | At least 6 | 9 | 406 | 25 | 32 | 38 |
| 0 | Below 6 | 9 | 76 | 25 | 24 | 26 |
| 1 | At least 6 | 8 | 470 | 27 | 34 | 42 |
| 1 | Below 6 | 7 | 230 | 29 | 30 | 34 |

| Edges | Tranche 76 | Removed (t,p,s) | Tranche 77 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 401 | None | 401 | 400 |
| 127 | 388 | (5,23,41) | 387 | 385 |
| 128 | 306 | (5,23,41) | 305 | 303 |
| 129 | 199 | None | 199 | 198 |
| 130 | 93 | None | 93 | 93 |
| Total | 1,387 | Two combinations | 1,385 | 1,379 |

The four-mark exclusion leaves three triples and three doubles, so it removes no scalar entry. The [audit record](../../../VERIFY-179.md#tranche-77-replay-evidence) lists stdout digests. Lean is UNVERIFIED.

## Five blanks at 129 and 130 edges

Run `python3 -IB five129.py` in this directory. The [replay](five129.py) checks the inequalities in [§§508–519](../paper.md) independently of the [conditional theorem](../../../lean/MathProofs/Erdos151/RamseyFive129Limits.lean). It tests all 5,789 triangle-free graphs on six labeled vertices. The two inventories at 129 edges and (t,p,s) = (5,23,40) give the following counts after the matching, disjoint-label and four-mark neighbor restrictions.

| Four-mark vertices | Graphs | Degree profiles per graph | Maximum ordered weight | Rejected by neighbor deficit | Rejected by gain | Sent to distance check |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 786 | 20 | 30 | 14,148 | 1,572 | 0 |
| 0 | 542 | 38 | 28 | 0 | 12,006 | 8,590 |

At most one vertex outside the support can have degree below eight in the last column. If present it has degree seven. The program tries every triangle-free choice of its neighbors on the support. Of the 61,290 resulting graphs with degrees, 14,880 give two fives a common neighbor, 43,130 fail a neighborhood deficit bound and 3,280 leave too few vertices beyond distance two. A path through a degree-eight vertex could only decrease the number of distant vertices. The relaxed enumeration yields no survivor.

At 41 incidences the program finds 240 possible placements of a unique center across the graphs after the contact restrictions at 129 edges, and 15 perfect matchings at 130 edges. At 130 edges and forty incidences the degree profiles leave either six sixes or one five, four sixes and a seven on the positive support. The latter seven is the double. These are necessary conditions only.

| Edges | Tranche 77 | Removed (t,p,s) | Tranche 78 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 401 | None | 401 | 400 |
| 127 | 387 | None | 387 | 385 |
| 128 | 305 | None | 305 | 303 |
| 129 | 199 | (5,23,40) | 198 | 197 |
| 130 | 93 | None | 93 | 93 |
| Total | 1,385 | One combination | 1,384 | 1,378 |

The [audit record](../../../VERIFY-179.md#tranche-78-replay-evidence) gives the output digest. Lean imports no replay results and remains UNVERIFIED.

## Three full groups at five blanks

Run these two checks from this directory with assertions enabled. The [paper](../paper.md) gives the argument in §§520–529.

* [`python3 -IB silent_full.py`](silent_full.py) sorts four blank neighborhoods per full private group, allowing repeats. Each independent set of blanks must meet at least its size in each group. Of the 5,985 sorted quadruples on eighteen possible neighborhoods, six pass with six contacts and sixty with seven. Try the seventh contact in the last group. Check deletion first, then look for the independent set of §524 in two orders.
* [`python3 -IB full_side.py`](full_side.py) uses the preceding exclusion together with the bound of one contact outside the reserved row and the five full groups. Fix the mark of the group of size three. Enumerate positive labels up to vertex order, keeping all other marks named. Section 528 justifies excluding repeated triples. The program also checks the gain and spare bounds and recomputes the sparse census starting from [five129.py](five129.py).

| Contacts | Patterns | Deletion | First order | Last two groups swapped |
| ---: | ---: | ---: | ---: | ---: |
| 18 | 216 | 180 | 32 | 4 |
| 19 | 2,160 | 2,088 | 56 | 16 |

The second check counts every disjoint label pair as an edge to bound ordered weight. At 41 incidences, 300 of 1,080 inventories have upper bound zero and the other 780 have upper bound eight. At forty incidences, 690 inventories place the double outside the reserved row and 2,420 put it inside. All 3,110 give at most twelve. The [Lean proof at forty](../../../lean/MathProofs/Erdos151/RamseyFullSide40.lean) and [the one at 41](../../../lean/MathProofs/Erdos151/RamseyFullSide41.lean) instead use internal degrees and the shared mark directly.

| Edges | Tranche 78 | Removed (t,p,s) | Tranche 79 | With §§263–264 |
| ---: | ---: | --- | ---: | ---: |
| 126 | 401 | None | 401 | 400 |
| 127 | 387 | None | 387 | 385 |
| 128 | 305 | None | 305 | 303 |
| 129 | 198 | (5,23,41) | 197 | 196 |
| 130 | 93 | (5,23,40) and (5,23,41) | 91 | 91 |
| Total | 1,384 | Three combinations | 1,381 | 1,375 |

See [the replay digests](../../../VERIFY-179.md#tranche-79-replay-evidence) and [conditional reduction](../../../lean/MathProofs/Erdos151/RamseyFullSideLimits.lean). Lean imports no Python results and remains UNVERIFIED.

## Seven blanks at 128 edges

Run [`python3 -IB seven_room.py`](seven_room.py) here with assertions enabled. The script checks [§§530–539](../paper.md) and applies the exclusion to the lists from [full_side.py](full_side.py). The [Lean argument](../../../lean/MathProofs/Erdos151/RamseySevenRoomFork.lean) imports no replay results.

* For a positive vertex missing every triple, enumerate its degree and the spare units available to its neighbors. Only 127 edges remain. Deleting the closed neighborhood leaves 74 edges at order 26 for a double and 83 at order 27 for a triple. The [isolated edges](../../../lean/MathProofs/Erdos151/RamseySevenCutMass.lean) each divide the total spare equally.
* At 128 edges fix the path center label and the pair on the double meeting its leaves. The two opposite ends carrying the pair determine the other double. All three choices require at least seven private vertices on the pair after restoration.
* Sort blank degrees and group sizes independently, allowing all ways to spend the available contacts. For each group in turn, try all contact counts at individual blanks subject to the local bounds. Keep the remaining capacity at each blank. Of 63 lists at degree sum twelve and 21 at sixteen, two exhaust the capacity without violating a bound. Both have group sizes (2,3,3,3,3,4) and costs (3,6,6,6,6,10). The check even retains a sequence with three leaves, impossible by §351.
* A blank seeing the double must have two blank neighbors and miss its private group of three. Deleting the unique such blank leaves at most 23 degrees where 24 are required by §538.

| Edges | Tranche 79 | Tranche 80 | With §§263–264 | Excess seven in source |
| ---: | ---: | ---: | ---: | ---: |
| 126 | 401 | 401 | 400 | 0 |
| 127 | 387 | 387 | 385 | 18 |
| 128 | 305 | 304 | 302 | 11 |
| 129 | 197 | 197 | 196 | 3 |
| 130 | 91 | 91 | 91 | 0 |
| Total | 1,381 | 1,380 | 1,374 | 32 |

Only (7,18,43) at 128 edges was removed. See the [replay digest](../../../VERIFY-179.md#tranche-80-replay-evidence) and [conditional theorem](../../../lean/MathProofs/Erdos151/RamseySevenRoomLimits.lean). Lean remains UNVERIFIED.

## Six triples at 126 edges

Run [`python3 -IB high_six.py`](high_six.py) with assertions enabled. The program checks the exclusion of (6,14,48) in [§§540–553](../paper.md) independently of the proof by block sizes. It uses the degree counts of §540, the inequality 22 + N ≤ 4M of §541 and the common neighbor bound of §189. It allows repeated labels and never needs to generate a 34-vertex graph.

| Stage | Count |
| --- | ---: |
| Multisets of six triple labels | 177,100 |
| Orbits under the 720 permutations of marks | 410 |
| Representatives allowing at least three edges | 36 |
| Lists after adjoining eight doubles in every possible multiset | 11,511,720 |
| Each triple has enough disjoint labels for its demand | 686,396 |
| Rows filled to eight pass the restricted mark counts | 1,380 |
| Choices of at least three edges on the triples | 390,425 |
| Passing every bound | 0 |

For a mark, fill the remaining places with private entries. Reject a private count outside zero through four. For every set of marks S containing the mark, at most 3 + |S| row entries can have labels contained in S by §35.

For each allowed triple edge set, a triple with n triple neighbors needs at least max(0,5 − 2n) double neighbors. Two triples can use only the union of their available doubles. Any demand above that union forces shared neighbors, whose count together with actual common triple neighbors is at most two. For each double, allow every disjoint triple as a potential neighbor and count how many double neighbors are still needed. Check this against the available disjoint doubles and sum the lower bounds against 4M − 22. These tests relax the actual graph conditions.

The [previous lists](seven_room.py) lose only (6,14,48) at 126 edges. The two other cases with s + t = 54 and s + 2t + p = 74 there are (7,13,47) and (8,12,46). The replay checks the new totals 1,379 and 1,373 with the external exclusions. The [conditional reduction](../../../lean/MathProofs/Erdos151/RamseyHighSixLimits.lean) imports no enumeration results. See the [stdout digest](../../../VERIFY-179.md#tranche-81-replay-evidence). Lean remains UNVERIFIED.

## The last two tight cases at 126 edges

Run [`python3 -IB six_tight.py`](six_tight.py) with assertions enabled. The [proof in §§554–563](../paper.md) and the [supplement](../active-transfers.tex) treat (7,13,47) and (8,12,46), the remaining cases with s + t = 54 and s + 2t + p = 74. The replay starts with the 410 triple orbits from [the preceding check](high_six.py). It enumerates graphs on the six triples before choosing any double labels.

Let m count edges on the triples, L edges between triples and doubles, and N ordered edges on the doubles. The twenty vertices outside these two classes require 60 ≤ 2(36 − 2m − L) + 56 − L − N by §540. Thus N ≤ 68 − 4m − 3L. A triple with n triple neighbors requires at least max(0,5 − 2n) double neighbors. Sum these six lower bounds for L. This also gives 4m + L ≥ 30, so m ≥ 3.

The common neighbor bound and the requirement N ≥ 0 leave 778 graphs across 25 orbits. For each possible double label, first allow every disjoint triple as a neighbor and calculate the number of double neighbors still needed. Twice that number cannot exceed the largest upper bound on N for the orbit. Using only labels that pass this test gives 4,186,921 multisets of eight doubles across the orbits. Of these, 30,740 pass the individual capacity tests and the bound on the sum of the double demands.

For each row the program bounds its private count by four, the available places up to length eight and the restricted row bounds of §35. Require all row lengths to be at least six and their sum to be s. For each remaining choice of triple edges, apply its own bound on N and test each pair of triples against the union of their available doubles, allowing at most two common neighbors in all.

| Incidences s | Lists allowing the row lengths | Choices of triple edges across lists | Passing the demands | Passing restoration |
| ---: | ---: | ---: | ---: | ---: |
| 47 | 21 | 105 | 0 | 0 |
| 46 | 936 | 37,372 | 8 | 0 |

Each of the eight choices at 46 has [two rows sharing five entries](../../../lean/MathProofs/Erdos151/RamseySixShared.lean). For every allowed assignment of row lengths, the replay checks the restoration bounds for the fifteen pairs. For two rows of lengths a and b with c common entries, put u = a + b − c. The restored graph has order 38 − u and at most 126 + s − 9u + (a − c)(b − c) edges. This allows every possible edge between the exclusive parts. All eight choices fail.

The replay verifies that only these two combinations leave the [tranche 81 lists](high_six.py). The sparse totals fall from 1,379 to 1,377 in source and from 1,373 to 1,371 with §§263–264. See the [stdout digest](../../../VERIFY-179.md#tranche-82-replay-evidence). No replay result enters Lean. Lean remains UNVERIFIED.

## Four rows on 22 vertices

Run these commands here with assertions enabled. The two generators compare their output to the committed Lean source in memory by default.

* [`python3 -IB leaf_cores.py`](leaf_cores.py) checks the cut ranges in §568 against the coefficient floors. It reconstructs the 19 graphs at order eleven and 17 edges with independence cap four, then the seven [cores](../../../lean/MathProofs/Erdos151/RamseyLeafCore.lean) of cap five on 17 vertices. The former use 281 surviving numberings. The latter use 73, split as 0, 0, 30, 29 and 14 at 38 through 42 edges.
* [`python3 -IB leaf_extensions.py`](leaf_extensions.py) adjoins four independent neighbors and their root to each core. The neighbors carry independent subsets of the core. The check compares the search by total size with the [single upper budget](../../../lean/MathProofs/Erdos151/RamseyLeafBudget.lean) of twenty. Each independent five can miss at most one subset. This leaves 71 lists over the seven cores. Testing every independent set leaves the six [layouts](../../../lean/MathProofs/Erdos151/RamseyLeafRowsData.lean), all on the second 40-edge core. The 43 intervals partition the first choice only.
* [`python3 -IB missed_leaves.py`](missed_leaves.py) generates the cores by minimum-degree deletion using [floor_extensions.py](floor_extensions.py), then extends them directly. It checks the [row condition](../../../lean/MathProofs/Erdos151/RamseyLeafRowsCheck.lean) at all ten possible positions of a degree-four vertex x. It also checks the following counts with x fixed to the root of the extension. Counts after the first two columns are per layout.

| Edges | Layouts | Maximal sets | Sixes | Four sets forcing x twice | Forcing x three times | Lower bound on total row length | Triples avoiding x |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 63 | 2 | 246 | 242 | 10 | 4 | 19 | 428 |
| 64 | 2 | 225 | 221 | 4 | 4 | 20 | 178 |
| 64 | 2 | 232 | 230 | 20 | 0 | 17 | 261 |

Every independent six must meet at least three rows. Enlarge the rows to maximal sets and record which sixes each misses. A chosen row must meet every six missed by any of the other three enlarged sets. The replay tests whether removing x is possible in each row separately and minimizes its size under this condition. It also starts with three rows avoiding x and tries every maximal set for the unrestricted fourth. No triple extends.

The [exclusion](../../../lean/MathProofs/Erdos151/RamseyLeafExclusion.lean) uses the condition on x alone. It removes exactly (6,17,46) at 127 edges from the [previous lists](six_tight.py). The totals are 1,376 in source and 1,370 with §§263–264. The three [stdout digests](../../../VERIFY-179.md#tranche-83-replay-evidence) record Python replays. Lean remains UNVERIFIED.


## Deletions at 83 edges

Run [`python3 -IB cut83.py`](cut83.py) and [`python3 -IB cut_limits.py`](cut_limits.py) from this directory with assertions enabled. The first compares all 47 generated [Cut83](../../../lean/MathProofs/Erdos151/RamseyCut83.lean) files in memory by default. The optional `--write DIR` form emits those files into an existing directory.

### Five families of cores

For each degree d in §574 the core has order 26 − d. Given c edges there, the rows have upper budget 83 − c − d. The [miss-count search](seven_extensions.py) and the [search over subsets of chosen rows](check_active.py) agree on all 565 graphs. Both allow repeated rows. Each first tests maximal rows without a budget. On failure the [zero-cost lemma](../../../lean/MathProofs/Erdos151/RamseyGrowBudget.lean) transfers the previous certificate where available. For the nine graphs surviving this relaxation, both searches test all independent rows within budget. None passes.

| Order | c | d | Budget | Graphs | Reused | New maximal | All rows | First intervals | Final intervals |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 19 | 37 | 7 | 39 | 11 | 11 | 0 | 0 | 0 | 0 |
| 20 | 45 | 6 | 32 | 479 | 475 | 0 | 4 | 795 | 914 |
| 21 | 51 | 5 | 27 | 4 | 4 | 0 | 0 | 0 | 0 |
| 21 | 52 | 5 | 26 | 70 | 0 | 66 | 4 | 321 | 321 |
| 22 | 60 | 4 | 19 | 1 | 0 | 0 | 1 | 37 | 37 |
| Total | | | | 565 | 490 | 66 | 9 | 1,153 | 1,272 |

The four graphs at order 20 have indices 99, 212, 220 and 221 in the 45-edge family. Those at order 21 are core27, core60, core64 and core65 in the 89-graph catalogue. The final graph is tight22. Of 1,153 first-mask intervals, 91 have a single first choice above the target of 220,000 modeled comparisons. [BudgetPair](../../../lean/MathProofs/Erdos151/RamseyBudgetPair.lean) subdivides each of those intervals by the second mask while retaining the full compatible pool for subsequent choices. This gives 210 parts. The largest of those models 219,999 comparisons including the repeated first filter. These counts measure the work of compatibility filters only. Actual memory and timing await the coordinator.

### Incidences at excess seven

The [second replay](cut_limits.py) assumes the [deletion bound](../../../lean/MathProofs/Erdos151/RamseyOrder83.lean) of §576. It checks ordered lists of positive spare amounts, marking doubles first. With a path and two isolated edges, the 2,156 choices at 127 edges and 32 at 128 reduce to 272 and eight after checking the leaves. Requiring both doubles to meet the same end of each edge leaves forty and zero. The forty all fail at a tight end.

For a missed double, twelve choices for the two leaves survive the degree constraints at their center and a shared payer. Six force the first square. Among the possible second squares, twelve choices have three tight deletions and three have four. All require more than 26 outside places. With a missed triple and at least three doubles all 99 leaf choices fail. With two doubles the bipartite test for an unpaid block leaves just the square. The two paths give four choices. The common pair of marks forces at most 44 incidences by the private counts and at least 45 by restoration.

The [new list](cut_limits.py) removes nine combinations at 127 edges and four at 128 from the [previous list](missed_leaves.py). The totals are 1,363 in source or 1,357 with §§263–264. See the [stdout digests](../../../VERIFY-179.md#tranche-84-replay-evidence). Lean remains UNVERIFIED.

## Forced entries at 83 edges

For §§590–601 run the three commands below from this directory. All need assertions enabled. The [recorded hashes](../../../VERIFY-179.md#tranche-85-replay-evidence) cover standard output.

* `python3 -IB forced83.py`
* `python3 -IB forced83_direct.py`
* `python3 -IB rare_limits.py`

The [first replay](forced83.py) reads `family19_38` from the existing [19-vertex catalogue](../../../lean/MathProofs/Erdos151/RamseyPackNineteen.lean). For each of the 417 graphs it generates maximal rows. Each pair must meet every independent six between them. Fifteen graphs each have one row meeting all sixes on its own. If chosen, every five missed by this row can be missed at most once more. On these additional tests together with the sixes, every row has nonempty record and there are no six pairwise disjoint records. The [proof](../../../lean/MathProofs/Erdos151/RamseyForcedScreen.lean) includes the chosen row itself among the remaining choices.

After this step 16,709 seven-row lists pass the pair test. Of these, 74 on ten graphs pass the miss bound for all independent sets. In every test at equality, a singleton intersection forces its point in the original row. Counting distinct points within each row gives 40, 41 or 42 entries on 22, 40 or 12 lists respectively. The budget is 38.

The command compares all 154 generated Lean modules in memory. To emit them separately, pass `--write` with the path of an existing scratch directory. The 6,392 interval decisions use up to six successive row masks. They have at most 219,999 modeled comparisons and 24 complete lists per decision. The fifteen additional tests for exceptional rows have at most 339,602 modeled comparisons each. Each module contains at most fifty decisions. These counts describe the compatibility filters. They give no measurement of Lean memory or runtime.

The [second replay](forced83_direct.py) uses [incremental counts of misses](seven_extensions.py) without the exceptional-row shortcut. On the ten surviving graphs it uses the [induced independence numbers](cut_replay.py) to enumerate all maximal lists, including repetitions whenever permitted. For each entry it deletes that entry alone and retests every subset of rows. The counts agree at each graph. A further search on all independent rows of total length 38 leaves no list.

The [third replay](rare_limits.py) checks the degree histograms against the four deletion floors. It then tests the local payment counts assuming the walk restriction of §595. On a path and two isolated edges the 4,692 payment patterns at 127 edges and the 36 at 128 all give multiple walks. At 129 edges the unique pattern would require 36 distinct neighbors. At a missed triple the two leaves give 213 choices, and at a missed double twelve. The [previous list](cut_limits.py) loses exactly eight, seven and three combinations at 127, 128 and 129 edges. The new totals are 1,345 in source and 1,339 with §§263–264. Lean remains UNVERIFIED.

## Weighted walks at 126 edges

* `python3 -IB walk_limits.py`

The [replay](walk_limits.py) checks the endpoint weights of §§602–603 and enumerates possible degree multisets on the six neighbors of a tight six. At 126 edges with at least five low vertices, only two tight sixes, a seven and three eights could be neighbors of that root. Section 595 rules this out. The two surviving degree histograms have five or six sixes, with total slack three or zero.

The replay examines all 32,768 graphs on six labeled vertices. Subject to the triangle, common-neighbor, degree and incidence bounds, 1,647 span five edges, 1,320 span six and 360 span seven. Five edges would require ten distinct contacts with an independent eight. All remaining graphs are connected. On eight sevens the internal degrees are zero, two or four. The 210 graphs with four edges have no degree four. Among the graphs with eight edges, 2,835 have none, 5,040 have one and 420 have two. These are separate necessary tests on induced graphs.

The five-triple check tests the local inequalities including the charge for four marks. Among the 1,024 graphs on five labeled vertices it checks every one with at least three edges that obeys the triangle and common-neighbor bounds. All 15 disconnected graphs with at least four edges consist of a square and one isolated vertex. The check tries all 16 exterior neighborhoods on each square.

The [previous census](rare_limits.py) loses 37 entries at excess six and 27 at excess five. The replay checks both differences as sets of (t,p,s) and applies the separate external filters. This leaves 1,281 combinations in source and 1,275 with §§263–264. Lean remains UNVERIFIED.

## Two trees on five triples

Run `python3 -IB opposite_limits.py` here. The [check](opposite_limits.py) uses the [tranche 86 census](walk_limits.py) and the separate [external filter](triple_partitions.py). Assertions must be enabled. Lean imports no replay results.

* The calculation checks the two side cutoffs, missed-double prices, square deficit and number of degree-eight vertices missed by four independent triples.
* Of the labeled three-edge graphs on five vertices, 60 paths of order four with an isolated vertex and 30 pairs of paths of orders three and two pass the triangle and independence checks. They give 180 and 60 choices of three independent neighbors for a sixth six. In the second split every choice uses the repeated pair.
* The row prices, transfer at six blanks and all 180 oriented grids are checked directly. The 360 ordered choices of two distinct crossing labels fill the three marks opposite the isolated triple. Repeating a label instead gives at most 41 incidences.
* At 126 edges the removed (t,p,s) are (6,17,44), (7,16,43), (7,15,44), (8,15,42), (8,14,43) and (8,13,44). All six passed §§263–264. The long test leaves 328, 369, 293, 194 and 91 combinations at 126 through 130 edges. The totals are 1,275 in source and 1,269 with the external filters. Fifteen survive at 126 edges with excess five.

The replay checks necessary conditions. It establishes neither realizability of a surviving combination nor Lean verification.

## Fifteen neighbors for three sixes

Run `python3 -IB leaf_five.py` here with assertions enabled. The [replay](leaf_five.py) uses the [previous census](opposite_limits.py) and the [separate external filters](triple_partitions.py). Lean imports no replay results.

The overlap check counts the three pair-only regions and the common region of three neighborhoods. Subject to §§189 and 566, the 21 patterns have unions of size 15, 16, 17 or 18 with respective multiplicities 10, 7, 3 and 1.

For each shape in §621, the search tries both the case of five sixes and every independent attachment of a sixth six to three triples. Each row records which sixes one seven sees. It includes empty rows and permits repetitions. The search bounds the row sizes by independence for five sixes and by §607 for six. It uses the degree counts and slack of §§605–606. For each independent three of sixes it counts the distinct neighbors among sixes and sevens and credits every contact with an eight separately.

| Orders of the paths | Multisets | Passing the bound of fifteen | Passing the three-mark test |
| --- | ---: | ---: | ---: |
| Three and two | 12,191 | 0 | 0 |
| Four and one | 25,033 | 2 | 0 |

The two multisets are exchanged by reversing the path. In each, a middle triple and six sevens form the forbidden independent set of §640. The replay also checks the fifteen removed parameter triples as a set. All fifteen passed §§263–264. The new counts are 313, 369, 293, 194 and 91 at 126 through 130 edges, totaling 1,260 in source or 1,254 with §§263–264. These are necessary conditions. Lean remains UNVERIFIED.

## Six rows at 74 edges

Run from this directory with assertions enabled. The two graph searches use a C++17 helper built in private scratch. The decoder and the scalar replay can also run separately without that executable.

```sh
scratch=$(mktemp -d "${TMPDIR:?}/floor127.XXXXXXXX")
c++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic replay74.cpp -o "$scratch/replay74"
python3 -IB cut74.py "$scratch/replay74"
python3 -IB decode74.py
python3 -IB floor127.py
```

[cut74.py](cut74.py) reads the previous Lean base families and sends them to [replay74.cpp](replay74.cpp) through [replay74.py](replay74.py). For the graph of order 20 with 46 edges the line 7d + 60 leaves six branches. For the graph of order 26 with 74 edges the line 6d + 114 leaves seven, including the previous output. The checker computes the independence number on every induced subset of a smaller graph by omitting or taking its first vertex. It restores rows in order by size and mask, with repetitions allowed. For each subset of the rows it tests the independence number on the vertices missed by all of them, plus the number of chosen rows. The budget is exact.

| Order and edges | Inputs | Nonempty inputs | Row tuples | Distinct output tables |
| --- | ---: | ---: | ---: | ---: |
| 20 and 46 | 303 | 279 | 247,403 | 10,119 |
| 26 and 74 | 11,115 | 730 | 22,113 | 1,625 |

The per-branch counts appear in §§646 and 648. Output table counts are unions. For each final table the helper enumerates all maximal independent rows, removes every pair missing a common independent seven and asserts that no loop remains. A maximum clique search in this compatibility graph gives four on 1,382 tables and five on 243. Hence six rows cannot occur.

By default the replay compares the resulting 1,241 `RamseyLocal74*.lean` files byte for byte, including the file list. To inspect a regenerated copy, pass `--write` with a separate empty output directory. At order 20 there are 112 whole searches and 2,281 interval checks. At order 26 there are 10,112 whole searches and 9,256 interval checks. The Lean source uses its own independent-set enumeration and checks the numberings with `decide +kernel`. Lean verification is pending.

[decode74.py](decode74.py) reads the stored codes directly. It checks the coverage of the first-mask intervals and the correspondence of each code to a local target and a permutation. It recovers the smaller graph, root and rows from each table, checks the budget and the two orderings, and accounts for all 269,516 codes. This checks positive witnesses. Exhaustiveness of the row search is a separate obligation.

[floor127.py](floor127.py) checks both lists of branches and the line of slope ten. At 126 edges the deficit of four forces two degree-seven vertices leaving 74 edges. The six-row obstruction raises the floor to 127. At the 80-edge pocket it checks the lower bounds of 23 and seventeen contacts. At 132 edges it recovers the three degree distributions. The exact differences from §641 remove 70, 67, 64, 59 and 53 combinations at excess zero through four. The remaining sparse counts are 947 in source and 942 with §§263–264. The four formal tests remain open.

## Two uses of the 19-vertex family

Run these commands here with assertions enabled and a private temporary directory outside the checkout. The shared helper now accepts a budget of −1 to search enlarged rows and supports the signature test at order 25. Its existing 74-edge replay still uses exact budgets.

```sh
scratch=$(mktemp -d "${TMPDIR:?}/joint127.XXXXXXXX")
c++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic replay74.cpp -o "$scratch/replay65"
python3 -IB cut65.py "$scratch/replay65"
python3 -IB decode65.py
python3 -IB pocket_sum.py
python3 -IB endpoint_gain.py
python3 -IB endpoint_gain_three.py
python3 -IB joint_limits.py
```

[cut65.py](cut65.py) reconstructs all 1,592 generated `RamseyLocal65*.lean` files and compares the file list and contents by default. Use `--write` only with a separate empty directory for a regenerated copy. It uses [replay74.cpp](replay74.cpp) and [replay74.py](replay74.py) to restore ordered independent rows. The two windows in §§654–657 give the following counts. A single table can occur in more than one branch.

| Order and edges | Inputs | Nonempty inputs | Row tuples | Distinct output tables |
| --- | ---: | ---: | ---: | ---: |
| 19 and 39 | 304 | 292 | 278,466 | 10,447 |
| 25 and 65 | 10,906 | 251 | 7,866 | 396 |

At order 25 the maximum compatible family sizes are four, five and six with frequencies 5, 339 and 52. At order 19 only 224 tables allow lists of seven enlarged rows. [The forced-entry rule](forced83.py) gives totals of 40, 41 and 42 on 200, 450 and 150 lists. This excludes the 39-edge cut at a seven through 85 edges on 27 vertices. See §§658–659 for the 84-edge floor.

[decode65.py](decode65.py) reads the emitted witnesses and uses the shared decoder from [decode74.py](decode74.py). It checks all 286,332 numberings, including the boundaries of 4,736 intervals across 695 split searches. The longest list has 934 codes. Run the generator comparison as well to test exhaustiveness.

[pocket_sum.py](pocket_sum.py) checks edge multiplicities and the two sorted gap lists of §675 against the Lean source. The numbers of possible budgets at 75 through 80 edges are 0, 1, 3, 8, 17 and 15, counting k and the four sorted gaps. At 80 only k = 0 is allowed. Neither graph search of §255 is part of this check.

[endpoint_gain.py](endpoint_gain.py) checks the bounds on four blanks at 39 incidences and the exact difference between the 30 and 24 entries at 131 edges. [endpoint_gain_three.py](endpoint_gain_three.py) runs the external search of §§672–674 for both remaining profiles at each edge count from 128 to 132. It uses [five_load.py](five_load.py) for label profiles, [five_rows.py](five_rows.py) for graphs and blank contacts and [private_rows.py](private_rows.py) for the necessary matching conditions. All ten searches have zero survivors. This check takes several minutes and is separate from the Lean hypotheses.

[joint_limits.py](joint_limits.py) checks the two sets of deletion branches, the degree allowance, the net pair count, 928 local price evaluations and the two shifted bounds. It applies the new restrictions to [the previous census](floor127.py). The external column also applies §§263–264 and the exclusions of the preceding paragraph. The exact counts are in §676. No replay certifies the Lean elaboration or the four formal tests.

## Seven rows at 75 edges

Run these commands in this directory with assertions enabled. Use a private scratch directory outside the checkout. The search includes over 21,000 inputs and may take tens of minutes.

```sh
scratch=$(mktemp -d "${TMPDIR:?}/floor128.XXXXXXXX")
c++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic replay74.cpp -o "$scratch/replay75"
python3 -IB cut75.py "$scratch/replay75"
python3 -IB decode75.py
python3 -IB floor128.py
```

[cut75.py](cut75.py) uses [the streaming checker](replay74.cpp) for the eight branches of §§680–683. It selects the rows with the exact entry budget, rebuilds the 26-vertex graph, records a numbering and checks compatibility at every distinct output. With no optional arguments it compares all 2,756 generated `RamseyLocal75*.lean` files and their names against the checkout. Use `--write` with a separate empty directory to obtain a regenerated copy.

| Core order and edges | Inputs | Used | Row lists | Images |
| --- | ---: | ---: | ---: | ---: |
| 21 and 51 | 4 | 4 | 5,014 | 3,074 |
| 20 and 44 | 15 | 12 | 15,081 | 9,788 |
| 20 and 45 | 479 | 299 | 52,652 | 21,980 |
| 20 and 46 | 10,119 | 2,939 | 74,414 | 22,638 |
| 19 and 37 | 11 | 4 | 36 | 24 |
| 19 and 38 | 417 | 67 | 33,030 | 13,746 |
| 19 and 39 | 10,447 | 833 | 117,151 | 23,247 |
| 18 and 30 | 1 | 0 | 0 | 0 |

The image column counts distinct tables within each row. Combining the branches gives 23,409 tables. No row is compatible with itself. The largest compatible families have sizes four, five and six on 17,484, 5,924 and one table respectively.

[decode75.py](decode75.py) rebuilds the 297,378 witnesses from the emitted target indices and five-bit permutation fields. It checks the 21,493 input specifications, ordering, entry budgets and use of every target. Of the inputs, 20,292 use a single search and 1,201 use 11,490 intervals in total. The interval key is the first mask times 2²¹ plus the second mask capped at 2²¹ − 1. The largest list has 253 codes. This decoder checks positive witnesses and interval joins. Use the generator too for exhaustive coverage.

The original 10,119 and 10,447 numberings at (20,46) and (19,39) now carry another proof each. For the corresponding file and witness checks run the [74-edge](#six-rows-at-74-edges) and [65-edge](#two-uses-of-the-19-vertex-family) replays as well. The same executable works for all three windows. The old cases still partition on the first mask alone.

[floor128.py](floor128.py) checks the two supporting lines, the eight branches, all 6,435 sets of eight doubles, the six-double bound at a triple, and the 635 and 810 assignments with one short private group. It checks the blank budget, the ten possible choices of the last three pairs in §696 and the changes from §676 to §697. These arithmetic checks do not decide the four Lean hypotheses. See the [verification record](../../../VERIFY-179.md#tranche-91-2026-12-28) for the scope of each run.

### Direct check of missed sevens

For an independent check of §684 run the following in the same directory with the scratch variable from above.

```sh
c++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic signatures75.cpp -o "$scratch/signatures75"
"$scratch/signatures75" ../../../lean/MathProofs/Erdos151/RamseyLocal75Spoke*.lean
```

[signatures75.cpp](signatures75.cpp) reads each numbered table directly from the Lean declarations. It checks the graph and enumerates independent sets in increasing vertex order. A set is maximal exactly when its closed neighborhood covers all 26 vertices. For each maximal row form the bit set of independent sevens it misses. An empty bit set would allow repetition, so the check requires every one to be nonempty. At each choice retain just the later rows whose bit sets are disjoint from the chosen one. Stop trying choices when the remaining number of rows cannot improve the best size found. This tests the maxima directly without constructing the compatibility graph of [replay74.cpp](replay74.cpp). Use [decode75.py](decode75.py) for distinctness and restoration witnesses and [cut75.py](cut75.py) for coverage.

## Eight rows at 66 edges

Run in this directory with assertions enabled. Use private scratch outside the checkout. The two large enumerations can each take several minutes. The commands below compare the generated modules with the checkout and make no changes to them.

```sh
scratch=$(mktemp -d "${TMPDIR:?}/floor129.XXXXXXXX")
c++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic replay74.cpp -o "$scratch/replay66"
python3 -IB cut66.py "$scratch/replay66"
python3 -IB decode66.py
c++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic signatures66.cpp -o "$scratch/signatures66"
"$scratch/signatures66" ../../../lean/MathProofs/Erdos151/RamseyLocal66Spoke[0-9]*.lean
python3 -IB floor129.py
python3 -IB loss129.py
python3 -IB good_six.py
python3 -IB double_blocks.py
```

[cut66.py](cut66.py) uses [replay74.cpp](replay74.cpp) on the four cases at order 18 and the seven at order 25 in §§700–701. Rows are ordered by size and then mask. The exact total and miss tests are applied before numbering. In the table, used inputs have at least one restoration and images are distinct outputs within each line.

| Target order | Core order and edges | Inputs | Used | Lists | Images |
| ---: | --- | ---: | ---: | ---: | ---: |
| 18 | 14 and 20 | 1 | 1 | 2,522 | 263 |
| 18 | 14 and 21 | 16 | 14 | 4,161 | 374 |
| 18 | 13 and 15 | 1 | 1 | 5,380 | 87 |
| 18 | 13 and 16 | 4 | 4 | 7,030 | 326 |
| 25 | 20 and 44 | 15 | 15 | 17,462 | 9,414 |
| 25 | 19 and 37 | 11 | 10 | 13,064 | 7,724 |
| 25 | 19 and 38 | 417 | 374 | 75,180 | 20,193 |
| 25 | 19 and 39 | 10,447 | 3,056 | 119,680 | 21,420 |
| 25 | 18 and 30 | 1 | 1 | 16 | 2 |
| 25 | 18 and 31 | 15 | 12 | 10,774 | 3,451 |
| 25 | 18 and 32 | 382 | 236 | 72,779 | 17,593 |

The unions have 382 and 21,493 tables. With no optional arguments the generator compares all 2,298 `RamseyLocal66*.lean` files and the filename set. For a regenerated copy pass `--write` with a separate empty directory. The generator uses the nine-position union condition where a row could repeat. The maxima after this step are four, five, six, seven and eight on 60, 17,591, 3,764, 77 and one tables respectively.

[decode66.py](decode66.py) reconstructs the 19,093 and 308,955 positive witnesses using the numberings and local target indices. It checks all 11,310 input specifications, including the 10,192 whole searches and 11,440 intervals covering the other 1,118 inputs. It checks use of each target and the two-mask keys of §682. The longest list has 195 codes. Use the generator for exhaustiveness.

The [65-edge family](#two-uses-of-the-19-vertex-family) now carries a fourth conclusion on its 10,447 tables of order 19 with 39 edges. To check those inherited inputs and the adjoining 75-edge witnesses use the same scratch executable.

```sh
python3 -IB cut65.py "$scratch/replay66"
python3 -IB decode65.py
python3 -IB decode75.py
python3 -IB floor128.py
```

### Independent checks at 66 edges

[signatures66.cpp](signatures66.cpp) reads the full set of numbered order-25 tables directly. It enumerates independent sets in increasing vertex order. A maximal row has full closed neighborhood. Its signature is the bit set of sevens it misses. For a direct maximum search the checker groups mutually incompatible rows greedily and uses at most one row per group. Before imposing the union condition, 65 tables admit eight distinct rows. Exactly 64 have an empty signature and all 64 drop to seven when every pair must cover at least nine positions. The sole survivor has one eight-row selection. The checker tests misses for every independent set, then counts forced singleton intersections at equality.

[floor129.py](floor129.py) checks the two inner windows, the six required deletions at 128 edges and the exceptional table, using a separate search without the union test on that table. The output has 55 forced entries. All 1,156 ordered adjacency comparisons against `Erdos151.base34` pass. That graph itself has two degree-eight cuts leaving 66 edges, so the improved deletion floor in the long tests needs the copy exclusion. The script also recounts the sparse cases.

[loss129.py](loss129.py) assumes this improved floor and checks §§708–713. It tests 24 degree profiles, 5,066 local prices and 764 reverse charges. The 399 and 846 choices at six blanks leave thirteen cases needing the strict inequality, all with nineteen private vertices. This removes eleven entries at 129 edges.

### Two counts at 132 edges

[good_six.py](good_six.py) checks §715 and counts graphs on the eight doubles of (2,24,40) at 132 edges. It uses ten representatives under permutations of the six marks, keeps every triangle-free edge set joining only disjoint labels on each representative and weights the counts by orbit size. It also counts graphs failing the two-contact condition on at least one good six.

[double_blocks.py](double_blocks.py) uses all 2,625 labelled inventories directly. Since the two disjoint labels of an eligible edge determine its only possible completing label, the triangles share no edges. Multiply the choices for each triangle and each remaining edge, tracking the number of edges and which good marks have appeared once or at least twice. The two methods agree at each size from zero to twelve. Of the 19,271,400 graphs, 16,939,635 pass. Of the 2,331,765 exclusions, 2,294,400 have two to twelve edges. Extending any of these graphs to the full layer is a separate question.

See [tranche 92 evidence](../../../VERIFY-179.md#tranche-92-2026-12-28) for the runs, output digests and pending Lean checks.

## The last profile at 132 edges

Run from this directory with assertions enabled and private scratch outside the checkout. Use the C locale before expanding the filenames. The two signature programs print progress on stderr. Keep their stdout for the second passes. The commands below do not change the checkout.

```sh
export LC_ALL=C
scratch=$(mktemp -d "${TMPDIR:?}/floor117.XXXXXXXX")
family=../../../lean/MathProofs/Erdos151
c++ -std=c++17 -O3 -march=native signatures75.cpp -o "$scratch/signatures75"
"$scratch/signatures75" "$family"/RamseyLocal75Spoke[0-9]*.lean > "$scratch/signatures75.log"
python3 -IB six75.py "$scratch/signatures75.log"
c++ -std=c++17 -O3 -march=native signatures66.cpp -o "$scratch/signatures66"
"$scratch/signatures66" "$family"/RamseyLocal66Spoke[0-9]*.lean > "$scratch/signatures66.log"
python3 -IB seven66.py "$scratch/signatures66.log"
python3 -IB decode75.py
python3 -IB decode65.py
python3 -IB decode66.py
python3 -IB floor128.py
python3 -IB floor129.py
python3 -IB loss129.py
python3 -IB good_six.py
python3 -IB double_blocks.py
python3 -IB floor117.py
```

[signatures75.cpp](signatures75.cpp) now prints the one 26-vertex table with six compatible rows. [six75.py](six75.py) checks the literal used by the Lean source and finds the independent five missed four times. [signatures66.cpp](signatures66.cpp) identifies the 78 tables at 25 vertices needing more than the initial seven-row signature test. [seven66.py](seven66.py) validates the proof lines in all 21,493 tables, checks the 64 exclusions of rows meeting every seven, and tests 106,863 remaining lists. All 88 surviving lists cost at least 44 entries. The older eight-row union test still applies at order 34. The [full regeneration commands](#eight-rows-at-66-edges) remain available separately. [floor117.py](floor117.py) checks the new deletion line, the blank charge and the 13 scalar exclusions.

### Placement and double contacts

```sh
c++ -std=c++17 -O3 -march=native replay74.cpp -o "$scratch/restore"
python3 -IB placements93.py "$scratch/restore"
python3 -IB six_contacts93.py
c++ -std=c++17 -O3 -march=native -Wall -Wextra triangle93.cpp -o "$scratch/triangle93"
"$scratch/triangle93"
python3 -IB contacts132.py
```

[placements93.py](placements93.py) checks the four independent marks of §§729–733. It reads the 25/66 tables and restores exact lists at 24/56 and 24/57. At 27 vertices the replay covers both 84 and 85 edges, including all 417 inputs at 19/38. It uses the existing §658 exclusion at 19/39 and tests all rows within budget at 22/60. Synthetic examples exercise the positive placement branch at each order.

[six_contacts93.py](six_contacts93.py) checks the arithmetic in the reverse count and enumerates all eligible triangle-free double graphs on each of the ten label representatives. Its five count columns show the original count, §715, the new bounds in Lean source, the external placement gains at 24 and 25, then the stronger bound at linked sixes. The weighted totals are 19,271,400, 16,939,635, 2,968,755, 141,300 and 2,880. The last count consists of eight graphs each on representatives 7 and 9, both of weight 180.

Run **both** of the final checks. [contacts132.py](contacts132.py) reconstructs the inequalities and checks each entry of [contacts132.json](contacts132.json) by integer addition and multiplication. No optimizer is needed. Each key starts with the inventory index and eight adjacency masks. Each list gives zero-based inequality indices and positive integer multipliers. The eight certificates for family 7 give direct contradictions. For each family 9 graph seven certificates establish the restrictions of §738. The eighth assumes the two contact lower bounds of §740.

[triangle93.cpp](triangle93.cpp) supplies these lower bounds. The first column is the blank adjacency indicator. The next two masks specify their contacts to group Z and the fourth gives their contacts to double YZ. Independent blanks with three regular groups and one blank hit by YZ give no triangle-free product. This accounts for the extra contact in the remaining independent cases. Across all seven normalized cases the program finds 337,856 contact choices, all with independent sevens.

This excludes the last 132-edge profile externally. The formal endpoint test remains a hypothesis. See the [tranche 93 record](../../../VERIFY-179.md#tranche-93-2026-12-28) for the checked scope and digests.

## Forty incidences and six sparse exclusions

Run from this directory with assertions enabled. Use the [preceding commands](#the-last-profile-at-132-edges) to rerun `decode65.py`, `decode66.py`, `signatures66.cpp` and `seven66.py` for the inherited tables. The two new scalar checks need no generated files.

```sh
python3 -IB floor117.py
python3 -IB endpoint94.py
python3 -IB excess94.py
```

[endpoint94.py](endpoint94.py) starts with one positive placement control, then reads all 396 stored 25/65 tables and the two exceptional 25/66 tables of §721. None admits the four marks of §744. On both positive-label inventories at 131 it uses [five_load.py](five_load.py) to order labels, [five_rows.py](five_rows.py) for weighted graphs and blank contacts, and [private_rows.py](private_rows.py) to match the private counts. It tests 47 assignments of the six blank sums at p = 23. At p = 24 the last graph fails before this step. These are the exclusions (4,23,40) and (4,24,40).

[excess94.py](excess94.py) reconstructs the 167 prior entries at 129. For the seven entries of excess six it chooses labels, the edges among the six triples and the two sevens, and the private sizes in the remaining 26 vertices. It tests the restored pairs and then the neighbors required by each independent subset of the first eight vertices. At (4,24,42) both sevens must be private, leaving 174 assignments. The other six profiles fail, for an intermediate external sparse count of 161 + 78 = 239. No complete graph is inferred from an assignment.

### Searching the 67-edge cuts

[seeds94.py](seeds94.py) writes the input for [restore94.cpp](restore94.cpp). The first job constructs the 14/23 family for the second. That job constructs the 19/40 family for the third. Other inputs come from the cap-four generator and the earlier covers, including all 382 stored 18/32 images. The bounds and branch lists are in §754. The callback in [replay74.cpp](replay74.cpp) gives each exact list to a minimum-score test before [number94.hpp](number94.hpp) renumbers by permutations. Only equality of complete tables permits a merge. Progress lines give the outer order, cut order and edge count, number of inputs, lists, lists retaining a minimum root and distinct numbered outputs in that branch.

```sh
export LC_ALL=C OMP_NUM_THREADS=3
scratch=$(mktemp -d "${TMPDIR:?}/cover94.XXXXXXXX")
c++ -O3 -std=c++17 -march=native -Wall -Wextra -fopenmp restore94.cpp -o "$scratch/restore94"
c++ -O3 -std=c++17 -march=native -Wall -Wextra -fopenmp spokes94.cpp -o "$scratch/spokes94"
python3 -IB seeds94.py > "$scratch/in"
python3 -IB cover94.py --control > "$scratch/control"
"$scratch/spokes94" < "$scratch/control" > "$scratch/rows" 2> "$scratch/progress"
python3 -IB cover94.py --check-control "$scratch/control" "$scratch/rows" "$scratch/progress"
```

[spokes94.cpp](spokes94.cpp) lists maximal independent rows of sizes five to seven and tests all compatible eight-row lists with at least 54 entries. An independent seven avoided by two rows disqualifies that pair. It tests all subsets of the chosen rows against independent sets in the uncovered positions as entries are removed. Stderr gives cumulative tables, tables admitting an enlarged list, enlarged lists and distinct surviving row lists summed over tables. Stdout gives zero-based table numbers and sorted masks.

[cover94.py](cover94.py) compares each accepted graph against the reference and its one- and two-edge extensions. There are thirteen possible single additions. A pair of additions must have disjoint endpoints. For every match the program checks the resulting permutation on every directed edge of the reference. The control run recovers the actual rows on all six known cuts and checks 54 row lists. A second small replay uses the entire first branch at 25/67.

```sh
sed -n '356,358p' "$scratch/in" | sed '1s/ 10$/ 1/' > "$scratch/first"
"$scratch/restore94" < "$scratch/first" > "$scratch/tables" 2> "$scratch/counts"
"$scratch/spokes94" < "$scratch/tables" > "$scratch/rows" 2> "$scratch/progress"
python3 -IB cover94.py --sample "$scratch/tables" "$scratch/rows" "$scratch/progress"
```

That branch gives 128 tables, seven enlarged lists on three tables and thirteen accepted lists, all containing the reference. For the full search use the entire input and match the final table counts before interpreting the output.

```sh
"$scratch/restore94" < "$scratch/in" > "$scratch/out" 2> "$scratch/counts"
test "$(awk '/^25 total /{print $3}' "$scratch/counts")" -eq "$(wc -l < "$scratch/out")"
"$scratch/spokes94" < "$scratch/out" > "$scratch/final" 2> "$scratch/progress"
python3 -IB full94.py "$scratch/in" "$scratch/counts" "$scratch/out" "$scratch/final" "$scratch/progress"
```

[full94.py](full94.py) verifies the digests of the seed data, the restoration log and the complete numbered stream, including 613,285 distinct tables at 25/67. It checks the cumulative counts through the final batch. The pair test leaves 181,552 enlarged lists on 1,178 tables. Only five tables have any possible actual rows. On these five the Python test independently enumerates all maximal rows, then checks §706 on each list of eight with disjoint signatures. It tries every possible deletion of optional entries down to 54 entries. Both implementations give the same seventeen lists.

Every list is checked for a spanning copy. The reverse pass starts with the reference graph and its additions, taking every 67-edge cut. The two sets of full graphs agree up to renumbering, as do the two sets of cuts. This excludes the entire 129-edge part of the long test externally, leaving 78 at 130. See the [tranche 94 record](../../../VERIFY-179.md#tranche-94-2026-12-28) for digests. Sample mode alone does not establish exhaustiveness.

## Seven rows at equality

For [§§760–781](../paper.md) run from this directory with Python assertions enabled and a private scratch directory. The C++17 engines use the installed compiler. The commands below do not build Lean or either PDF.

```sh
set -eu
export LC_ALL=C
scratch=$(mktemp -d "${TMPDIR:-/tmp}/erdos151-95.XXXXXXXX")
family=../../../lean/MathProofs/Erdos151
python3 -IB decode65.py
python3 -IB decode66.py
python3 -IB floor117.py
c++ -std=c++17 -O3 -march=native signatures66.cpp -o "$scratch/signatures66"
"$scratch/signatures66" "$family"/RamseyLocal66Spoke[0-9]*.lean > "$scratch/signatures66.log"
python3 -IB seven66.py "$scratch/signatures66.log"
python3 -IB price95.py
```

[seven66.py](seven66.py) checks the source tables and the 106,863 seven-row lists. Of 88 surviving enlarged lists only three have price 44, all on table 19166. Test just the seven occupied slots of the forced tuple. Each list of shortened rows misses one of the [three independent triples](../../../lean/MathProofs/Erdos151/RamseyRecheck95.lean) at least six times. [price95.py](price95.py) checks the local inequalities, equality cases, 45 ordered row-pair cases and the difference between the 78 and 73 profiles under §758. It assumes the graph floors and the neighbor loss bound.

### Restored cuts at four blanks

```sh
c++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic replay74.cpp -o "$scratch/replay74"
python3 -IB endpoint95.py
python3 -IB endpoint95cuts.py "$scratch/replay74" > "$scratch/stream"
python3 -IB endpoint95profiles.py "$scratch/stream"
python3 -IB endpoint95last.py
```

[endpoint95.py](endpoint95.py) checks the two exceptional 25/66 tables directly and the separate loss argument of §780. [endpoint95cuts.py](endpoint95cuts.py) regenerates the 51 and 3,419 tables at 24/56 and 24/57. It checks the stream digest on reading and adds the 396 tables at 25/65. The four-mark records have counts 3, 391 and 90. They preserve private groups, positive labels and the number of blank edges.

[endpoint95profiles.py](endpoint95profiles.py) tests the three remaining four-blank profiles at 131 with the strengthened floors. The 1,200 surviving graphs at p = 20 all require equality. For the resulting 1,218 choices including the blank edge count, [endpoint95last.py](endpoint95last.py) rules out a required placement on 25/66. Its independent quadruple counts by blank edge count zero through four are 0, 243, 70, 16, 0. No case with two edges has five doubles. These exclusions use the [prior 67-edge computation](#searching-the-67-edge-cuts).

### Inner stages for the 68-edge cuts

```sh
c++ -O3 -std=c++17 -march=native -Wall -Wextra -fopenmp restore94.cpp -o "$scratch/restore"
python3 -IB seeds95.py > "$scratch/in"
sed '/^25 68 /,$d' "$scratch/in" > "$scratch/inner.in"
OMP_NUM_THREADS=1 "$scratch/restore" < "$scratch/inner.in" > "$scratch/inner.tables" 2> "$scratch/inner.log"
python3 -IB window95.py "$scratch/inner.log"
```

[seeds95.py](seeds95.py) supplies the inputs in dependency order. [restore94.cpp](restore94.cpp) distinguishes an empty completed stage from a missing one. [window95.py](window95.py) compares ten minimum-score lists against the Lean definitions and checks the nine inner stages against the recorded counts and digest. An independent pass on the unique 13/15 input finds 429 independent subsets, including 60 fives. No three rows of total size six pass even the pair test. The inner run emits diagnostics on stderr and no order-25 tables. The complete input also contains the outer 25/68 search. That search remains incomplete and is unnecessary for the exclusions above. See the [verification record](../../../VERIFY-179.md#tranche-95-2026-12-28).

### Controls and the 17-vertex inputs at 25/68

For a 130-edge graph the eight rows must contain 130 − 68 − 8 = 54 entries. Use the same lower limit as in §755. The default mode of [spokes94.cpp](spokes94.cpp) retains the 67-edge check. Run with `--68` for these 68-edge inputs. Use the same scratch directory, restoration binary and signatures binary as above.

```sh
export OMP_NUM_THREADS=3
c++ -std=c++17 -O3 -march=native -Wall -Wextra -fopenmp spokes94.cpp -o "$scratch/spokes"
python3 -IB cover95.py --control > "$scratch/control"
"$scratch/spokes" --68 < "$scratch/control" > "$scratch/control.out" 2> "$scratch/control.log"
python3 -IB cover95.py --check-control "$scratch/control" "$scratch/control.out" "$scratch/control.log"
python3 -IB seeds95.py --only17 > "$scratch/part.in"
"$scratch/restore" < "$scratch/part.in" > "$scratch/part.tables" 2> "$scratch/part.log"
"$scratch/spokes" --68 < "$scratch/part.tables" > "$scratch/part.out" 2> "$scratch/part.counts"
python3 -IB cover95.py --sample "$scratch/part.tables" "$scratch/part.out" "$scratch/part.counts"
"$scratch/signatures66" --only17 < "$scratch/part.tables" > "$scratch/maxima"
python3 -IB branch17.py "$scratch/part.in" "$scratch/part.log" "$scratch/part.tables" \
    "$scratch/part.out" "$scratch/part.counts" "$scratch/maxima"
```

[cover95.py](cover95.py) takes every 68-edge cut at degree eight in every legal one-edge addition to the reference graph. The engine recovers all 120 original row lists. The search gives 822 enlarged lists and 1,860 actual lists on these controls. The check tests independent subsets directly on the accepted rows and verifies the spanning maps on all 420 lists at 130 edges. The other lists have 131 or 132 edges.

In the three branches on 17 vertices, 17/24 gives no input. The other two give 1,994 and 511 tables. No packing meets the length and pair tests. [signatures66.cpp](signatures66.cpp) with `--only17` independently enumerates all independent subsets, keeping all maximal rows regardless of length. It bounds the size of a family of distinct rows with disjoint missed-seven signatures. When this alone does not give a bound below eight, or a signature is empty, it also requires pair unions of size at least nine. Such unions always prevent repetitions. The resulting upper bounds are five, six and seven on 1,494, 979 and 32 tables. [branch17.py](branch17.py) checks the restricted inputs, branch counts, digest and ordering of the 2,505 tables and the two outputs. This rules out these branches for a 130-edge graph. This left ten branches before tranche 96.

## Four more branches at 25/68

For [§§782–791](../paper.md) use the checks directory and a fresh private scratch directory. Keep assertions enabled. [five96.py](five96.py) regenerates all six layouts from [§569](missed_leaves.py), checks them against the Lean lists and tests all graphs on the five sixes with both seven-to-six choices. The fifteen possible matchings with a shared six all force a second cut with at most 61 edges. The degree-four layouts require at least 63. Minimum degree five forces 24 contacts into a set receiving only 22. At saturation this excludes exactly (3,24,43), (4,23,42) and (5,22,41) under §758.

```sh
set -eu
export LC_ALL=C OMP_NUM_THREADS=3
scratch=$(mktemp -d "${TMPDIR:-/tmp}/erdos151-96.XXXXXXXX")
python3 -IB five96.py
python3 -IB window96.py
c++ -std=c++17 -O3 -march=native -Wall -Wextra -fopenmp restore94.cpp -o "$scratch/restore"
c++ -std=c++17 -O3 -march=native -Wall -Wextra -fopenmp spokes94.cpp -o "$scratch/spokes"
c++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic score96.cpp -o "$scratch/score"
for pair in '18 30' '18 31' '19 37' '20 44'
do
    set -- $pair
    b="$scratch/$1$2"
    python3 -IB outer96.py "$1" "$2" > "$b.in"
    "$scratch/restore" < "$b.in" > "$b.g" 2> "$b.log"
    "$scratch/score" "$1" "$2" --ties < "$b.g" > "$b.tie" 2> "$b.score"
    "$scratch/spokes" --68 < "$b.g" > "$b.out" 2> "$b.cnt"
    python3 -IB branch96.py "$b"
done
cmp "$scratch/1831.tie" "$scratch/1937.tie"
python3 -IB reverse96.py "$scratch"
```

[outer96.py](outer96.py) selects one outer input and recursively includes its prerequisites in the order of [seeds95.py](seeds95.py). [window96.py](window96.py) checks the split of the twelve nonempty branches against [RamseyWindow96](../../../lean/MathProofs/Erdos151/RamseyWindow96.lean) and the deficit calculation of §790. [score96.cpp](score96.cpp) checks the numbered tables in strictly increasing numerical order, adjacency symmetry, triangle freedom, edge count, score sum and minimum degree choices. Bit d in a degree mask denotes a minimum at degree d. With `--ties` the program writes tables with more than one minimizing degree to stdout and the counts to stderr. A tie between roots of the same degree alone stays in `--single-degree`.

| Input | Tables | With enlarged lists | Enlarged lists | With actual lists | At 130 | At 131 | At 132 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 18/30 | 1,244 | 12 | 55 | 10 | 10 | 30 | 27 |
| 18/31 | 202,395 | 20 | 46 | 16 | 5 | 28 | 27 |
| 19/37 | 213,430 | 50 | 858 | 0 | 0 | 0 | 0 |
| 20/44 | 1,261 | 0 | 0 | 0 | 0 | 0 | 0 |

[branch96.py](branch96.py) checks the five file digests per branch, restoration counts and cumulative batch counts. It runs [the direct checks](cover95.py) on every accepted list and [the independent subset search](full94.py) on every positive table. The two score-74 branches share exactly 4,441 numbered tables, with identical streams on the ties. The four branches give 413,889 distinct tables. These counts concern exact table equality.

[reverse96.py](reverse96.py) tries every matching of one to three legal additions to the reference graph and every 68-edge cut at degree eight. A pendant vertex singles out the root during comparison. The rooted classes agree at 130 and 131 in these branches. At 132 there are fifty matches and four further lists. On each further graph the script checks that deleting **any** edge creates an independent nine, and that the sevens induce maximum degree two. There are two such graphs up to unrooted isomorphism. The exclusion at §789 uses the external gains of §§729–730. The unmarked copy test in the new source is at 130 only.

## First-row intervals at 19/38 and 20/45

Run from this directory. [budget_rows.py](budget_rows.py) with `--large` selects the two large inputs from §154. The two external searches check all 1,854 decisions. [budget_intervals.py](budget_intervals.py) partitions the first mask using the full width of each compatibility filter. A final test on one first mask stays together even when it alone gives more than 24 lists. Neither the comparison count nor the list count is a memory bound.

```sh
python3 -IB budget_rows.py --large
python3 -IB interval96.py
```

The first command regenerates and compares 144 Lean sources byte for byte. For generation only, add `--write` with an existing empty scratch directory. The second command checks the committed chains, guards, theorem names, charging modes, interval coverage and references independently of the scheduling model.

| Input | Files before root | Decisions | Intervals | Extra guards | Reused six-row proofs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 19/38 | 98 | 417 | 6,175 | 0 | 0 |
| 20/45 | 44 | 1,437 | 2,728 | 8 | 475 |

Each chain begins with one interval in `Part000`. Later files have at most 64 intervals besides the guards. Check imports in order, with a single build in this worktree and `-M49152` on every Lean command. After the first modules have been built, [interval96.py](interval96.py) can extract individual proofs verbatim from the other modules. For example, in a configured Lean environment with the first modules on `LEAN_PATH` and the private directory from the preceding replay, use

```sh
python3 -IB interval96.py --case 20 274 --higher > "$scratch/Case274.lean"
python3 -IB interval96.py --case 20 0 > "$scratch/Case0.lean"
lean -M49152 -j1 "$scratch/Case274.lean"
lean -M49152 -j1 "$scratch/Case0.lean"
for g in 0 1 2
do
    python3 -IB interval96.py --case 19 416 --group "$g" > "$scratch/Case416Group$g.lean"
    (cd "$scratch" && LEAN_PATH="$scratch:$LEAN_PATH" lean -M49152 -j1 "Case416Group$g.lean" -o "Case416Group$g.olean")
done
```

The first test uses the missed fives of §795 for orders 27 and 28. The second includes the ordinary order-25 check. The loop checks the last 19/38 input in three groups. Only the third group joins all nine intervals. These tests check individual joins. The [verification record](../../../VERIFY-179.md#tranche-96-2026-12-30) distinguishes their scope from a build of either complete chain.

## The two branches at score 76

Keep the same checks directory, environment, three binaries and private scratch directory as in [the first four branches](#four-more-branches-at-2568). Use the current sources. The outer stage starts from 382 and 417 ordered inputs respectively. Only the unsliced outputs receive table indices for the spoke search.

```sh
for pair in '18 32 382' '19 38 417'
do
    set -- $pair
    b="$scratch/$1$2"
    python3 -IB outer96.py "$1" "$2" > "$b.in"
    "$scratch/restore" < "$b.in" > "$b.g" 2> "$b.log"
    "$scratch/score" "$1" "$2" --ties < "$b.g" > "$b.tie" 2> "$b.score"
    "$scratch/restore" --range 0 128 < "$b.in" > "$b-from0.g" 2> "$b-from0.log"
    "$scratch/restore" --range 128 "$3" < "$b.in" > "$b-from128.g" 2> "$b-from128.log"
    python3 -IB ranges96.py "$b" "$b-from0" "$b-from128"
    "$scratch/spokes" --68 < "$b.g" > "$b.out" 2> "$b.cnt"
    python3 -IB branch96.py "$b"
done
cmp "$scratch/1832.tie" "$scratch/1938.tie"
python3 -IB reverse96.py --score76 "$scratch"
```

[ranges96.py](ranges96.py) requires adjacent half-open ranges from zero to the full input count, identical earlier stages, additive list counts and strictly increasing outputs. It merges the two streams numerically and checks the combined stream against the unsliced run byte for byte. There are 193,962 and 265,551 repeated tables across the two ranges respectively. Across branches the 982,158 ties agree exactly, leaving **4,930,300 distinct numbered tables**.

| Input | Tables | With enlarged lists | Enlarged lists | With actual lists | At 130 | At 131 | At 132 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 18/32 | 2,739,662 | 3,277 | 240,052 | 5 | 5 | 12 | 8 |
| 19/38 | 3,172,796 | 14,562 | 6,352,317 | 0 | 0 | 0 | 0 |

[branch96.py](branch96.py) records all ten SHA-256 digests. Independent enumeration on the five positive tables agrees with the accepted lists. [reverse96.py](reverse96.py) matches all rooted classes in both directions at each size. The five 130-edge lists reduce to four classes after forgetting the root. This completes two further branches externally.

## The four higher-score samples

These are partial streams. Reproduce the first 128 outer inputs per branch with the same three binaries.

```sh
for pair in '18 33' '18 34' '19 39' '19 40'
do
    set -- $pair
    b="$scratch/$1$2-pre"
    python3 -IB outer96.py "$1" "$2" > "$b.in"
    "$scratch/restore" --range 0 128 < "$b.in" > "$b.g" 2> "$b.log"
    "$scratch/score" "$1" "$2" --priority < "$b.g" > "$b.filtered" 2> "$b.priority"
    if test -s "$b.filtered"
    then
        "$scratch/spokes" --68 < "$b.filtered" > "$b.out" 2> "$b.cnt"
        python3 -IB cover95.py --sample "$b.filtered" "$b.out" "$b.cnt"
    fi
done
python3 -IB priority96.py "$scratch"
```

The score check verifies the local degree inequality and the exact balance of [RamseyHigh96](../../../lean/MathProofs/Erdos151/RamseyHigh96.lean). [priority96.py](priority96.py) independently recomputes every minimizing branch and compares the filtered streams. If any minimum belongs to the previous eight branches, the table is assigned there. Otherwise use a minimum of greatest degree. Deferral to another branch can put the table outside that branch's sample.

| Input | Total inputs | Lists in range | At minimum | Tables | Earlier branch | Other high branch | Retained here |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 18/33 | 8,652 | 207,409 | 124,730 | 112,674 | 23 | 0 | 112,651 |
| 18/34 | 160,573 | 1,404,967 | 19,747 | 18,537 | 190 | 0 | 18,347 |
| 19/39 | 10,447 | 2,645,561 | 1,254,407 | 1,009,472 | 773 | 806,196 | 202,503 |
| 19/40 | 172,534 | 13,454 | 105 | 92 | 1 | 91 | 0 |

At the sample stage all four higher-score branches remained open. The masks allowed at 18/33 and 18/34 are 64 and 96. At 19/39 and 19/40 only 32 is allowed. All counts in this table precede the spoke test.

On the retained tables, 292, 4 and 1,306 tables in the first three branches respectively admitted enlarged lists. There were 8,454, 40 and 61,449 enlarged lists. No actual list survived on any of these samples. The fourth filtered stream was empty.

## Price certificates and spanning maps

See [Sections 806–817](../paper.md) and the [tranche 97 build record](../../../VERIFY-179.md#tranche-97-2026-12-30). Run from this checks directory. Use an absolute private scratch path outside the checkout. No optimization package is needed for the integer checks.

```sh
python3 -IB weights97.py
python3 -IB paired97.py
python3 -IB positive97.py
python3 -IB weights97.py --case 6 272 > "$scratch/Shared.lean"
out="$scratch/chain97/MathProofs/Erdos151"
python3 -IB chain97.py --write "$out"
python3 -IB chain97.py --check "$out"
python3 -IB joins97.py "$out" > "$scratch/Joins.lean"
```

[weights97.py](weights97.py) reads the mask tables in source order. A [price record](weights97.json) gives the degree, zero-based index, length coefficient, minimum, weights in order of increasing independent six-mask, and the nonzero (mask, weight) pairs for fives. For a row R charge its length times the coefficient plus the weights of the test sets it misses. Each missed six costs at most one weight in the sum over all rows, each missed five at most two. The verifier recomputes the minimum, including the empty row. The [Lean proof](../../../lean/MathProofs/Erdos151/RamseyWeighted97.lean) uses membership in the independent-set list and the survivor tests. The same file of prices covers both higher orders on 20/45.

| Table | Degree | Budget | Only sixes | Also fives | Decisions |
| --- | ---: | ---: | ---: | ---: | ---: |
| 19/38 | 5 | 21 | 386 | 18 | 404 |
| 20/45 | 4 | 15 | 444 | 35 | 479 |
| 20/45 | 6 and 7 | 31 and 40 | 468 | 11 | 958 |

[chain97.py](chain97.py) emits a second source route. It preserves the 527 original intervals and their joins for indices 0, 2, 4–10, 19 and 42–44 on 19/38. All other decisions use prices. Compile the generated part modules of each stem in lexical order followed by its unsuffixed root. The two stems are `RamseyWeight97Q19E38` and `RamseyWeight97Q20E45`. Their proofs live under `PackedCuts.WeightCases97`. The `--write` destination must be new or empty. The comparison covers all 1,544 files, the mask order, the exact price literals, all 1,854 conclusions and the 32-table joins. [joins97.py](joins97.py) isolates 76 joins, giving each its inputs as explicit hypotheses. These checks leave the concrete full chains open in Lean.

The [new supporting line](../../../lean/MathProofs/Erdos151/RamseySlope97.lean) needs the single 18/30 table with 114 weighted sixes at order 25. Its strict gap is six. The use of 19/38 persists. [paired97.py](paired97.py) checks a second argument on the thirteen remaining indices in the case of degrees five and six only. Four fail the neighbor degree test. Across the other nine, 41 possible opposite unions give 8,814 pairs of three-rows and zero compatible triples. This calculation assumes the earlier floors, the 19/37 exclusion, the numbering at 19/38 and the 404 price exclusions.

[positive97.py](positive97.py) reconstructs the five tables of §758 and compares [the data for Lean](../../../lean/MathProofs/Erdos151/RamseyPositive97.lean) byte for byte. Add `--write` to emit source. The five canonical tables have 676, 628, 625, 621 and 616 maximal rows. Their independent seven counts are 674, 622, 614, 614 and 606. The pair test gives 4, 1, 2, 1 and 1 lists. One list on the third table misses the independent pair of mask 17825792 in seven places. The eight other lists force 54 entries on the first table and 55 elsewhere. The spanning maps need only these entries. [RamseyCover97](../../../lean/MathProofs/Erdos151/RamseyCover97.lean) separates the numbering, negative and positive tests that still need Lean coverage.

## Completing the 18/33 stream

Here `previous` is the directory with the earlier [128-input samples](#the-four-higher-score-samples). The new scratch directory is distinct. Compile [restore94.cpp](restore94.cpp), [score96.cpp](score96.cpp) and [spokes94.cpp](spokes94.cpp) as above. Use the current score checker, which adds an optional histogram on retained tables. The `--low` stream keeps tables with at most eight vertices scoring 78 or 80. All comparisons include ties.

```sh
set -eu
b="$scratch/1833"
p="$previous/1833-pre"
python3 -IB outer96.py 18 33 > "$b.in"
test ! -e "$p.in" || cmp "$b.in" "$p.in"
"$scratch/restore" --range 128 8652 < "$b.in" > "$b-end.g" 2> "$b-end.log"
python3 -IB merge97.py "$p" "$b-end" > "$b.g"
"$scratch/score" 18 33 --priority < "$b.g" > "$b.filtered" 2> "$b.priority"
"$scratch/score" 18 33 --low < "$b.g" > "$b.low" 2> "$b.hist"
"$scratch/spokes" --68 < "$b.low" > "$b.out" 2> "$b.cnt"
python3 -IB cover95.py --sample "$b.low" "$b.out" "$b.cnt"
python3 -IB remainder97.py "$b.filtered" "$b.low" "$p.filtered" > "$b.rest"
python3 -IB stream97.py "$scratch" "$p" > "$scratch/overlap"
"$scratch/spokes" --68 < "$scratch/overlap" > "$scratch/overlap.out" 2> "$scratch/overlap.cnt"
split -d -l 500000 "$b.rest" "$scratch/range-"
for r in "$scratch"/range-??
do
    "$scratch/spokes" --68 < "$r" > "$r.out" 2> "$r.cnt"
done
python3 -IB totals97.py "$scratch" "$p"
```

[merge97.py](merge97.py) verifies the earlier stages and the adjacent input ranges, comparing complete tables in numerical order. There are 25,118,697 lists and 12,834,371 at a minimum. The two streams overlap in 82,434 tables. Of 5,224,235 distinct tables, 1,863 go to an earlier branch and 5,222,372 remain. [remainder97.py](remainder97.py) removes both the 257,475 low-count tables and the earlier 112,651 retained tables. The intersection has 4,190 tables with no enlarged lists. [stream97.py](stream97.py) recomputes every degree and score and compares each subsequence. [totals97.py](totals97.py) checks that the ten ordered parts reproduce the remaining 4,856,436 tables byte for byte and verifies all progress counts and empty outputs. Among all 5,222,372 retained tables, 9,068 have enlarged lists, giving 1,178,858 enlarged lists and no actual list. The retained stream has SHA-256 `b2e2181901c9d5fafd4f62d8bc8803ad692d55f72d8c998c838e22ceebddc2de`.

## All minimum roots at 19/40

Start from the [earlier samples](#the-four-higher-score-samples) as for 18/33. Keep the compiler assertions enabled. The two original ranges must have their unfiltered outputs. The remaining ranges use the restricted search. Keep timing information outside the individual logs. Use Bash for this example.

```bash
set -eu
b="$scratch/1940"
p="$previous/1940-pre"
python3 -IB outer96.py 19 40 > "$b.in"
test ! -e "$p.in" || cmp "$b.in" "$p.in"
"$scratch/restore" --range 128 640 < "$b.in" > "$b-next.g" 2> "$b-next.log"
"$scratch/score" 19 40 --priority < "$b-next.g" > "$b-next.filtered" 2> "$b-next.priority"
c++ -O3 -std=c++17 -march=native -Wall -Wextra -fopenmp priority97.cpp -o "$scratch/priority97"
"$scratch/priority97" --cores < "$b.in" > "$b.cores"
"$scratch/priority97" --range 128 640 < "$b.cores" > "$b-check.g" 2> "$b-check.log"
cmp "$b-next.filtered" "$b-check.g"
"$scratch/priority97" --range 640 8192 < "$b.cores" > "$b-a.g" 2> "$b-a.log"
prefixes=("$p" "$b-next" "$b-a")
for ((a=8192; a<172534; a+=4096))
do
    z=$((a+4096))
    if ((z>172534)); then z=172534; fi
    printf -v r '%s-q%06d' "$b" "$a"
    "$scratch/priority97" --range "$a" "$z" < "$b.cores" > "$r.g" 2> "$r.log"
    prefixes+=("$r")
done
python3 -IB forty97.py "${prefixes[@]}" > "$b.full" 2> "$b.summary"
"$scratch/score" 19 40 --priority < "$b.full" > "$b.filtered" 2> "$b.score"
cmp "$b.full" "$b.filtered"
"$scratch/spokes" --68 < "$b.full" > "$b.out" 2> "$b.cnt"
python3 -IB cover95.py --sample "$b.full" "$b.out" "$b.cnt"
python3 -IB roots97.py "$b.cores" "$b.full" "${prefixes[@]}"
```

[priority97.cpp](priority97.cpp) restores the order-14 and order-19 stages before slicing. It then enumerates five independent rows of total size 23 in size and mask order. The first row has length at most four, the third at least four and the last two at least five. The sum left after three choices determines the last two lengths. The search allows repetitions, checks all independent sixes for pair compatibility and checks each larger subset of spokes by the independence number on the complement of its union. It charges the bound of §820 once with no other rows and again with all overlaps. Before numbering it requires every vertex to have score at least 80, with equality allowed only at degree five.

* The input SHA-256 is `eb05a242a6752df14503ef923f5d5c73f4782157ca19afad98e4fe1331f1e1fa`. The 172,534 ordered cores have SHA-256 `b1c4865b704ce8ddcf8eb7f7fbb4ac44de757633a1a7a6a88cc86496ececc07a`.
* On inputs 128–639 the two routes agree byte for byte on five tables. The unrestricted route has 540,971 lists, 12,105 at a minimum and 11,223 tables. After input 639 the restricted route checks 14,731,625 lists at the final vertex test and retains 2,029. The earlier 128 inputs have no retained table.
* [forty97.py](forty97.py) checks the range partition, the logs, numerical order and the score of each vertex, including the number of minimizing vertices and the independent triple. The 44 ranges give 1,756 numbered outputs. After 1,505 repetitions there are **251 distinct tables**, SHA-256 `8d4bae56bdf5a837a2b384c6f4c0df846161bc020fb889dab4b9f1d0b49d152e`. None has an enlarged list.
* [roots97.py](roots97.py) checks the output in reverse. It deletes all 2,043 minimizing roots and keeps every numbering giving the minimum order-19 table. The 2,034 distinct pairs of a core and a sorted row list on 1,591 cores reproduce all the range outputs and the restricted list counts. A separate canonical numbering finds 251 graphs. A Python search of all maximal rows and their missed sevens confirms the absence of enlarged lists on every one. The reverse calculation tests the returned tables. Forward exhaustion relies on the enumeration above.

## Fewer maximal rows on four of the five layouts

Run [positive97.py](positive97.py) first. Then run the following checks.

```sh
python3 -IB pin97.py
python3 -IB pin97.py --case 2 > "$scratch/Pin2.lean"
```

[pin97.py](pin97.py) reads [the missed-seven weights](pin97.json) in order from layout one to four. Each record gives B, C and the positive (mask, weight) pairs. On the full pool it checks the minimum B, the minimum C outside the short list and the strict gap from §§826–827. It compares the survivors of the price test with [the Lean lists](../../../lean/MathProofs/Erdos151/RamseyShortlist97.lean) and rechecks all packings on them. [RamseyNarrow97](../../../lean/MathProofs/Erdos151/RamseyNarrow97.lean) proves the sufficient condition. The argument uses only pairwise compatibility. The pair in §813 still rejects one of the two packings on layout two.

| Layout | Weights | Gap | Maximal rows | Left | Eight-row lists |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 549 | 28 | 628 | 8 | 1 |
| 2 | 445 | 22 | 625 | 9 | 2 |
| 3 | 527 | 142 | 621 | 8 | 1 |
| 4 | 481 | 140 | 616 | 8 | 1 |

The `--case` argument accepts 1, 2, 3 or 4. Layout zero retains the full search. The 25/67 numbering and the negative test on all other tables are separate obligations.

For lower peak memory [pinparts97.py](pinparts97.py) emits seven successive pools per layout followed by a proof that their concatenation is the complete maximal-row search. It checks each pool separately using the same weights. Each layout has nine modules including the initial check on the weighted sevens. The final join uses [RamseyFour97](../../../lean/MathProofs/Erdos151/RamseyFour97.lean). From an environment with the named imports built, the pinned Lean binary and the project search path, run the following in order with an absolute scratch path.

```bash
set -eu
dir="$scratch/pins"
mkdir -p "$dir"
export LEAN_PATH="$dir:$LEAN_PATH"
for i in 1 2 3 4 join
do
    python3 -IB pinparts97.py "$i" --write "$dir" > "$dir/order-$i"
    python3 -IB pinparts97.py "$i" --check "$dir" | cmp "$dir/order-$i" -
    while read -r mod
    do
        (cd "$dir" && lean -M49152 -j1 "$mod.lean" -o "$mod.olean")
    done < "$dir/order-$i"
done
```

The four `covered` conclusions concern the displayed layouts. The join still assumes the 129-edge floor, numbering at 25/67, the outside exclusions and coverage on layout zero.

## Replaying the order-free proof

[Sections 828–835 and 842–843](../paper.md) use [prices98.py](prices98.py), [reprice98.py](reprice98.py) and [active98.py](active98.py). The last script prepares a standalone Lean source tree with two alternative block modules. It checks that all four block theorem statements agree with the corresponding [19/38](../../../lean/MathProofs/Erdos151/RamseyBlock19E38.lean) and [20/45](../../../lean/MathProofs/Erdos151/RamseyBlock20E45.lean) statements. It reads every other project module in the dependency closure directly from the checkout, including [RamseyActiveInputs](../../../lean/MathProofs/Erdos151/RamseyActiveInputs.lean), [RamseyAllH13](../../../lean/MathProofs/Erdos151/RamseyAllH13.lean) and [RamseyTwoCenters](../../../lean/MathProofs/Erdos151/RamseyTwoCenters.lean).

From this directory, set `scratch` to an absolute, private, empty directory. The generation steps use Python 3 with assertions enabled. They require neither a solver nor a previous interval proof. Use the pinned Lean 4.35.0 executable and put the matching package libraries in `LEAN_PATH`. The commands below build the full selected tree serially. The local verification record lists the imported objects reused on bakkie.

```sh
set -eu
python3 -IB active98.py --write "$scratch/proof"
python3 -IB active98.py --check "$scratch/proof"
python3 -IB witness60.py
python3 -IB two_centers.py
python3 -IB four_split.py
(
  cd "$scratch/proof"
  sha256sum -c sources.sha256
  export LEAN_PATH="$scratch/obj:$LEAN_PATH"
  while IFS= read -r source; do
    stem=${source%.lean}
    mkdir -p "$scratch/obj/$(dirname "$stem")" "$scratch/log/$(dirname "$stem")"
    lean -M49152 -j1 -DwarningAsError=true "$source" -o "$scratch/obj/$stem.olean" \
      > "$scratch/log/$stem.log" 2>&1
  done < order.txt
)
```

There are 415 modules and a final `Audit98.lean`. The audit prints the axiom dependencies of the four blocks, the six-input argument, the witness and the host theorems, then checks each declaration of all 415 modules against `propext`, `Classical.choice` and `Quot.sound`. Source generation alone establishes no Lean verification. Keep this alternative tree and its objects separate from the normal checkout build. It supplies only the four block conclusions needed here, omitting the first-mask interval lemmas.

For individual replays into three **separate** empty directories, run

```sh
python3 -IB prices98.py --write "$scratch/prices"
python3 -IB prices98.py --check "$scratch/prices"
python3 -IB prices98.py --four --write "$scratch/four"
python3 -IB prices98.py --four --check "$scratch/four"
python3 -IB reprice98.py --write "$scratch/extra"
python3 -IB reprice98.py --check "$scratch/extra"
```

The 115 ordinary modules contain the 404 direct proofs and 479 shared proofs. The 61 degree-four modules cover another 479 decisions. Each chain uses its parts in lexical order followed by its root. The natural-number check in [RamseyLane98](../../../lean/MathProofs/Erdos151/RamseyLane98.lean) uses base 2³³ and a guard bit at 2³². [RamseyPrice98](../../../lean/MathProofs/Erdos151/RamseyPrice98.lean) and [RamseyFourPrice98](../../../lean/MathProofs/Erdos151/RamseyFourPrice98.lean) convert the checked bounds into the required statements.

The other fourteen modules cover the thirteen exceptions and their join. In [reprice98.json](reprice98.json) each table record holds its zero-based index and a sequence of rounds. A round specifies a positive scale and a list of mask and weight pairs. The replay determines the current minimum, the exclusion threshold and the deleted rows from these integers. It checks disjointness against every surviving row. [RamseyReprice98](../../../lean/MathProofs/Erdos151/RamseyReprice98.lean) verifies the lower bounds again, checks the full initial enumeration and retains the later blocks in every segment. There are 1,503 rounds and 86,084 nonzero weights on sets of size three through six. No price optimization is trusted.

## The five layouts and a negative sample

Run the [six-witness search](peel98.py) and [byte comparison](cover98.py) for §§834–835. For §837 use the first-branch stream named `tables` from [the 25/67 replay](#forty-incidences-and-six-sparse-exclusions).

```sh
python3 -IB peel98.py
python3 -IB cover98.py
python3 -IB outside98.py "$scratch/tables"
python3 -IB outside98.py "$scratch/tables" --emit 31 > "$scratch/OutsideSample31.lean"
```

[RamseyCover98](../../../lean/MathProofs/Erdos151/RamseyCover98.lean) joins all five positive proofs. The pool sizes after deletion are 10, 8, 9, 8 and 8. Together the nine enlarged lists give eight forced copies and one rejection. [RamseyOutside98](../../../lean/MathProofs/Erdos151/RamseyOutside98.lean) uses the total deficit at most two to handle 54, 55 and 56 simultaneously. With its compiled object on the search path, check the emitted example from the scratch directory with `lean -M49152 -j1 -DwarningAsError=true OutsideSample31.lean`.

[outside98.py](outside98.py) verifies the sample digest, removes 81,567 rows with 353,794 witness occurrences, and exhausts 125 of the 128 pools. Indices 28, 86 and 87 give layouts zero, two and one. The sample Lean proof covers index 31. The full outside exclusion, numbering and 129-edge floor remain separate obligations.

## A last spoke on the two remaining branches

For §§838–839 use the directory `previous` containing `1834-pre.filtered` and `1939-pre.filtered` from [the four higher-score samples](#the-four-higher-score-samples).

```sh
python3 -IB branch98.py "$previous"
```

[branch98.py](branch98.py) holds out a largest spoke on the first 1,024 tables of each stream and tries independent replacements of the same length. Direct reconstruction agrees with the [local priority rule](../../../lean/MathProofs/Erdos151/RamseyBranch98.lean) for all 12,261 replacements passing the pair test.

| Test | 18/34 | 19/39 |
| --- | ---: | ---: |
| Independent rows | 489,736 | 574,661 |
| Pairs | 7,154 | 5,107 |
| Weight | 5,765 | 5,088 |
| Required and forbidden vertices | 2,726 | 4,653 |
| Contacts | 1,365 | 2,577 |
| Propagation | 1,235 | 2,510 |
| All sevens | 1,211 | 1,993 |

Propagation alone reconstructs 795 and 214 held-out rows. The counts refer to labelled trials. The samples leave both complete branches open. The separate [132-edge result](../../../lean/MathProofs/Erdos151/RamseyEndpoint98.lean) proves the counts of §§840–841 under the stated mark hypotheses. Its placement exclusions remain external.

## Unrestricted copy test and high branches

Run [replay99.sh](replay99.sh) from the checks directory with a **new absolute path outside the checkout**. It writes the inputs, executables, tables and logs there. It uses Python with assertions, a C++17 compiler with OpenMP and no Lean process. The separate stages can be expensive. The [external log](tranche99-external.log) contains the checked counts. The tranche 98 Lean replay above has its own scope.

```sh
OMP_NUM_THREADS=8 bash replay99.sh "$scratch"
python3 -IB check99.py "$scratch"
```

### Coverage without an edge floor

[restore94.cpp](restore94.cpp) reconstructs the 25/67 family from [seeds94.py](seeds94.py). The same three SHA-256 checks as [full94.py](full94.py) bind the inputs, branch ledger and 613,285 numbered outputs. The new `--cores` option, used with single-branch inputs from [outer96.py](outer96.py), emits the last input family in the original order after completing the smaller stages. It accepts both directly supplied and computed families.

[spokes94.cpp](spokes94.cpp) with `--colour --free` takes **all** maximal independent rows, including short ones. A repeat is possible exactly at a row with empty signature in the pair test. The recursion chooses these rows first. Two copies of R rule out any subsequent S if the vertices outside their union contain an independent six. On the distinct candidates, after r choices, cover part of the pool by at most 7 − r independent classes in the compatibility graph. Each completion needs an uncovered candidate. Branch on the first such candidate, retaining compatible covered rows. Every leaf tests all nonempty subsets of the eight positions. The leaf count excludes some triples with repeats that have already failed. Compare the passing lists when using different search modes.

The output has a zero-based table index and eight sorted masks per line. The six progress fields count tables, tables reaching a leaf, leaves, distinct passing lists summed over tables, maximal rows and tables where the pair test allows repetition. [check99.py](check99.py) checks the batch boundaries and the digests. On all five surviving tables it enumerates independent sets separately in the actual numbering, compares the accepted lists, checks each forced bit and verifies every edge of each spanning map. The checks against [positive97.py](positive97.py) and [cover98.py](cover98.py) tie those layouts to the five previously checked Lean cases.

### Assignment and reverse counting

[priority99.cpp](priority99.cpp) applies the score bound in §848 during restoration. Its pair test uses **all** independent sixes. The larger subset tests use an independence number table on the old vertex set. The final score test uses the full graph before numbering. The first 128 inputs on each branch are compared byte for byte with unrestricted restoration followed by [score96.cpp](score96.cpp) and its `--priority` filter. [merge99.py](merge99.py) checks the core digest, adjacency of the half-open ranges, log counts and strict numeric ordering. It coalesces only identical output tables. [split99.py](split99.py) verifies that the old 19/39 sample is included before writing its complement.

The budgeted mode `--68` uses §704 and tests all allowable deletions down to 54 entries. Its log has only the first four fields. The unrestricted mode `--colour --free68` drops both the union and length bounds. Neither search finds a passing list on the 1,097,404 assigned 19/39 tables. A negative unrestricted result excludes all actual rows at any budget by enlargement.

At 18/34, [leaf99.py](leaf99.py) checks the four intervals containing all 62 inputs with a leaf. [combined99.py](combined99.py) independently counts the degree patterns of [extreme99.hpp](extreme99.hpp). It joins their images with the first 2,048 inputs and the leaf family. The 4,573 inputs give 116,804 tables. Both row searches exclude the entire union. The `--remaining` option indexes only the 156,000 other cores, retaining their relative order.

[reverse99.cpp](reverse99.cpp) reads batches of cores with order, edge count and size in the header, a zero header and then a sorted table stream. It deletes **all** minimizing roots. [number94.hpp](number94.hpp) now optionally returns every permutation attaining the selected numbering of a core. On a single table count each distinct pair of core and sorted projected rows once. For 25/67 compare all ten branch totals separately. At 19/39 all minimizing roots have degree five. At 18/34 keep the six-root and five-root counts separate. Only the sixes produce lists for the forward 18/34 search. Recovering the same totals tests consistency, while exhaustiveness relies on the forward construction.

### Completing 18/34 and checking the witnesses

Run the 78 consecutive groups of 2,000 with `--remaining` as in [replay99.sh](replay99.sh). [tail99.py](tail99.py) checks both limits of every group, verifies its counts and merges ordered streams including the first selection. Across all 160,573 inputs the result has 1,418,842 assigned lists and 279,649 distinct tables. With `--full` the reverse search recovers each range separately. The check `tail99.py "$scratch" --reverse` compares the counts of the projected lists, excluding tied fives on all 279,602 tables with both types of minimum.

The two budgeted runs use the same tables. With `--trace68` the ordered search also reports every table reaching eight positions. [miss99.py](miss99.py) compares all progress records against the colouring run, regenerates the compatible lists on the fifteen reported tables in decreasing row size and finds an independent nine for each list. In [nines99.txt](nines99.txt) each line gives the zero-based index in `all18.g`, eight decimal row masks and the witness mask. Bits 0 through 24 refer to the cut and bits 25 through 32 to those eight rows in order. Every witness takes six cut vertices and three neighbors. Removing optional incidences preserves the witness. The separate unrestricted search on the whole family gives 70,408 leaves on 55 tables with none passing.

For a completed scratch directory, check the small witness file independently of the compilation and restoration steps.

```sh
set -o pipefail
python3 -IB miss99.py "$scratch" | cmp - nines99.txt
python3 -IB check99.py "$scratch"
```

### Single-edge extensions

[models99.py](models99.py) checks the reference and enumerates its thirteen allowable single-edge additions. The output of `python3 -IB models99.py --write` is [RamseyModels99](../../../lean/MathProofs/Erdos151/RamseyModels99.lean). Without that switch the script compares the source bytes. It checks all 34² ordered pairs for every map, counts cut edges by two methods, distinguishes the four models by their counts of 68-edge cuts and reproduces the 60, 30 and 30 rooted controls at minimum scores 72, 74 and 76. Exhaustion of additions to the reference is separate from proving that every eligible graph contains it.

### Consequences at 131 edges

[endpoint99.py](endpoint99.py) checks the cut inequalities on 419 admissible neighbor degree multisets. It sums the capped degree deficits and enumerates all possible values of twice the number of edges within the vertices of degree below eight. The lower bounds on the number of cuts leaving 69 are 12, 18 and 22 for zero, one and two sixes respectively. It also reads the earlier list from [RamseyEndpointLists](../../../lean/MathProofs/Erdos151/RamseyEndpointLists.lean), reproduces the reduction from 22 to 19 entries and subtracts the five previously excluded profiles with four blanks, two of which overlap the reduction. Sixteen remain.

On all 66 disjoint pairs of allowable additions to the reference, there are 4, 6, 7 or 8 cuts at 68. The converse at 131 uses the earlier searches in §§765, 787–788, 798–799, 824–825 and both new high branches, all of which cover 55 entries. These [two checks](endpoint99.py) alone do not prove exhaustiveness. The control counts, arithmetic, maps and inequalities can be replayed without generating the full table streams.

```sh
python3 -IB models99.py
python3 -IB endpoint99.py
```
