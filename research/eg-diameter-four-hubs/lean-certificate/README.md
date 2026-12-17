# Lean certificates for the hub cases at all orders and general graphs through order 38

The two generators supply certificates for the following Lean results.
- `TwoDegreeFour44.false_of_44`, replacing the enumeration in `two-degree-four/n44-t0.cpp` and `n44-not0.cpp`;
- `TwoDegreeFour42.false_of_42`, replacing the enumeration in `two-degree-four/n42-t0.cpp` and `n42-not0.cpp` (completing `TwoDegreeFourGap`);
- `TwoDegreeFourAdj` (`TwoDegreeFour42.false_of_42_any`, `TwoDegreeFourAdj.false_of_44`, `TwoDegreeFourAdj.false_of_46`), refuting adjacent degree-four hubs at all orders `> 40` (`42, 44, 46`, with `48` proved analytically in `TwoHubs`) and eliminating `DucoffeDumitruCubic48` (Theorem 5.1(3)) from `TwoDegreeFourTheorem`;
- `SingleHub44.false_of_44`, replacing all 297 rows of `single-hub/44.cpp`;
- `SingleHub43.false_of_43`, replacing the no-far-C6 enumeration in `single-hub/odd.cpp 43`;
- `SingleHubHex42.false_of_42`, replacing the far-C6 enumeration `single-hub/42.cpp 0` at order 42;
- `SingleHub42F.two_horiz_of_42`, replacing the one-horizontal-edge, two-fold enumeration `single-hub/42.cpp 1` at order 42;
- `SingleHub42H.false_of_two_horiz_tight`, replacing the two-horizontal-edge, zero-fold enumeration `single-hub/42.cpp 2` at order 42 (together with the two preceding modules, this completes `SingleHub42.false_of_42`);
- `SingleHubHex41.false_of_41`, replacing the far-C6 enumeration at order 41;
- `SingleHub41H.false_of_two_horiz_fold`, replacing the two-horizontal-edge, one-fold enumeration at order 41 (together with `SingleHubHex41` and `SingleHubRim`, this completes `SingleHub41.false_of_41` and `SingleHubGap`);
- `SingleHub40.false_of_40` and `SingleHub39.false_of_39`, pushing the unconditional single-hub `{C₄, C₈}` threshold down from `n > 40` to `n > 38`;
- `MixedHub45.false_of_45`, replacing the order-45 enumeration `mixed-hubs/n45.cpp`;
- `MixedHub43.false_of_43`, replacing the order-43 enumerations `mixed-hubs/n43-t0.cpp`, `n43-irregular-canon.cpp`, and `n43-regular.cpp`;
- `MixedHub41.false_of_41`, replacing the order-41 enumeration `mixed-hubs/n41-final.cpp` (completing `MixedHubGap`);
- `DucoffeDumitru.Royle15`, refuting all 115 degree-sequence cases of minimal Erdős–Gyárfás counterexamples on `10 ≤ n ≤ 15` (proving Royle's theorem `n ≤ 15` unconditionally via `DucoffeDumitru/Cert.lean`).

- `DucoffeDumitru.Orders17` gives a second degree-profile search for the next two orders, 16 and 17.
- `DucoffeDumitru.Orders38` proves the general graph theorem through 38. `DegreeBounds` and `BoundedSearch` exclude maximum degrees at least ten through 40.
- `SingleHub.lean` uses the general result for orders through 38. `TwoHubTheorems.lean` uses two [diameter searches](#diameter-searches).

**Trust boundary.** Lean checks the output of both generators. The general searches use `Symmetric.check_sound` and `Symmetric.Girth.check_sound`, and the two-hub searches use `Symmetric.Hub.check_sound`. The earlier chart cases use the following checker.
- The checker `Completion.check` (in `DiameterFour/Completion.lean`) is evaluated by `decide +kernel`, never `native_decide`.
- `Completion.check_sound` proves that an accepted certificate rules out every completion.

A wrong certificate makes a kernel evaluation return `false`, and its module fails to compile.

The charts themselves are written in Lean (`TwoDegreeFour44/Charts.lean`, `SingleHub44/Charts.lean`, `SingleHub43/Labelling.lean` with `SingleHub43/Charts.lean`, `SingleHubHex42/Labelling.lean` with `SingleHubHex42/Charts.lean`, `SingleHub42F/Chart.lean` with `SingleHub42F/Charts.lean`, and `SingleHub42H/Chart.lean` with `SingleHub42H/Charts.lean`). `certgen.cpp` keeps independent copies of their edge lists, used only to search. The verification tranche regenerates every module and compares the two edge-list copies. If the copies differed, a certificate would refute the wrong chart and fail its kernel check, so the copies cannot make Lean accept anything false.

## What is certified

A *chart* is a labelled graph on `{0, …, n-1}`, with `n=42`, `43` or `44`. It fixes every edge within distance three of a root `0`. The closed vertices, all of whose edges are in the chart, are `0`–`21` in the full-tree charts (`n=42,43,44`) and `0`–`20` in the merged-tree chart (`S42`). A *row* specifies the degree exceptions: either two degree-four hubs, or one hub of the degree permitted at that order. Every other label has degree three. A row is *refuted* when no set of further edges completes the chart to a graph with those degrees, no `C₄`, no `C₈` and diameter at most four (`Completion.Refuted`). The Lean case analyses show that every graph in scope is labelled by one of the charts, with its hub or hubs at the labels of a row.

### Two nonadjacent degree-four hubs

| Chart | Case of `N42-N44-PROOF.md` | Rows | Hub labels | Total certificate nodes |
|---|---|---:|---|---:|
| A | `t = 0`: the root sees no hub at distance three; one edge inside layer three | 231 | any two rim labels, `22 ≤ p < q ≤ 43` | 41,321 |
| B1h | `t = 1`: the fold of layer four uses the hub at depth three | 8 | `18` and a rim label `22`–`29` | 18,680 |
| B1s | `t = 1`: the fold uses the hub's sibling | 8 | `18` and a rim label `22`–`29` | 520 |
| B2s | `t = 2`: both hubs at depth three, siblings | 1 | `18`, `19` | 611 |
| B2c | `t = 2`: both hubs at depth three, not siblings | 1 | `18`, `20` | 611 |
| **Total** | | **249** | | **61,743** |

The dossier's 16 rows at `t = 1` and its two rows at `t = 2` are these B-chart rows. At `t = 0` the Lean proof uses one chart with all 231 placements of the two rim hubs, without quotienting by the chart's symmetries.

### One hub of arbitrary degree

| Chart | Case of `single-hub/44.cpp` | Rows | Hub labels | Total certificate nodes |
|---|---|---:|---|---:|
| AB | one horizontal edge between the far branches | 72 | rim labels `36`–`43` | 9,752 |
| AC | one horizontal edge between a far branch and C | 63 | rim labels `37`–`43` | 6,741 |
| Cs | one horizontal edge between siblings of C | 54 | rim labels `38`–`43` | 10,534 |
| Cn | one horizontal edge between nonsiblings of C | 54 | rim labels `38`–`43` | 17,390 |
| F | no horizontal edge; two folds sharing a parent in C | 54 | rim labels `38`–`43` | 11,972 |
| **Total** | | **297** | | **56,389** |

Each order-44 single-hub row tries every odd degree `D = 5, 7, …, 21`, exactly the possibilities forced by handshaking and `1 + 2D ≤ 44`. These are precisely the 297 rows printed by the dossier's order-44 enumerator.

### One hub at order 43

`S43-a-b` denotes the chart with horizontal edge `(a,b)` and the first slot of parent 18 reused as the first slot of parent 20. All 54 eligible labelled edges are retained, with `10 ≤ a < b < 22` and either different first branches or branch C. The source `odd.cpp 43` instead quotients them to seven orbits and tries 351 rows. Here every C-rim label is tried at every even degree `D=4,6,…,20`: 334 hub positions and **3,006 rows**, containing **1,509,451 certificate nodes**. Handshaking and `1 + 2D ≤ 43` force exactly those degrees. No symmetry quotient is used in the Lean proof.

### One hub at order 42, with a far six-cycle

`S42` is the merged tree of `single-hub/42.cpp 0`: labels `0`–`20` cover the radius-three ball and `21`–`41` are its rim. Every rim label is tried at every odd degree `D=5,7,…,19`, giving **168 rows**, exactly the source chart's placements and degrees. Handshaking and `1 + 2D ≤ 42` force those degrees. Before degree sharing, the searches total **3,231,268 nodes and 1,051 cut pieces**; 115 rows have a certificate that never mentions the hub.

With `SHARE_DEGREES=1`, rows at one hub label are emitted together. When identical certificates at different degrees do not mention the hub in any `sat` or `deg` node, only one certificate is emitted. `Completion.check_ex_congr` proves that changing an unmentioned degree target does not change the checker, and `Completion.check_hub_degree` transfers the resulting refutation to each other degree. The generated `_nm` facts are kernel-checked by `decide +kernel`. Sharing is an output optimization, not an extra assumption. With `SHARE_ALL_DEGREES=1` also set, whenever any degree at a hub label yields a certificate that never mentions the hub, the smallest such certificate is reused for all degrees of that hub label via `Completion.check_hub_degree`.

### One hub at order 42, one horizontal edge and two folds

`S42F-t-a-b` denotes the full-tree chart with horizontal edge `(a, b)` outside a far branch and two folds of type `t`: below `{18, 20}` and `{18, 21}` (`t = 1`), or below `{18, 20}` and `{19, 20}` (`t = 2`). The 22 pairs where `a` or `b` equals the vertex parenting both folds (`18` for `t = 1`, `20` for `t = 2`) are excluded analytically by degree (`SingleHub42F.feasible_of_folds`). All **86** remaining feasible charts are retained without quotienting by horizontal-edge symmetries: **456** C-rim hub positions, **3,648** rows (at odd degrees `5, 7, …, 19`), **293,897** certificate nodes, no cut pieces, in **172** generated modules (`SingleHub42F/ChartT*`).

### One hub at order 42, two horizontal edges and no folds

`S42H-a1-b1-a2-b2` denotes the full-tree chart with two distinct horizontal edges `(a1, b1)` and `(a2, b2)` outside a far branch and 20 distinct rim slots (`22`–`41`). Under the `1,024` rooted-tree automorphisms preserving branch `C` (`SingleHub42H.Normalize`), the `1,431` pairs of distinct eligible horizontal edges fall into **29** orbits. Across all 29 orbit representatives there are **175** C-rim hub positions and **1,400** rows (odd degrees `5, 7, …, 19`), totalling **2,539,657** search nodes before degree sharing. With `SHARE_DEGREES=1 SHARE_ALL_DEGREES=1`, every one of the 175 hub positions has a hub-independent certificate shared across all eight odd degrees (`175` main certificates and `73` separately checked cut pieces below the 8,000-node limit), in **71** generated modules (`SingleHub42H/Chart*`).

### Universal hub-free certificates (`U-S41Hex`, `U-S41H`, `U-T42`, `U-M45`, `U-M43`, `U-M41`, `U-TAdj`, `U-S40`, `U-S39`, `U-DD15`, `U-DD17`)

For `SingleHub41`, `TwoDegreeFour42`, `MixedHub45`, `MixedHub43`, `MixedHub41`, and `TwoDegreeFourAdj`, `certgen.cpp` searches directly with `ex = []` (or a single anchored hub, or pre-saturated fixed-degree hubs) while forbidding `sat`/`deg` references to any vertex in a set `S` of possible hub positions (`Completion.check_ex_of_nil`, `check_one_of_nil`, `check_two_of_nil`, `check_add_second`). A single hub-free certificate then refutes every hub placement inside `S` and every hub degree simultaneously, avoiding per-row blowup:

- **`U-S41Hex`** (`SingleHubHex41`, 5 generated modules): excludes a far `C₆` at order 41 across both fold orbits (`(11, 12)` and `(17, 19)`), covering all 360 placement-and-degree rows in **5 certificates** and **33,206 nodes** (10 cut pieces: fold `(11, 12)` bulk `58` + hub `22` `189`; fold `(17, 19)` bulk `106` + hub `21` `14,552` [3 cut pieces] + hub `34` `18,301` [7 cut pieces]). This overcomes the 615k-node single-row blowup measured by the legacy `S41-17-19` probe below.
- **`U-S41H`** (`SingleHub41H`, 3 generated modules): covers all **49** feasible two-horizontal-edge, one-fold orbits at order 41 in **5,974 nodes** (0 cut pieces), refuting every C-rim hub position and every even degree `D ∈ {4, 6, …, 20}` simultaneously.
- **`U-T42`** (`TwoDegreeFour42`, 7 generated modules including `Normalize.lean`): covers all **294** orbits/charts at order 42 in **38,463 nodes** (1 cut piece):
  - `t = 0` (`CertsT0.lean`): `1` merged-tree chart (`41` nodes) + `11` one-edge-two-fold orbits (`1,953` nodes) + `21` two-edge-zero-fold orbits (`3,159` nodes) = `33` charts, `5,153` nodes;
  - `t ∈ {1, 2}` merged (`CertsMixed.lean`): `5` charts, `2,953` nodes;
  - `t = 1` tree (`CertsT1_00.lean`, `CertsT1_01.lean`, `CertsT1.lean`): `181` orbits, `21,382` nodes;
  - `t = 2` tree (`CertsT2.lean`): `75` orbits, `8,975` nodes.
- **`U-M45`** (`MixedHub45`, 1 generated module `Certs.lean`): covers all **6** universal order-45 mixed-hub cases (`t = 0`: `9,777` nodes [2 cut pieces]; `t = 1`: `85`; `t = 2` folds `(18, 20)`/`(19, 20)`: `533`/`104`; `t = 3` hubs `{18, 19}`/`{18, 20}`: `200`/`195`), totalling **10,894 nodes** (2 cut pieces).
- **`U-M43`** (`MixedHub43`, 12 generated modules: 7 `Certs*` and 5 `Normalize*`): covers all **1,507** orbit/chart cases of order-43 mixed hubs in **121,263 nodes** (1 cut-piece orbit split into 3 sub-pieces):
  - `t = 0` (`CertsT0.lean`, `NormalizeT0.lean`): `3` zero-edge three-fold charts + `9` one-edge one-fold charts = `12` charts, `1,948` nodes;
  - `b₃ = 1, t ∈ {2, 3}` (`CertsB3.lean`, `NormalizeB3.lean`): `5` `t = 2` charts + `100` `t = 3` orbits (`1` cut-piece orbit split into 3 sub-pieces + `99` chunked orbits across 10 chunks) = `105` charts, `40,060` nodes;
  - `b₃ = 0, t = 2` (`CertsT2.lean`, `NormalizeT2.lean`): `181` orbits across 6 chunks, `16,049` nodes;
  - `b₃ = 0, t = 3` (`CertsT3_Base.lean`, `CertsT3_00.lean`, `CertsT3_01.lean`, `CertsT3.lean`, `NormalizeT3_A.lean`, `NormalizeT3_B.lean`): `1,209` orbits (`747` + `231` + `231` across 39 chunks), `63,206` nodes.
- **`U-M41`** (`MixedHub41`, 24 generated modules: 15 `Certs*` and 9 `Normalize*`): covers all **3,585** orbit/chart cases (**3,592** certificates) of order-41 mixed hubs in **236,092 nodes** (**26** cut pieces across `CertsT0_M*` and `CertsB3T2_Cut`):
  - Step 1a (`t = 0, b₃ = 1`: `CertsT0_M.lean`, `CertsT0_M22a.lean`, `CertsT0_M22b.lean`): `16` universal charts (`16` cut pieces), `81,377` nodes;
  - Step 1b (`t = 0, b₃ = 0`: `CertsT0_T.lean`, `NormalizeT0.lean`): `66` orbits (`3` `1+1+1` + `10` `2+1+0` + `53` `2h+1f`), `8,100` nodes;
  - Step 3 (`a₂ = 1`: `CertsA2.lean`, `NormalizeA2.lean`): `100` L2-chart orbits (`1` `t = 1` + `3` `t = 2` + `96` `t = 3` across 4 chunks), `13,904` nodes;
  - Step 4a (`b₃ = 1, t = 2`: `CertsB3T2_Cut.lean`, `CertsB3T2.lean`, `NormalizeB3T2.lean`): `102` orbits covered by `109` specs (`2` cut-piece specs [10 cut pieces: `3 + 7`] + `107` uncut specs across 6 chunks), `53,893` nodes;
  - Step 4b (`b₃ = 0, t = 2`: `CertsT2_Base.lean`, `CertsT2_Real.lean`, `CertsT2.lean`, `NormalizeT2_A.lean`, `NormalizeT2_B.lean`): `760` orbits (`554` base + `206` real, 21 chunks), `22,671` nodes;
  - Steps 5b+6 (`b₃ = 1, t ∈ {1, 3}`: `CertsB3T13.lean`, `NormalizeB3T13.lean`): `62` orbits (`2` `t = 1` + `60` `t = 3`, 3 chunks), `7,973` nodes;
  - Step 7 (`b₃ = 0, t = 3`: `CertsT3_Base.lean`, `CertsT3_00.lean`, `CertsT3_01.lean`, `CertsT3.lean`, `NormalizeT3_A.lean`, `NormalizeT3_B.lean`, `NormalizeT3_C.lean`): `2,479` orbits (`2,046` base + `433` real, 66 chunks), `48,174` nodes.
- **`U-TAdj`** (`TwoDegreeFourAdj`, 3 generated modules: `Certs42.lean`, `Certs44.lean`, `Certs46.lean`): covers all **70** zero-cut certificates for adjacent degree-four hubs at orders `42, 44, 46` in **11,547 nodes**:
  - Order `42` (`Certs42.lean`): `2` adjacent-hub `t = 2` certificates (`ref_42_19`, `ref_42_20`), `2` nodes;
  - Order `44` (`Certs44.lean`): `1` universal hub-independent `t = 0` certificate (`ref_44_t0`), `411` nodes;
  - Order `46` (`Certs46.lean`): `67` certificates (`1` `ref_46_diff` + `13` `refuted_same_direct` + `40` `refuted_same_ext` across 4 chunks + `1` `ref_46_fork_24` + `12` `refuted_fork_ext`), `11,134` nodes.
- **`U-S40`** (`SingleHub40`, 11 generated modules: `CertsA2_00..04`, `CertsA2`, `CertsB3_00`, `CertsB3`, `NormalizeB3`, `CertsTight`, `NormalizeTight`): refutes single-hub order `40` in **155,499 nodes** (**37** `.hole` cut pieces):
  - `a₂ = 1` (`0h0f`, `CertsA2_00..04`, `CertsA2`): `7` bucketed universal certificates across `L2Chart` modes `m = false` (1 bucket) and `m = true` (6 buckets), `34` `.hole` cut pieces, `126,847` nodes;
  - `b₃ = 1` (`CertsB3_00`, `CertsB3`, `NormalizeB3`): `17` orbits (`12` `1h0f` + `5` `0h2f`), `2` `.hole` cut pieces, `17,998` nodes;
  - `FarTight` (`CertsTight`, `NormalizeTight`): `28` `2h2f` orbits (`1` `.hole` cut piece, `6,384` nodes) + `160` `3h0f` orbits (`0` cut pieces, `4,270` nodes) = `188` orbits, `10,654` nodes.
- **`U-S39`** (`SingleHub39`, 8 generated modules: `CertsA2_00`, `CertsA2`, `NormalizeA2`, `CertsB3_00`, `CertsB3`, `NormalizeB3`, `CertsTight`, `NormalizeTight`): refutes single-hub order `39` in **32,836 nodes** (**1** `.hole` cut piece):
  - `a₂ = 1` (`0h1f`, `CertsA2_00`, `CertsA2`, `NormalizeA2`): `4` orbits, `590` nodes;
  - `b₃ = 1` (`CertsB3_00`, `CertsB3`, `NormalizeB3`): `47` orbits (`41` `1h1f` + `6` `0h3f`), `1` `.hole` cut piece, `22,037` nodes;
  - `FarTight` (`3h1f`, `CertsTight`, `NormalizeTight`): `290` orbits, `10,209` nodes.
- **`U-DD15`** (`DucoffeDumitru/Royle15`, 18 generated modules: `Certs00.lean`–`Certs16.lean` + `All.lean`): uses the minimal-counterexample checker `DucoffeDumitru/Cert.lean` (`{C₄, C₈}` + `H`-independent + no-low-isolated + degree-target refutations) to refute all **115** surviving degree-sequence cases on `10 ≤ n ≤ 15` (`6` `h = 0`, `14` `h = 1`, `80` `h = 2`, `15` `h = 3`) in **720,972 nodes** across 17 shards.

- **`U-DD17`** (`DucoffeDumitru/Orders17`) covers 129 cases with 0, 1, 2, 3 or 4 high vertices (7, 20, 51, 47, 4 cases respectively). The checker is `DucoffeDumitru.checkDD` in `Cert16.lean`. It checks witnesses for cycles of length 4, 8 and 16. The 83 shards plus `All.lean` account for 2,446,842 nodes.

The original hub certificates use these tree constructors.
- `split` branches on whether a pair of vertices is an edge;
- `sat` records that a vertex has all its edges;
- `cyc4` and `cyc8` close a forbidden cycle;
- `deg` shows that a vertex cannot reach its degree;
- `far` shows that two vertices are at distance more than four;
- `hole` points to a separately refuted state.

The search is the dossier's branch-and-propagate scheme: degree-forced edges, diameter clauses, and branching on the smallest candidate set. For each row it also searches the images of the row under 32 random chart automorphisms and keeps the smallest certificate that replays. Every certificate is replayed with the exact semantics of the Lean checker before it is written. No order-44 row needed a `hole`. At order 43, 44 pieces below the 4,000-node limit are referenced by holes; each is separately kernel-checked.

## Files

- `certgen.cpp`: the generator, sha256 `375cf9c2f45a5ff9d9970599e3c9b5fc933334c6f649d2d80b29f2c47d2e4361`.
  - `certgen CHART OUTDIR [ROWS_PER_FILE] [PIECE_LIMIT] [VARIANTS]` writes `OUTDIR/Rows00.lean`, `OUTDIR/Rows01.lean`, … and the assembly `OUTDIR/All.lean`, which proves `Chart<CHART>.refuted` for every row.
  - `CHART` is `A`, `B1h`, `B1s`, `B2s`, `B2c`, `S44-AB`, `S44-AC`, `S44-Cs`, `S44-Cn`, `S44-F`, `S42`, `S42F-t-a-b`, `S42H-a1-b1-a2-b2`, `S43-a-b`, `S41-u-v` (legacy feasibility probe), or the universal generators `U-S41Hex`, `U-S41H`, `U-T42`, `U-M45`, `U-M43`, `U-M41`, `U-TAdj`, `U-S40`, `U-S39`, `U-DD15`, `U-DD17` (`certgen U-<MODE> OUTDIR [PIECE_LIMIT]`).
  - It prints one line per row to standard error.
  - `PRINT_E=1` also prints the chart's edge list, for comparison with the Lean chart definitions.
  - `SHARE_DEGREES=1` enables the proved degree-sharing output optimization described above (`S42`). `SHARE_ALL_DEGREES=1` additionally reuses a single unmentioned certificate across all degrees of that hub (`S42H`). The older commands are unchanged.

## Feasibility probe: order 41

`S41-u-v` (for ordinary labels `u < v` of layer three) is the merged tree with one rim fold
below `u` and `v`: the chart of the order-41 case in which a far root lies on a `C₆`. No Lean
module uses it. It measures the cost of that case with this search:

| Fold below | Hub label, degree | Nodes in the certificate |
|---|---|---|
| `11, 12` (a branch incident to the merged vertex) | `21, 4`; `24, 6`; `30, 10` | 1,625 each |
| `11, 12` | `36, 14`; `40, 20` | 373; 5 |
| `17, 19` (the third branch) | `21, 4`; `28, 6` | 615,236 (239 pieces); 455,748 (139 pieces) |
| `17, 19` | `40, 20` | 7 |

With the fold in the third branch, per-row certificates from the legacy search were far too large for the kernel; this was subsequently resolved by the universal hub-free mode `U-S41Hex` above, which refutes all 360 rows of `SingleHubHex41` in 33,206 nodes total.

## Regenerating

From this folder (C++17; built and checked with g++ 13.3.0, `-Wall -Wextra`):

```sh
g++ -O2 -std=c++17 -Wall -Wextra certgen.cpp -o certgen
T=../../../lean/MathProofs/ErdosGyarfas/DiameterFour/TwoDegreeFour44
for c in A B1h B1s B2s B2c; do ./certgen $c $T/Chart$c 24 4000 32; done
S=../../../lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHub44
for c in AB AC Cs Cn F; do ./certgen S44-$c $S/Chart$c 24 4000 32; done
O=../../../lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHub43
for a in $(seq 0 11); do
  for b in $(seq $((a+1)) 11); do
    if test $((a/4)) -ne $((b/4)) || test $((a/4)) -eq 2; then
      ./certgen S43-$((a+10))-$((b+10)) $O/Chart$((a+10))_$((b+10)) 24 4000 32
    fi
  done
done
H=../../../lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHubHex42
SHARE_DEGREES=1 ./certgen S42 $H/Chart 24 4000 32
F=../../../lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHub42F
for t in 1 2; do
  for a in $(seq 10 21); do
    for b in $(seq $((a+1)) 21); do
      if [ $a -lt 14 -a $b -lt 14 ] || [ $a -ge 14 -a $b -lt 18 ]; then continue; fi
      if [ $t -eq 1 -a \( $a -eq 18 -o $b -eq 18 \) ] || [ $t -eq 2 -a \( $a -eq 20 -o $b -eq 20 \) ]; then continue; fi
      ./certgen S42F-$t-$a-$b $F/ChartT${t}_${a}_${b} 400 4000 32
    done
  done
done
G2=../../../lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHub42H
for spec in \
  10_14_10_15 10_14_10_16 10_14_10_18 10_14_11_15 10_14_11_16 \
  10_14_11_18 10_14_12_16 10_14_12_18 10_14_18_19 10_14_18_20 \
  10_18_10_19 10_18_10_20 10_18_11_18 10_18_11_19 10_18_11_20 \
  10_18_12_18 10_18_12_19 10_18_12_20 10_18_14_18 10_18_14_19 \
  10_18_14_20 10_18_18_19 10_18_18_20 10_18_19_20 10_18_20_21 \
  18_19_18_20 18_19_20_21 18_20_18_21 18_20_19_21; do
  SHARE_DEGREES=1 SHARE_ALL_DEGREES=1 ./certgen S42H-${spec//_/-} $G2/Chart$spec 400 8000 32
done
D=../../../lean/MathProofs/ErdosGyarfas/DiameterFour
./certgen U-S41Hex $D/SingleHubHex41 4000
./certgen U-S41H   $D/SingleHub41H   4000
./certgen U-T42    $D/TwoDegreeFour42 4000
./certgen U-M45    $D/MixedHub45     4000
./certgen U-M43    $D/MixedHub43     4000
./certgen U-M41    $D/MixedHub41     4000
./certgen U-TAdj   $D/TwoDegreeFourAdj 4000
./certgen U-S40    $D/SingleHub40    4000
./certgen U-S39    $D/SingleHub39    4000
./certgen U-DD15   $D/DucoffeDumitru/Royle15 4000
./certgen U-DD17   $D/DucoffeDumitru/Orders17 4000
```

The `certgen.cpp` commands cover 754 generated modules, including the 84 for orders 16 and 17.

## General graphs through 38 and the maximum-degree bound at 39 and 40

`symmetric.cpp` (SHA-256 `2dc5e3975fadc63f34e95e17af4c4b5a7119f0474be3c291f8c5760d3782b30f`) generates twelve general families
and two more for diameter four. Run from this directory with `TMPDIR`
pointing to a scratch volume with room for the generated files.

```sh
set -eu
D=../../../lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Symmetric
out=$(mktemp -d)
g++ -O3 -std=c++17 -Wall -Wextra symmetric.cpp -o "$out/symmetric"
for spec in '38 9 10' '40 10'; do
  set -- $spec
  n=$1
  shift
  mkdir "$out/Orders$n"
  "$out/symmetric" "$n" "$out/Orders$n" 3400 "$@"
  diff -qr "$D/Orders$n" "$out/Orders$n"
done
for d in 4 5 6 7 8; do
  mkdir "$out/High$d"
  "$out/symmetric" 38 "$out/High$d" 3400 "$d" "$((d+1))" high
  diff -qr "$D/Girth/High$d" "$out/High$d"
done
for g in 3 5 6 7 9; do
  mkdir "$out/Case$g"
  "$out/symmetric" 38 "$out/Case$g" 3400 "$g" "$((g+1))" cycle
  diff -qr "$D/Girth/Case$g" "$out/Case$g"
done
```

In the default mode, the two arguments after the weight select a half-open
interval of maximum degrees, with no further upper bound when the last
argument is omitted. The initial ball uses `1 + 3D − 2t` labels for degree
`D` and a matching of size `t` in the neighbourhood. `Orders40` handles
`D ≥ 10` and `Orders38` handles `D = 9`. These cases bound the maximum
degree in a minimal counterexample on at most 38 vertices by eight.

In `high` mode the centre lies on a triangle, so `t ≥ 1`. It need not
maximize the degree. Only the centre starts sealed. The general degree
cap is replaced by independence of vertices of degree at least four.
A `near` node records three neighbours of a vertex and four of one of
its neighbours. The vertex is therefore cubic and its row is complete.

In `cycle` mode, `g` selects the following initial edges and conditions.

| `g` | Initial edges | Additional restriction |
|---:|---|---|
| 3 | Triangle | Every vertex on any triangle is cubic |
| 5, 6, 7 | Cycle of length `g` | No cycles of lengths 3 through `g − 1` |
| 9 | One edge | No cycles of lengths 3 through 8 |

A `low` node completes the row of a vertex on a triangle when three
neighbours are present. A `clash` leaf exhibits four neighbours at such
a vertex. The checker admits these two rules only in the first case.
The other cases successively exclude a shortest cycle, using the fact
that lengths four and eight are already forbidden.

| Directory | Labels | Roots | Split nodes | Proofs including roots | Shards |
|---|---:|---:|---:|---:|---:|
| `Orders40` | 40 | 47 | 119,889 | 1,687 | 121 |
| `Orders38` | 38 | 5 | 68,815 | 917 | 69 |
| `High4` | 38 | 2 | 5,846,231 | 119,086 | 8,007 |
| `High5` | 38 | 2 | 1,833,926 | 33,986 | 2,295 |
| `High6` | 38 | 3 | 732,138 | 12,574 | 854 |
| `High7` | 38 | 3 | 265,288 | 4,315 | 296 |
| `High8` | 38 | 4 | 125,345 | 1,946 | 137 |
| `Case3` | 38 | 1 | 5,572,013 | 103,858 | 7,064 |
| `Case5` | 38 | 1 | 420,217 | 8,728 | 622 |
| `Case6` | 38 | 1 | 97,093 | 1,899 | 144 |
| `Case7` | 38 | 1 | 475 | 8 | 4 |
| `Case9` | 38 | 1 | 36 | 1 | 1 |
| Total | | 71 | 15,081,466 | 289,005 | 19,614 |

Each split chooses a pair. A plain `pick` has just the positive and
negative alternatives. A `branch` in the maximum-degree searches can
group equivalent choices with identical rows, saturation and degree caps.
For `orbit` the checker verifies the supplied permutations of the current
state. They must fix the branching vertex and send the chosen neighbour
to the indicated alternative. The negative child excludes every verified
alternative. A `cut` may cite an earlier proof only at its exact state.

A `cover` leaf gives a vertex, an actual neighbour, a second permitted
label and three packed blocks. Each block starts with a six-bit count,
followed by that many paths of 2, 6 or 14 six-bit labels respectively,
low field first. A simple path prefix excludes every neighbour of its
last vertex outside the prefix. Joining any such endpoint to the start
would close a 4-, 8- or 16-cycle. Additional blocks record prefixes of
length `k` with `3 ≤ k + 2 < g`. Invalid paths contribute no endpoints.
Together the two allowed labels and the computed endpoints must cover
every possible neighbour, contradicting minimum degree three on the
support.

The assembly files `All.lean` are additional to the shards.
`Girth/Orders38.lean` combines the twelve families. The earlier root
theorems for orders 26, 33, 34 and 36 and for single hubs of degrees
four through eight now follow by restriction. These directories have
no generated shards.

## Diameter searches

Continue with the variables and executable from the preceding section.

```sh
for i in 4 5; do
  n=$((44 - i))
  mkdir "$out/Pair$i"
  "$out/symmetric" "$n" "$out/Pair$i" 3200 "$i" "$((i + 1))" pair
  diff -qr "$D/Hub/Pair$i" "$out/Pair$i"
done
```

In `pair` mode the hubs have labels zero and `n − 1`. Their degrees are `i`
and four respectively. The root index is `2a + c`, with `a` the indicator of
adjacency and `c` the number of common neighbours. A second common neighbour
would force a square. Both vertices start sealed. The bound parameter `n − 2`
makes all intermediate labels cubic whenever incident to an edge.

The `far` leaf supplies two vertices with incident edges. The checker
overestimates each closed radius-two ball by following possible neighbours
twice. Optional blocks of path witnesses delete impossible neighbours for
this test. Disjoint balls contradict the midpoint property on nonisolated
vertices proved in `Symmetric/Hub/Distance.lean`. This property survives
adding isolates, so smaller graphs are covered too.

| Directory | Labels | Roots | Split nodes | Shortages | Distance tests | Proofs including roots | Shards |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Pair4` | 40 | 4 | 1,583,354 | 755,012 | 828,346 | 22,392 | 1,471 |
| `Pair5` | 39 | 4 | 1,515,200 | 749,758 | 765,446 | 20,643 | 1,343 |

The two-hub searches contribute 2,816 generated modules including their
two assembly files. The twelve general families supply 19,626 modules.
With 754 more from `certgen.cpp` the total is 23,196.
From `lean/` run `lake build MathProofs.ErdosGyarfas.DiameterFour`.
