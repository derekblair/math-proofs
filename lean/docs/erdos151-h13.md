# Erdős #151 at H = 13

[Manuscript](../../preprints/erdos151-h13/paper.md) · [PDF through §1066](../../preprints/erdos151-h13/paper.pdf) · [Verification](../../VERIFY-179.md#tranche-115-2027-01-01) · [Order-free statement](../MathProofs/Erdos151/RamseyAllH13.lean) · [Main](../MathProofs/Erdos151/Main.lean)

## Tranche 115 · Local tests on the supplied cuts

**PARTIAL.** [Joint implications](../../preprints/erdos151-h13/checks/apply115.py) · [Audited closure](../../preprints/erdos151-h13/checks/tranche115-lean.log) · [External evidence](../../preprints/erdos151-h13/checks/tranche115-external.log) · [Serial replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-115)

The generated module `RamseyFour115` proves `MarkSums.four115` under `Forward115.Joins`, `Catalog115.Cover` and `Forward115.Upper`. The 231 modules and 4,775 audited constants include the three floors and the pocket and exception price checks of tranche 114. Section 843 is unchanged. The full generated copy, bridge, contact and endpoint chains remain **UNVERIFIED**. General Erdős #151 is open.

### Four Lean hypotheses after tranche 115

| Open test | Checked implication | Coverage needed |
| --- | --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | `Forward115.contact` via `Join115.through`, `Pocket115.contact` and `PriceTree114.prices` | Number eligible cuts in the supplied pool before the cap test |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | `Catalog115.cover`, `Catalog113.expand` and `sparse113` | Lower pack coverage at 25/67 and 25/68 |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | `at131_115` and `Forward115.first` | Lower coverage and the 131 clause of `Upper` |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | `at132_115` and `Forward115.second` with `Special114.no68` and `four69` | Lower coverage and the 132 clause of `Upper` |

### What each input means

1. [Pocket115.Restrictions](../MathProofs/Erdos151/RamseyPocket115.lean) bounds contacts with the six pair vertices P. At 80 edges P must be independent and there must be a blank. For each [omitted subset](../MathProofs/Erdos151/RamseyPocketSupport115.lean) R of up to three pairs leaving an independent complement, an independent private set meeting only R among the pairs has at most 1 + |R| points. `Joins` asks for a matrix numbering under these conditions and the pocket hypotheses. [Join115.resolve](../MathProofs/Erdos151/RamseyJoin115.lean) uses [generated batches and permutations](../../preprints/erdos151-h13/checks/joins115.py) to reduce the 59,601 candidates to two priced graphs. Coverage by the original gap prefixes remains external.
2. [Catalog115.Local](../MathProofs/Erdos151/RamseyCatalog115.lean) asks for a layout of every triangle-free cut on 25 vertices with cap seven and c = 67 or 68 edges. For each total length t with 121 ≤ c + t and t ≤ 56, every candidate from `chooseRows` must fail a subset test or occur in [the lower records](../MathProofs/Erdos151/RamseyCatalogData115.lean). `maximal_row` and `pack_of_maximal` place an arbitrary maximal restoration in this search. `transfer` proves the previous maximal catalogue implication. For the 101 supplied packs there are 31 nine-sets, 66 enclosed numberings and four exceptions at 132.
3. [Catalog115.reached](../MathProofs/Erdos151/RamseyCatalogRoots115.lean) transfers a successful 25/69 layout to a maximal enlargement. Use 123 ≤ 69 + t at 131 and 124 ≤ 69 + t at 132. Allow a failed subset test, a [positive record](../MathProofs/Erdos151/RamseyCatalogHigh115.lean) or a key in a checked block with matching table and flag count. [Misses115.fails](../MathProofs/Erdos151/RamseyMisses115.lean) proves the block alternative implies a failed test. [Generated blocks](../../preprints/erdos151-h13/checks/misses115.py) reject 35,324 packs on nineteen controls. The 57 positive records map to thirty graphs. The forward requirement is a bound on roots without such layouts, as detailed below.

### The two clauses of Upper

A root has degree eight and leaves 69 edges. Its cut is critical if deleting any one of its internal edges permits an independent nine in the full graph. Outside the copy case, [Roots115.essential](../MathProofs/Erdos151/RamseyCutRoot115.lean) proves this using the lower cover. Assume a triangle-free graph of order 34 and cap eight in which every eight leaves at least 69 edges.

* At 131 suppose each seven leaves at least 76. [Roots115.minimum and exact_credit](../MathProofs/Erdos151/RamseyMinimum115.lean) give minimum degree six and exactly 3b extra terms in the root count for b sixes. [Roots115.two_rows and critical131](../MathProofs/Erdos151/RamseyRoot115.lean) give b ≤ 2 and at least 12 − 3b roots with two seven-neighbors. If all roots are critical and there are more than twelve, every edge is critical. Under the minimum degree and b bounds and the implication from more than twelve roots to all edges critical, require fewer than 12 − 3b unaccounted critical roots with two seven-neighbors.
* At 132 assume minimum degree seven. Require fewer than four unaccounted critical roots with one seven-neighbor. `one_row` shows that every root has this neighbor count. The successful layer outside the copy case supplies at least four roots.

Alternatively `MarkSums.unified115` takes the same pocket input and `Catalog115.Unified`. This combines the lower layout condition with bounds on **all** unaccounted roots at the thresholds of §1054. Neither option proves the universal bounds. The controls start at known copies and supply no 131-edge example satisfying the floor.

## Tranche 114 · Three coverage statements suffice

**PARTIAL.** [Joint implications](../../preprints/erdos151-h13/checks/apply114.py) · [Serial build and audit](../../preprints/erdos151-h13/checks/tranche114-lean.log) · [External checks](../../preprints/erdos151-h13/checks/tranche114-external.log) · [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-114)

The isolated closure of `RamseyFour114` contains 183 modules and 4,273 audited constants. `MarkSums.four69_114` gives the four original conclusions under three hypotheses. Each hypothesis is a statement about arbitrary graphs. The inclusions and comparisons on the listed graphs are checked. The order-free result of §843 is unchanged. The full generated copy proof and original bridge, contact and endpoint chains remain **UNVERIFIED**. General Erdős #151 is open.

### Four Lean hypotheses after tranche 114

| Open test | Checked step | Remaining input on the 25/69 route |
| --- | --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | `PriceTree114.contact` uses [the tree checker](../MathProofs/Erdos151/RamseyPriceTree114.lean) and all 33 lists | [Pocket113.Cover](../MathProofs/Erdos151/RamseyPocket113.lean) through 80 edges |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | `sparse113` uses the 129 and 130 censuses with `Catalog113.expand` | [Catalog113.Cover](../MathProofs/Erdos151/RamseyCatalog113.lean) at 25/67 and 25/68 |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | `at131_114` uses [Roots114.twelve](../MathProofs/Erdos151/RamseyRoots114.lean) without a minimum degree hypothesis | The same catalogue and the 131 clause of [Roots114.Cover69](../MathProofs/Erdos151/RamseyThirty114.lean) |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | `at132_114` uses [Special114.no68 and four69](../MathProofs/Erdos151/RamseySpecial114.lean) with the common price `blocked114` | The same catalogue and the 132 clause of `Roots114.Cover69` |

The first cover asks for a numbering of each eligible 26-vertex pocket. The second concerns cap-eight maximal restorations with at least 129 edges, allowing the two exceptional graphs only at 132. For the third, a root is an eight leaving 69 edges. Count a root as reached if a maximal enlargement of the cross edges at that root has one of the thirty numberings. The [envelope proof](../MathProofs/Erdos151/RamseyEnvelope113.lean) transfers a checked inclusion to the original graph.

At 131 the count of unreached roots must be below 12 plus the sum of `max(0, q(q+1) − 3)` with `q = 8 − degree`, under cut floors 76 at sevens and 69 at eights. At 132 it must be below four under minimum degree seven and the floor 69 at eights. The [reverse controls](../../preprints/erdos151-h13/checks/root69_114.py) give nineteen cut types from known 132-edge graphs. They do not supply either forward bound.

### What was discharged in the earlier proof

[The integer lists](../../preprints/erdos151-h13/checks/weights114.py) prove `tight_six_floors` using [the tight numberings](../MathProofs/Erdos151/RamseyTightChain.lean), [floor witnesses](../MathProofs/Erdos151/RamseyFloorWitness.lean) and [Weight97.empty](../MathProofs/Erdos151/RamseyWeighted97.lean). The three conclusions are exactly [Select113.Floors](../MathProofs/Erdos151/RamseySelect113.lean). [The generated trees](../../preprints/erdos151-h13/checks/trees114.py) prove `PriceTree114.prices : Pocket113.Prices`. Thus `MarkSums.original114` supplies two bundles of premises to `four113`. The six original coverage assumptions remain sufficient.

For another route, `MarkSums.four114` retains the two 26-vertex restoration covers at 131 and replaces the two marked hypotheses at 132 by `PairCover` and `OctetCover`. [Blanks114.exclude](../MathProofs/Erdos151/RamseyBlanks114.lean) applies to every choice of marks on the [pair](../MathProofs/Erdos151/RamseyPair114.lean) and [octet](../MathProofs/Erdos151/RamseyOctet114.lean). At 25/66 require a deletion from a cap-eight graph of order 33. At 26/76 require the independent four with two blanks. Both use the minimum windows. The choice of numbering need not preserve marks.

## Tranche 113 · One implication for the four tests

**PARTIAL.** [Build and axiom audit](../../preprints/erdos151-h13/checks/tranche113-lean.log) · [External results](../../preprints/erdos151-h13/checks/tranche113-external.log) · [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-113)

[MarkSums.four113](../../preprints/erdos151-h13/checks/apply113.py) proves the conjunction below from eight inputs. The isolated replay builds 115 modules and audits 3,355 constants. It retains the four original predicates. The full generated copy, bridge, contact and endpoint chains remain **UNVERIFIED**. The order-free conclusion of §843 is unchanged. General Erdős #151 remains open.

### Four Lean hypotheses after tranche 113

| Open hypothesis | Checked implication | Remaining inputs for this route |
| --- | --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | [Pocket113.contact](../MathProofs/Erdos151/RamseyPocket113.lean) via the price bound and [Through80](../MathProofs/Erdos151/RamseyPocketCover110.lean) | `Pocket113.Cover` for relevant cuts with at most 80 edges and `Pocket113.Prices` for the 33 tables |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | `sparse113` via the 129 census and six tight cuts at 130 when 67 is absent | [Catalog113.Cover](../MathProofs/Erdos151/RamseyCatalog113.lean) or the weaker [Envelope113.Expanded](../MathProofs/Erdos151/RamseyExpand113.lean) |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | `fromCovers113` uses the same maximal graphs, then raises the two floors to 69 and 77 | The same copy input, [Select113.Floors](../MathProofs/Erdos151/RamseySelect113.lean), `Cover76` and [Pack113.Cover77](../MathProofs/Erdos151/RamseyPack113.lean) |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | `fromMarks113` via `placed113` and `endpoint132_113` | The same floors and two instances of `Marked` at 25/66 and 26/76 |

### Two marked lists

In the application of [Placed112](../MathProofs/Erdos151/RamseyPlaced112.lean), `SixPairFloor` already implies 76 edges at order 26. No general placement exclusion at 26/75 is proved or needed for this endpoint. [Placement.incidence](../MathProofs/Erdos151/RamseyIncidence113.lean) gives 22 or 24 mark incidences at the remaining orders. Supply coverage of independent fours with exactly two blanks at the selected minima. The 25/66 list is empty, so its coverage requires proving absence. The 26/76 list has [fifteen entries](../MathProofs/Erdos151/RamseyTrace113.lean), each with at least 26 incidences. The checks need no six-row extension of these marked graphs.

[Select113.at66 and at76](../MathProofs/Erdos151/RamseySelect113.lean) select the minima in §1025. `Floors` means 37, 44 and 51 edges at cap six and orders 19, 20 and 21. The first window uses only the first two floors. `at41` separately proves the slope-seven window for generating the 19/41 cores.

### The three unmarked covers

1. **25/67 and 25/68.** Enlarge only the cross edges from the eight neighbors to the 25 columns. At 132 edges a graph reached from 129–131 must have a removable edge. [Catalog113.expand](../MathProofs/Erdos151/RamseyCatalog113.lean) rules out both critical exceptions by checking the independent nines. Every other listed graph lies in the [142-edge graph](../MathProofs/Erdos151/RamseyEnvelope113.lean), which forces the base copy at cap eight. The [36 control layouts](../../preprints/erdos151-h13/checks/enclosed113.log) come from known graphs. Forward coverage of maximal restorations remains open.
2. **26/76.** For a seven leaving 76 edges in a residual at 131, supply numbering by a single-edge deletion of one of [six graphs](../MathProofs/Erdos151/RamseyStrike113.lean). Out of 792 deletions, 791 preserve the specified degree sum at an eight and one creates an independent nine.
3. **26/77.** For a seven leaving 77 with minimum degree at least seven, supply numbering of the 34 vertices by one of [45 tables](../MathProofs/Erdos151/RamseyPack113.lean) under §1016. The kernel checks the degree-eight witness on each. This cover omits the load restrictions. At a tie it uses either a minimizing seven or at least four minimizing sixes.

The [external searches](../../preprints/erdos151-h13/checks/tranche113-batches.log) finish the five cases left in tranche 112. Together with the seven strict cases of §1009 they leave only the 401 degree-compatible restorations used for the third cover. Formal enumeration remains open. The alternative 20/47 branch from §1008 is unnecessary with §1016.

For the stronger restrictions from actual extensions, [Five113](../MathProofs/Erdos151/RamseyFive113.lean) formalizes the improvement from four to five. [Six113](../MathProofs/Erdos151/RamseySix113.lean) obtains six if no four minimizes either. [Compat113](../MathProofs/Erdos151/RamseyCompat113.lean) proves the maximal-row clique test and [Nine113](../MathProofs/Erdos151/RamseyNine113.lean) gives the stronger union bound. These extra restrictions are separate from `Cover77`.

The [external price check](../../preprints/erdos151-h13/checks/pocket113.py) uses the 79-edge pair and 31 tables at 80. The kernel checks all strict total bounds. The priced masks still need membership among the maximal rows of size seven and every maximal row must miss the stated minimum weight. The separate [single-blank price](../MathProofs/Erdos151/RamseyBlank111.lean) of 86 continues to need the degree-four exclusion as well.

## Tranche 112 · From the actual layer to three placements

**PARTIAL.** [Build and axiom audit](../../preprints/erdos151-h13/checks/tranche112-lean.log) · [External checks](../../preprints/erdos151-h13/checks/tranche112-external.log) · [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-112)

The isolated replay checks 94 modules and 2,621 constants. Its two [endpoint applications](../../preprints/erdos151-h13/checks/apply112.py) use the original predicates. The full generated copy proof and original bridge, contact and endpoint chains remain **UNVERIFIED**. The order-free result in §843 is unchanged. General Erdős #151 remains open.

### Four Lean hypotheses after tranche 112

| Open hypothesis | Checked implication and next input |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | [PocketCover110.contact](../MathProofs/Erdos151/RamseyPocketCover110.lean) proves the implication for every budget. Supply `Through80`, including numbering and the spoke check. [Blank111.price](../MathProofs/Erdos151/RamseyBlank111.lean) needs the same cover plus `DegreeFour` for the separate price of 86. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | Unchanged. Supply `Tied105` at 25/67 and `Sparse110.Checks` at 25/68. The [forward coverage](../../preprints/erdos151-h13/checks/sparse110.py) remains unverified. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | `MarkSums.endpoint131_112` uses `Copies112` on the two 25-vertex cuts of 131-edge residuals, `Strike108` at 26/76, the three raised cap-six floors and the [four exclusion clauses](../MathProofs/Erdos151/RamseyWindow112.lean) below. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | `MarkSums.endpoint132_placements` needs [Placed112.Tests](../MathProofs/Erdos151/RamseyPlaced112.lean) at 25/66, 26/75 and 26/76. The alternative `endpoint132_112` takes the two local floors directly. Neither proof assumes the linked cut or the §732 inequalities. |

### What to check at 132

For a triangle-free graph on 33 vertices of cap eight, delete a root and its neighbors. Seek four independent marks. Exactly two other points miss the marks, each mark has four private points and all other points see distinct pairs. The three cases of §§1021–1022 have earlier external evidence in §§729, 936 and 954, respectively. At 26/76 the six independent neighbors of the root must still fit.

[Placed112.use_test](../MathProofs/Erdos151/RamseyPlaced112.lean) identifies the deletion after the good six. The pair test already gives 66 and 75 at orders 25 and 26. The three exclusions give 67 and 77. With 84 at order 27, `Bridge132_110.prices` and [Data.nine](../MathProofs/Erdos151/RamseyLinkedRows110.lean) force a linked pair with nine prices summing to at least 109.

[Contacts112.upper](../MathProofs/Erdos151/RamseyContacts112.lean) bounds this sum by 83 plus the contacts to the five remaining doubles, counting contacts from the shared double twice. [Restore112.labels and balance](../MathProofs/Erdos151/RamseyRestore112.lean) and [Separation111.degree_sum](../MathProofs/Erdos151/RamseySeparation111.lean) give at most 25 for this last term. Thus the total is at most 108.

### What to check at 131

[Radius108.seven](../MathProofs/Erdos151/RamseyRadius108.lean) and [Quiet111.many](../MathProofs/Erdos151/RamseyQuiet111.lean) supply a root for the [extension](../MathProofs/Erdos151/RamseyWindow111.lean). [Priority112](../MathProofs/Erdos151/RamseyPriority112.lean) gives a weighted count of tied minima. The [selector](../MathProofs/Erdos151/RamseyWindow112.lean) uses floors 37, 44 and 51 at orders 19, 20 and 21. The Lean lists store degree and edge count. The table uses remaining order and edge count.

| Required exclusion | Cores | External status |
| --- | --- | --- |
| `Exclude strictEarly` | 18/30–32, 19/37–38, 20/44–45 | Seven searches in §1009 on supplied tables |
| `Exclude strictLate` | 19/39–40, 20/46 | Open |
| `Exclude [(7,33)]` | 18/33 | Four batches totaling 136 of 8,652 cores, zero minima |
| `FourSixes` | 19/41 | Open with at least four minimizing sixes. The improvement to five is written only. |

An external search still needs an input cover and a formal check. The alternative choice in §1008 replaces 18/33 by 20/47 after using the 21/51 result. The two choices must not be combined to drop both cases.

## Tranche 111 · The choice of a vertex at 131 edges

**PARTIAL. New Lean is UNVERIFIED.** [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-111) · [Source inspection](../../preprints/erdos151-h13/checks/tranche111-static.log) · [External checks](../../preprints/erdos151-h13/checks/tranche111-external.log)

### Four Lean hypotheses after tranche 111

| Open hypothesis | Proposed reduction and remaining inputs |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | The short test still needs the two clauses of `Contact109.Cover` or the common numbering through 80 in [cover110.py](../../preprints/erdos151-h13/checks/cover110.py), with the corresponding kernel checks. The new degree-four test concerns a different deletion. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | Supply `Tied105` at 25/67 and `Sparse110.Checks` at 25/68 for [sparse110](../../preprints/erdos151-h13/checks/sparse110.py). Forward coverage remains open. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | [endpoint131_111](../../preprints/erdos151-h13/checks/apply111.py) uses both copy stages, `Strike108` at 26/76 and `Quiet111.Exclude` for each of `early` and `later`. The endpoint supplies `Cuts76` and `Cuts67`. Both exclusions are formal inputs. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | [endpoint132_111](../../preprints/erdos151-h13/checks/apply111.py) needs `Local132_111`. Prove 67 and 77 through good sixes and construct [Separation111.Cut](../MathProofs/Erdos151/RamseySeparation111.lean) on the linked restoration. The §732 contact inequalities remain inputs. |

**131 without the mark inventory.** Under `clean110`, [Quiet111.many and cut](../MathProofs/Erdos151/RamseyQuiet111.lean) give two possible roots with a 26/77 deletion. [Extension and extend](../MathProofs/Erdos151/RamseyWindow111.lean) record the two short rows, the restored degrees, the exact load on each row and the lower load bound on columns. [Quiet111.nonseven](../MathProofs/Erdos151/RamseyTie111.lean) changes a minimizing root in the inner graph when the minimum occurs at 18/33. The scalar cost sums to ten against at least sixteen required contacts.

The Lean lists use **degree and remaining edges**, with degree equal to 25 minus the inner order. Here are the order/edge pairs for the next search.

| Adjusted minimum | Externally tested on supplied tables | Still to test |
| --- | --- | --- |
| 86 | 19/37 | |
| 88 | 18/30, 19/38, 20/44 | |
| 90 | 18/31, 20/45 | 19/39 |
| 92 | 18/32 | 19/40, 20/46 |
| 94 | 21/51 | 19/41, 20/47 |

Coverage of the core families and the two levels of restoration need proofs. The 18/33 change uses a tie and does not rule out that graph. The earlier marked route and its 42 inventories remain available.

**Single blank.** [Blank111.four and price](../MathProofs/Erdos151/RamseyBlank111.lean) assume a blank missing all four marks and a `Contact109.Cut` after erasure. At most three private vertices per group can miss the blank. A price below 86 now requires either `Through80` or the degree-four exclusion, externally handled by [four111.py](../../preprints/erdos151-h13/checks/four111.py). An alternative [local calculation](../../preprints/erdos151-h13/checks/blank111.py) at 85 uses the §966 windows. Neither proof supplies the extraction or the other marked prices in `RowPrices110`.

**Linked comparison.** [Separation111.degree_sum](../MathProofs/Erdos151/RamseySeparation111.lean) gives at least 20 plus the size of any independent subset of the five doubles. At degree four even a surviving complementary double has a mark after deletion. This removes the outsider constraints of §975. The conditional contradiction is again 109 versus 108.

## Tranche 110 · Two uses of the pocket cover

**PARTIAL. New Lean is UNVERIFIED.** [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-110) · [Source inspection](../../preprints/erdos151-h13/checks/tranche110-static.log) · [External checks](../../preprints/erdos151-h13/checks/tranche110-external.log)

### Four Lean hypotheses after tranche 110

| Open hypothesis | Proposed reduction and remaining inputs |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | [Contact110.contact258](../MathProofs/Erdos151/RamseyContact110.lean) takes only `Contact109.Cover`, with its two clauses for the ordinary and special cases. Alternatively, [PocketCover110.short](../../preprints/erdos151-h13/checks/cover110.py) needs `Numbered` for all qualifying cuts through 80 edges. The row equations, price checks and additional spoke decisions have no kernel replay. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | [sparse110](../../preprints/erdos151-h13/checks/sparse110.py) needs `Tied105` for 25/67 and `Sparse110.Checks` for 25/68. The latter is a sufficient forward stage condition. Completeness of the supplied positive list is unknown. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | [endpoint131_110](../../preprints/erdos151-h13/checks/apply110.py) takes the same two stages, `Strike108`, `ShortPrices108`, `RowPrices110` and `Last110 131 last108`. The last test retains all four profiles, with minimum degree seven, minimum load two and the added restrictions on sixes at 42 incidences. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | [endpoint132_110](../../preprints/erdos151-h13/checks/endpoint132_110.py) takes `Local132_110`. Prove the marked floors 67 and 77 through a good six and construct `LinkedRows110.Cut` for a linked good pair with the §732 inequalities. The pair floor supplies 84 at order 27. |

**Two pocket arguments.** [PocketPrices110.spoke](../MathProofs/Erdos151/RamseyPocketPrices110.lean) bounds a pack by charging each independent seven at most once. The two lists at 79 edges have total weights 118 and 55 and minimum charges 17 and 8. [PocketCover110.no_blank](../MathProofs/Erdos151/RamseyPocketCover110.lean) uses only the nonzero signatures to exclude a new vertex at cap seven. The same file uses the full spoke test for the seven neighbors of a root at cap eight. The [80-edge replay](../../preprints/erdos151-h13/checks/eighty110.py) gives 31 more layouts. The proposed common numbering must cover every cut in `Contact109.Cut` of mass at most 160.

**Corrected 131-edge argument.** The old §967 omitted edges from deleted high vertices to deleted low vertices. Its lower bound on surviving double loss is withdrawn. [Blank110.Data.tight](../MathProofs/Erdos151/RamseyBlank110.lean) uses the window assumptions of [Windows109.need](../MathProofs/Erdos151/RamseyWindows109.lean) and the reversed load count. At blank degree four every private vertex has degree six and load four. The contact with two other private vertices at a private neighbor of the blank gives a contradiction. To apply `PocketCover110.blank`, supply this contact, the marked data, the deletion windows, the cut structure after erasing the blank and the common cover.

[FortyTwo110.prices](../MathProofs/Erdos151/RamseyFortyTwo110.lean) requires the floors 59, 68, 77 and 85 at orders 24–27 through a six spending no spare, raising 85 to 86 at one blank. The order-28 bound follows from `PairFloors`. At one blank, full private groups give overlap at most one. [Short108.row_upper](../MathProofs/Erdos151/RamseySixUpper108.lean) retains only the expense of the row in question. The sum over all rows is at most four. The resulting `forced` and `count` conclusions require a spare on each six and bound their number by two minus the blank count. The [direct replay](../../preprints/erdos151-h13/checks/last110.py) also excludes a spare on the blank externally. The 42 orbits are a necessary filter, separate from a proof of `Last110`.

**Five doubles at 132.** [LinkedGraph110](../MathProofs/Erdos151/RamseyLinkedGraph110.lean) turns the layout into the simple graph of the eight double labels and bounds the price of an unlinked good six. [LinkedRows110.Data.nine](../MathProofs/Erdos151/RamseyLinkedRows110.lean) forces a linked good pair and gives 109 as a lower bound on the sum over nine pairs. [Linked110.Labels.lower](../MathProofs/Erdos151/RamseyLinked110.lean) uses separation of fours to raise the degree sum on the five doubles from 23 to 24. With the independent case at five contacts this gives at most 108. The existential cut in `Local132_110` is still a hypothesis on the actual residual data.

**Shared copy test.** [Sparse110.both](../MathProofs/Erdos151/RamseySparse110.lean) takes a slope-ten stage at 25/68. Acceptable images either fail the spoke test, fail the enlarged subset test or belong to a list certified by `Safe`. In the last case each surviving pack forces a reference copy or more than 55 entries. The catalogue of 31 tables here has order 25 and comes from a reverse search. A new forward image may require another certificate. The two graphs of §925 still refute the unrestricted budget-56 test.

The isolated root is `RamseyCover110`. Its 268-module source inspection does not establish elaboration, kernel execution or axiom dependencies. The full chains remain unverified. The order-free theorem of §843 is unchanged. General Erdős #151 remains open.

## Tranche 109 · Seven deletions and two layouts

**PARTIAL. New Lean is UNVERIFIED.** [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-109) · [Source inspection](../../preprints/erdos151-h13/checks/tranche109-static.log) · [External calculations](../../preprints/erdos151-h13/checks/tranche109-external.log)

### Four Lean hypotheses after tranche 109

| Open hypothesis | Reduction and outstanding inputs |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | [Contact109.contact258](../MathProofs/Erdos151/RamseyContact109.lean) requires the two clauses of `Cover` and `spokeCheck'' 7 6` on two explicit graphs. This route drops the ambient census and all five separate size tests. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | [sparse105](../../preprints/erdos151-h13/checks/four105.py) still needs the tied 25/67 stage and the thirteen 25/68 branches at budget 54. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | [endpoint131_short](../../preprints/erdos151-h13/checks/short108.py) needs `Tied105`, `Next 55`, `Strike108`, `ShortPrices108` and `Endpoint117 131 last108`. All four profiles persist in [the refined count](../../preprints/erdos151-h13/checks/last109.py). |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | [endpoint132_pattern](../../preprints/erdos151-h13/checks/pattern108.py) with `LocalPattern108` remains available. The new route in §§969–976 needs the marked floors 67 at order 25 and 77 at order 26, extraction of the linked good pair and the inequalities for its restoration. The unrestricted budget 56 remains false. |

**Short contacts.** The [replay](../../preprints/erdos151-h13/checks/pockets109.py) finds two isomorphism classes on the eighteen outputs of §255, with multiplicities ten and eight. In Lean the cover must place every qualifying cut through 79 edges on one of these layouts, and exclude a seven of outsiders containing all pair vertices at 80 edges. Each graph has 539 independent sevens. The external counts of compatible fives are 31 and 7, and both counts of sixes are zero. The proposed inference uses [spokeCheck_of_list](../MathProofs/Erdos151/RamseyColor103.lean) and [Layout.spoke_bound](../MathProofs/Erdos151/RamseySpokeBound.lean) at the deleted seven. Neither Boolean decision has a kernel run.

**Twenty-seven vertices.** [Windows109.floor85](../MathProofs/Erdos151/RamseyWindows109.lean) combines the earlier 84 bound, starting floors 51, 44 and 37 at degrees 5, 6 and 7 and seven cut exclusions. The [exact search](../../preprints/erdos151-h13/checks/cut109.cpp) still needs a formal link to numbered covers and row completeness. At 85, `Windows109.marked` needs eight exclusions only off the four degree-seven marks, the starting prices, minimum degree four and price 61 at degree four. Its conclusion bounds loss on doubles by three plus the blank count. The attempted use of this bound in §967 was incorrect. See the tranche 110 single-blank replacement and corrected inventory calculation. In profile order (0,24,44), (1,23,43), (1,24,42), (2,22,42) the counts are 7, 23, 5, 7.

**Five doubles.** [Linked109.nine](../MathProofs/Erdos151/RamseyLinked109.lean) gives the numerical budget from the nine pairs. [Pairs109.impossible](../MathProofs/Erdos151/RamseyPairs109.lean) uses that budget, the cut structure in `Pairs109.Data` and the inputs to `floor85`. Two closed deletions give a degree sum of at least nine for doubles sharing a neighbor. The five degrees sum to at least 23, forcing independence at the new floor. Omitting each double gives the incompatible contact bound. The separate [Holes109](../MathProofs/Erdos151/RamseyHoles109.lean) argument treats sole contacts and separates degree-four vertices at order 22. It supports the alternative with the old floor. The third route, `Linked109.impossible`, takes a loss demand and a bound on repeats as in the supplement. None of these lemmas establishes its premises on the actual endpoint automatically.

The order-free theorem of §843 is unchanged. The full copy, bridge, contact and endpoint chains are unverified. General Erdős #151 is open.

## Tranche 108 · A deletion at seven and a row of length six

**PARTIAL. New Lean is UNVERIFIED.** [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-108) · [Source inspection](../../preprints/erdos151-h13/checks/tranche108-static.log) · [External calculations](../../preprints/erdos151-h13/checks/tranche108-external.log)

### Four Lean hypotheses after tranche 108

| Open hypothesis | Reduction and outstanding inputs |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | [Contact105.two_floors](../../preprints/erdos151-h13/checks/reduced105.py) still requires 76 and 67 at degrees seven and eight at 129–130, `Tied105`, `Next 54` and five tests at 131–135 using §910. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | [sparse105](../../preprints/erdos151-h13/checks/four105.py) needs the tied 25/67 stage and the thirteen 25/68 branches at budget 54. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | [endpoint131_short](../../preprints/erdos151-h13/checks/short108.py) takes `Tied105`, `Next 55`, `Strike108`, `ShortPrices108` and `Endpoint117 131 last108`. The four triples in `last108` are (0,24,44), (1,23,43), (1,24,42) and (2,22,42). |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | [endpoint132_pattern](../../preprints/erdos151-h13/checks/pattern108.py) requires `LocalPattern108`. The four-mark placements through a good six must have the two contact properties below. This route needs formal coverage and placement checks at 25/66 and 25/67. It avoids the seven-row extension search. Unrestricted `Next 56` remains false by §925. |

At **131**, [Strike108](../../preprints/erdos151-h13/checks/ring108.py) asks that a degree-seven deletion leaving 76 edges force a degree-eight deletion leaving at most 68. With the earlier copy stages, this would give 77 and 69 as the two floors. [RamseyRadius108](../MathProofs/Erdos151/RamseyRadius108.lean) counts the loss within distance two of a six and on the more distant low vertices. It would force minimum degree seven and leave just nine profiles. The [unmarked search](../../preprints/erdos151-h13/checks/cut108.cpp) needs the ten numbered covers, the minimum-root argument, all subset checks and [exact shrinkages](../../preprints/erdos151-h13/checks/strike108.py) in Lean.

For the five smaller profiles [RamseySixUpper108](../MathProofs/Erdos151/RamseySixUpper108.lean) bounds links plus overlaps through a six-entry row by 18 plus the incidence count. [RamseySixLower108](../MathProofs/Erdos151/RamseySixLower108.lean) converts the restoration prices to lower bounds with the unused degree of the two rows. [RamseyShort108](../MathProofs/Erdos151/RamseyShort108.lean) chooses a six-entry row minimizing that unused degree. Beyond the existing pair tests, `ShortPrices108` needs only orders 24 and 25 through a six. It asks for 58 and 67 when (blanks, incidences) is (2,40) or (3,41), and 59 and 68 for (2,41). For (3,40) and (4,40) the requested prices already follow from the ordinary pair bounds. The separate marked price of 77 through a six-entry row uses the six-row pair test on all fifteen placements at 26/76. The [inventory restrictions](../../preprints/erdos151-h13/checks/last108.py) on the four larger profiles leave 51 of 189 orbits externally.

An independent route without `Strike108` uses [endpoint131_prices108](../../preprints/erdos151-h13/checks/orders108.py). In addition to `Tied105` and `Next 55`, it requires `Prices108` for the four profiles of §872, the tests on `other`, `three107` and `seven107`, and [Targets108](../../preprints/erdos151-h13/checks/weakfinish108.py) for the two profiles with 41 incidences and two blanks. Those targets must now be supplied even when a six is isolated in the low graph. This removes `SixFloor104` from that comparison. The [two-triple calculation](../../preprints/erdos151-h13/checks/twins108.py) is a separate external exclusion of (2,24,42) using the degree-six floor.

At **132**, a pair through a good six with order 25 and fewer than 68 edges must leave four blank contacts on surviving doubles. Each surviving mark must occur on a double with a blank neighbor and at least seven edges between the associated private groups. [The nine placements](../../preprints/erdos151-h13/checks/partner108.py) have both properties. Every deleted double then misses the blanks. Another good six has an outer partner, so cannot belong to any deficient pair. Its five pairs need at least 62 links and allow at most 61. This implication and the ordinary case still require kernel verification.

## Tranche 107 · A direct bound on sixes and two profile exclusions

**PARTIAL. New Lean is UNVERIFIED.** [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-107) · [Source inspection](../../preprints/erdos151-h13/checks/tranche107-static.log) · [External checks](../../preprints/erdos151-h13/checks/tranche107-external.log)

[RamseyFew107](../MathProofs/Erdos151/RamseyFew107.lean) counts the vertices outside a set that miss it, bounds each neighborhood there using the linear edge floor and reverses the loss sum. For three sixes spanning e edges the load lies between 22 + 4e and 20 + 4e, a contradiction. [few107](../../preprints/erdos151-h13/checks/finish107.py) would discharge `Weak106.Few` in the comparison for forty incidences. This needs the degree-seven and degree-eight floors of §919 and uses no minimum degree.

### Four Lean hypotheses after tranche 107

| Open hypothesis | Reduction and outstanding inputs |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | [Contact105.two_floors](../../preprints/erdos151-h13/checks/reduced105.py) requires 76 and 67 at degrees seven and eight at 129–130, `Tied105`, `Next 54` and the five tests at 131–135 using §910. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | [sparse105](../../preprints/erdos151-h13/checks/four105.py) needs the tied 25/67 stage and the thirteen 25/68 branches at budget 54. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | [endpoint131_107](../../preprints/erdos151-h13/checks/finish107.py) needs `Tied105`, `Next 55`, `Orders106` for four profiles and the tests on `other` and `remaining` (4 + 11). The separate `endpoint131_rows` application splits those eleven as described below. Seven profiles remain externally. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | [endpoint132_local](../../preprints/erdos151-h13/checks/result106.py) needs `Local132` under the endpoint hypotheses. Sections 926–927 require 68 edges at order 25 through a good six. The larger search in §935 also covers these placements. Formal numbering and exclusion are outstanding. The counterexamples to the unrestricted budget 56 still apply. |

For the alternate **131** reduction retain `Tied105`, `Next 55`, `Orders106` and the four profiles in `other`. The partition `split107` separates the eleven remaining inputs.

* **Two blanks, 41 incidences.** Add `SixFloor104` (84 edges after a degree-six deletion) and `Targets107`. The latter requires a six with more unresolved low targets than the excess on eights in any passing layer of these two profiles. [RamseyWitness107](../MathProofs/Erdos151/RamseyWitness107.lean) would contradict this directly from the frozen layer. Formal proofs of the [order-24 search](../../preprints/erdos151-h13/checks/marks107.cpp), [orders 25–26](../../preprints/erdos151-h13/checks/windows107.py), their numbered covers and the [row and label calculation](../../preprints/erdos151-h13/checks/rows107.py) are missing.
* **Three blanks, 41 incidences.** The test on `three107` requires the two exclusions of §§914–915. They have [external evidence](../../preprints/erdos151-h13/checks/tranche105-linked.log).
* **The seven remaining external profiles.** The test on `seven107` covers (0,24,44), (1,23,43), (1,24,42), (1,24,43), (2,22,42), (2,23,42) and (2,24,42). Each triple gives blanks, private vertices and incidences.

No fresh kernel build or axiom audit ran. The full `RamseyCopy100`, `RamseyCopy67Bridge`, `RamseyContact100` and `RamseyEndpoint100` chains remain **UNVERIFIED**. The order-free result in tranche 98 is unchanged. General Erdős #151 is open.

## Tranche 106 · Two floors and the local test at 132

**PARTIAL. All new Lean is UNVERIFIED.** [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-106) · [Static inspection](../../preprints/erdos151-h13/checks/tranche106-static.log) · [External checks](../../preprints/erdos151-h13/checks/tranche106-external.log)

**Correction to the budget-56 alternative in tranche 105.** Two [literal counterexamples](../../preprints/erdos151-h13/checks/critical106.py) from §789 refute `Test68 132` and therefore the unrestricted `Next 56` by [next_cut](../MathProofs/Erdos151/RamseyStages104.lean). Both are critical at all 132 edges. Each has an eight leaving 68, and a spanning copy would omit an edge. The earlier conditional implication remains valid. The new argument below avoids that premise. The witnesses do not concern budgets 54 and 55.

[RamseyCensus106](../MathProofs/Erdos151/RamseyCensus106.lean) and [census106](../../preprints/erdos151-h13/checks/result106.py) give the written reduction to `Census106.BySize`, `Tied105` and `Next 54` over the whole range 118–130. On residuals without a copy start with 67 at degree eight. At degree seven use 70–75 according to §918 up to 128, or 75 uniformly there, then 76 at 129 and 130. The degree cap suffices at six and below. These inputs remain open.

### Four Lean hypotheses after tranche 106

| Open hypothesis | Reduction and outstanding inputs |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Unchanged. [Contact105.two_floors](../../preprints/erdos151-h13/checks/reduced105.py) needs the two starting bounds at 129–130, `Tied105`, `Next 54` and five tests at 131–135 with the geometry of §910. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | Unchanged. [sparse105](../../preprints/erdos151-h13/checks/four105.py) uses the tied stage on 25/67 and the thirteen 25/68 branches at budget 54. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | [endpoint131_two](../../preprints/erdos151-h13/checks/weak106.py) uses `Weak106.Few` from §921, `Tied105`, `Next 55`, `Orders106` for four profiles and the tests on `other` and `remaining` (4 + 11). [endpoint131_local](../../preprints/erdos151-h13/checks/result106.py) retains the 84-edge floor instead of the small count. Both use the individual floors and order cutoff of §924. Nine profiles remain externally. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | [endpoint132_local](../../preprints/erdos151-h13/checks/result106.py) needs `Local132` alone in addition to the endpoint hypotheses. In the passing (2,24,40) layer, require 68 edges at order 25 for pairs through a good six. The numbered coverage and [nine placement searches](../../preprints/erdos151-h13/checks/few106.py) still need formal proofs. |

At 131, [RamseyCharge106](../MathProofs/Erdos151/RamseyCharge106.lean) charges sixes missing the low vertices to load above two at eights. The [small graph count](../../preprints/erdos151-h13/checks/loss106.py) bounds the number of sixes by two. The [rounding check](../../preprints/erdos151-h13/checks/charge106.py) supplies witnesses for the preceding comparison, and [RamseyGain106](../MathProofs/Erdos151/RamseyGain106.lean) replaces the inventory enumeration by the distinct partners of each row. The [external arithmetic](../../preprints/erdos151-h13/checks/prices106.py) recovers the four minima.

At 132 the five unions through each good row cost at least 62 links. Sections 714–715 then require nine internal contacts. [RamseyDouble106](../MathProofs/Erdos151/RamseyDouble106.lean) rules this out for two good rows. This route avoids realizing the 72 certificates from §890.

The isolated replay generated 11 sources in a 208-module closure. The static scan found zero forbidden tokens. No new kernel or axiom result is claimed. The full `RamseyCopy100`, `RamseyCopy67Bridge`, `RamseyContact100` and `RamseyEndpoint100` remain **UNVERIFIED**. General Erdős #151 remains open.

## Tranche 105 · Two starting floors and the endpoint comparisons

**PARTIAL.** [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-105) · [Kernel log](../../preprints/erdos151-h13/checks/tranche105-lean.log) · [Stream](../../preprints/erdos151-h13/checks/tranche105-stream.log) · [Inventory search](../../preprints/erdos151-h13/checks/tranche105-linked.log)

[RamseyTie105](../MathProofs/Erdos151/RamseyTie105.lean) transports the second price in §907 through every slot and chooses a cheapest root among eligible minima. [RamseyBand105](../MathProofs/Erdos151/RamseyBand105.lean) gives the interval and join proofs for this predicate. The hypothesis `Tied105` in [four105.py](../../preprints/erdos151-h13/checks/four105.py) requires all ten 25/67 branches, including the inputs built via the nine 19/40 branches. It implies `Copy67`. The revised 565 and 4,703 interval pages, all required raw maps, cut decisions and joins still need a complete kernel replay. An empty image list is also a proof obligation.

[RamseyLoads105](../MathProofs/Erdos151/RamseyLoads105.lean) forces four or five sixes if a 129-edge graph has the two starting floors and lacks a 67-edge deletion. No six can see a six or seven. [RamseyBridge105](../MathProofs/Erdos151/RamseyBridge105.lean) finds adjacent sevens with disjoint neighborhoods inside the sevens. This forces four sixes. [RamseyFans105](../MathProofs/Erdos151/RamseyFans105.lean) gives the independent nine. Hence `Loads105.tight67` needs just 76 at degree seven and 67 at degree eight. With `Tied105`, [unique105](../../preprints/erdos151-h13/checks/reduced105.py) proves isomorphism at 129 edges by equality of arc counts. This skips the degree-six floor at equality. The separate lower bound on graphs below 129 in the earlier general census is unchanged.

### Four Lean hypotheses after tranche 105

| Open hypothesis | Checked reduction and outstanding inputs |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | [Contact105.two_floors](../../preprints/erdos151-h13/checks/reduced105.py) uses the two floors only on copy-free residuals with 129–130 edges, `Tied105`, `Next 54` and five tests at 131–135. [RamseyContact105](../MathProofs/Erdos151/RamseyContact105.lean) adds §910 to each test. It resolves every disjoint pair covering at least four centers at 135, and every such pair in an 80-edge deletion at 134 or 135. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | `sparse105` requires just `Tied105` and `Next 54`. Each `Next t` still needs the thirteen 25/68 branches of [RamseyStages104](../MathProofs/Erdos151/RamseyStages104.lean) at budget t. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | [endpoint131_total](../../preprints/erdos151-h13/checks/ledger105.py) requires 84 at degree six, `Tied105`, `Next 55`, the total gain of §872 for four profiles and the tests on four others and eleven remaining. [Loss](../MathProofs/Erdos151/RamseyLoss105.lean), [spares](../MathProofs/Erdos151/RamseySpare105.lean) and [upper bounds](../MathProofs/Erdos151/RamseyUpper105.lean) supply the upper comparison. The ledger derives the lower comparison from a gain of 29 or 43 − p. The new external exclusions affect two of the eleven and supply no Lean proof. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | [RamseyHot105](../MathProofs/Erdos151/RamseyHot105.lean) excludes the rigid alternative under the endpoint hypotheses. `endpoint132_105` needs only `Last104 Hot105.Many`, with 2N(68) + N(69) ≥ 4 on eighteen eights. Alternatively `endpoint132_four` needs `Next 56` and `Last104 Four69`. The latter keeps at least four 69-edge deletions among the eighteen and no 68-edge deletion at any eight. |

The audit covers 202 modules and 5,672 constants. The isolated applications reuse declarations from the original definitions in a separate build. The full `RamseyCopy100`, `RamseyCopy67Bridge`, `RamseyContact100` and `RamseyEndpoint100` are **UNVERIFIED**. General Erdős #151 remains open.

## Tranche 104 · Ordinary cut and conditional tests

**PARTIAL.** [Replay](../../preprints/erdos151-h13/checks/README.md#replaying-tranche-104) · [Kernel log](../../preprints/erdos151-h13/checks/tranche104-lean.log) · [Inventory log](../../preprints/erdos151-h13/checks/tranche104-linked.log)

[RamseyPaint104](../MathProofs/Erdos151/RamseyPaint104.lean) proves that a partial colouring and a smaller certificate for each exception exclude a disjoint pack. [The emitter](../../preprints/erdos151-h13/checks/paint104.py) uses the exact row and signature equations from the colour stream at zero-based index 192000. The seven-node [witness](../../preprints/erdos151-h13/checks/paint104.json) gives `Map100.cut192000 : Good Settled` for that literal 25/67 graph. Its membership in the external stream is separate. [RamseyColumns104](../MathProofs/Erdos151/RamseyColumns104.lean) factors signatures through single-bit columns. The [last cut page](../../preprints/erdos151-h13/checks/page104.py) uses these identities for all thirteen tables at indices 613272–613284. It checks each original graph literal with the same declaration name and type. The [external search](../../preprints/erdos151-h13/checks/tranche104-palette.log) reproduces the proposed witnesses. The optional matrix proofs in [RamseyColor104](../MathProofs/Erdos151/RamseyColor104.lean) and [RamseyBlocks104](../MathProofs/Erdos151/RamseyBlocks104.lean) establish lookup and concatenation identities. Their full matrix decisions remain UNVERIFIED.

[RamseyStages104](../MathProofs/Erdos151/RamseyStages104.lean) uses `First` for the 25/67 stages and `Next t` for all thirteen minimum-score pairs at 25/68. At 76 + t edges the latter accepts a spoke, exclusion or support certificate, or a spanning order on each actual-budget completion. The finite inputs for both stages are open. The [four-test replay](../../preprints/erdos151-h13/checks/four104.py) imports isolated versions of the test definitions. It must remain separate from the original import chains.

### Four Lean hypotheses after tranche 104

| Open hypothesis | Checked reduction and inputs still needed |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | [RamseyContact104](../MathProofs/Erdos151/RamseyContact104.lean) gives three profiles on all 29 noncenters, a ceiling of 135 edges and the degree pattern at equality. `Contact104.of_stages` needs the starting floors 82, 76, 67 at degrees six to eight, `First`, `Next 54` and the five exact-size contact tests at 131–135. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | [RamseyCuts104](../MathProofs/Erdos151/RamseyCuts104.lean) forces at least six tight 68-edge cuts at 130 after raising the given floor. `sparse104` needs only `First` and `Next 54`. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | [RamseyParity104](../MathProofs/Erdos151/RamseyParity104.lean) eliminates the floors below six. `endpoint131` still needs 84 at degree six, `First`, `Next 55`, the two graph estimates on four profiles and the tests on four others and eleven remaining. The [external filter](../../preprints/erdos151-h13/checks/linked104.py) leaves 483 inventories across two of those eleven. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | [RamseyHot104](../MathProofs/Erdos151/RamseyHot104.lean) and `endpoint132` leave two cases. Some eight leaves 68 or 69 edges, or all 26 eights leave 70 with ordered double contact sum four. Both still require proof. The separate integer certificates in §890 still need placement and the indicated triangle implications. |

The full `RamseyCopy100`, `RamseyCopy67Bridge`, `RamseyContact100` and `RamseyEndpoint100` remain **UNVERIFIED**. General Erdős #151 is open. The order-free theorem of tranche 98 is independent of these tests.

## Tranche 103 · Copy, contact and endpoint reductions

**PARTIAL.** The [log](../../preprints/erdos151-h13/checks/tranche103-lean.log) records the resumed framework, checked implications and their axiom audit. The [replay](../../preprints/erdos151-h13/checks/replay103.sh) keeps its generated modules in an isolated directory. It reuses selected definitions from the full chains. They must stay separate from modules declaring the same names.

| Source | What the result establishes |
| --- | --- |
| [RamseyColor103](../MathProofs/Erdos151/RamseyColor103.lean) | `maskFun_eq` and `spokeCheck_of_lists` allow separate decisions for rows, signatures and clique exclusion. The synthetic case exercises all three. The five positive tables use catalogue membership and checked relabellings. No ordinary 25/67 colour decision is claimed. |
| [Copy replay](../../preprints/erdos151-h13/checks/focus103.py) | `stagesOfBranches` takes ten coverage and image pairs. `copy67OfStages` uses `Guard100.copy`. A zero-premise copy proof still needs the generated stages. |
| [RamseyMass103](../MathProofs/Erdos151/RamseyMass103.lean) | At degrees 6, 7 and 8, deletion floors of 82, 76 and 68 imply at least 130 edges. With no copy the last follows from 67 and the tight-cut implication. The bridge replay proves equality up to renumbering at 129 edges under these inputs. |
| [RamseyParity103](../MathProofs/Erdos151/RamseyParity103.lean) | At mass 262 a unit of neighbor deficit everywhere and two at every eight exclude all degrees below six and allow at most two sixes. The local label budget gives the nineteen-profile inequality. |

### Four Lean hypotheses after tranche 103

| Open hypothesis | Verified reduction and missing inputs |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Independent domination is exactly seven in every triangle-free spanning extension of the reference, excluding a short pocket with a copy. The tail at 260 still needs proof with the copy and floor inputs. The alternative uses a census through 130 and the tail at 262. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | The [sparse replay](../../preprints/erdos151-h13/checks/sparse103.py) uses the tight-cut count at 129. The copy test, local floors at 130 (or the active inputs) and `Sparse130` remain hypotheses. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | The parity step and [partition](../../preprints/erdos151-h13/checks/endpoint103.py) reduce to the upper and lower estimates on four profiles, the other four, and eleven remaining. The deletion floors and copy tests at 67 and 68 are inputs. The [external filter](../../preprints/erdos151-h13/checks/linked103.py) leaves 810 inventories across two of the eleven profiles. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | The [integer replay](../../preprints/erdos151-h13/checks/integer103.py) checks all 72 certificates. A passing layer must still be placed into one of the sixteen systems, including two conditional triangle bounds in six systems. |

The original `RamseyCopy100`, `RamseyCopy67Bridge`, `RamseyContact100` and `RamseyEndpoint100` remain **UNVERIFIED** in full. The order-free theorem in tranche 98 is independent of these tests. General Erdős #151 is open.

## Tranche 102 · The colour-bounded spoke search · verified · its kernel cost UNVERIFIED

**PARTIAL. Soundness and implication verified; no certificate decided in the kernel.** [RamseyColor102](../MathProofs/Erdos151/RamseyColor102.lean) replaces the tail filter of `excludes` by a greedy colouring of the candidate signatures and a branch that ends when the remaining colour classes are too few for a clique. The module passes [the pinned Lean 4.35.0 at trust level 0 with warnings as errors](../../preprints/erdos151-h13/checks/README.md#the-colour-bounded-spoke-search) in 2.7 seconds and 2.3 GiB. Its [build log and axiom audit](../../preprints/erdos151-h13/checks/tranche102-lean.log) cover 103 constants that depend only on propositional extensionality, classical choice and quotient soundness. `spokeCheck_of_color` turns a certificate of the new check into `spokeCheck k d g = true`, so the `Settled` pages of the proposed copy proof could use it and [Guard100.copy](../MathProofs/Erdos151/RamseyGuard100.lean) would consume them unchanged. No decision of the new check on a real table ran in the kernel: the kernel cost of a colour-bounded certificate is **UNVERIFIED**, the generator [stream100.py](../../preprints/erdos151-h13/checks/stream100.py) is unchanged, and no cut or interval page was built. An [external count](../../preprints/erdos151-h13/checks/tranche102-nodes.log) on 75 tables gives about 345 times fewer elementary steps for the search part. General Erdős #151 is open.

### What the kernel accepted

| Module | Checked declarations | Role |
| --- | --- | --- |
| [RamseyColor102](../MathProofs/Erdos151/RamseyColor102.lean) | `noClique_sound`, `excludes_of_noPack`, `spokeCheck_of_color`, `scan_sound`, `grow_spec`, `sort_spec`, `Colors.append_classes`, `testBit_disjointMask` | `Adj`, `Clique`, `clear`, `grow`, `sort`, `scan`, `noClique`, `Colors`, `disjointMask`, `masksOf` and `spokeCheck'` are the definitions. `noClique_sound` shows that a certificate excludes a clique of the wanted size inside the mask. `excludes_of_noPack` shows that a list without zeros and without a pack of `d` pairwise disjoint values satisfies `excludes d`. `spokeCheck_of_color` picks positions for a pack, turns it into a clique of masks and contradicts the certificate. |

The search keeps the signatures of `spokeSignatures k g` and the nonzero test. Two positions are adjacent when each disjointness mask contains the other; `masksOf` builds the masks in list order. A greedy colouring divides the candidates into classes without adjacent pairs, each built from the highest remaining candidate, in increasing order of colour, and the sorted list begins with the highest colour. The search takes the positions in that order. It ends a branch when the wanted clique size exceeds the colour at the head, since the remaining positions use no colour above it, and otherwise follows the neighbours of the head for a clique of size one less and continues with the rest. Fuel only produces `none`; a run that runs out of fuel certifies nothing, and the proofs never reason about it.

### What is measured and what is not

[color102.py](../../preprints/erdos151-h13/checks/color102.py) replicates the three searches in Python on the 24 tables of the first cut page and every 12,000th table of the stream, 75 tables in all. The list form of `excludes 8` needs 469,471,357 filter steps on the sample, the bit-mask form with the same order 4,464,668 positions, and the colour-bounded search 14,384 calls, 28,693 scan steps and 1,436,919 colouring steps. On the 51 stride tables a table costs 5.1 million filter steps against 14,900 colouring steps and 269 scan steps. This is an external count, not a kernel measurement. The walk over the independent sets, the signatures and the disjointness masks are unchanged and, by a count of their definitions, would dominate a colour-bounded certificate.

The tranche 101 framework closure was rebuilt on the tranche host as far as 159 of the 189 modules without the Seed100 blocks, beside a kernel micro-benchmark that the coordinator stopped after 7.5 hours with the host swap full; the elapsed times of that build are not comparable with tranche 101. The last 30 modules, the Seed100 blocks and every generated module remain as in tranche 101: the 943 interval pages at 19/40, the whole 25/67 stage and `RamseyCopy67Bridge` are **UNVERIFIED**.

### Four Lean hypotheses after tranche 102

| Hypothesis | Progress and remaining evidence |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Unchanged. [RamseyContact100](../MathProofs/Erdos151/RamseyContact100.lean) was not built. The standalone test is not covered by the census route. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | The implications from the stages to `Copy67` and from the 19/40 images to `Known` are kernel-checked (tranche 101). The cut certificates have a kernel-checked cheaper form whose kernel cost is unmeasured and which the generator does not yet emit. The 943 interval pages at 19/40, the whole 25/67 stage and `RamseyCopy67Bridge` remain UNVERIFIED. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | Unchanged. [RamseyEndpoint100](../MathProofs/Erdos151/RamseyEndpoint100.lean) was not built. Eleven profiles remain open even externally. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | Unchanged. The placement checks of §§728–741 remain external. |

All four tests and general Erdős #151 remain open in Lean. The sections below record earlier stages.

## Tranche 101 · Kernel checks of the copy framework · the 19/40 tables verified · certificates measured

**PARTIAL. Framework and 19/40 tables verified; interval and cut certificates UNVERIFIED.** The hand-written modules of tranches 99 and 100 pass [the pinned Lean 4.35.0 at trust level 0 with warnings as errors](../../preprints/erdos151-h13/checks/README.md#kernel-checks-of-the-copy-framework) on nibbles under the 12 GiB lane limit, with `-M24576` and no lower cap. The [build log and axiom audit](../../preprints/erdos151-h13/checks/tranche101-lean.log) cover the 206-module import closure: 7,484 constants depend only on propositional extensionality, classical choice and quotient soundness. Six older modules needed lint repairs and were rebuilt. The slope-two cover of the 14/23 family is complete in Lean. The 173 table modules of the 19/40 family and one generated interval page were also built. The remaining 943 interval pages at 19/40 need about 25 minutes and 10.8 GiB each on the tranche host. The cut certificates, raw maps and interval theorems of the 25/67 stage, the generated root `RamseyCopy100`, [RamseyCopy67Bridge](../MathProofs/Erdos151/RamseyCopy67Bridge.lean), [RamseyContact100](../MathProofs/Erdos151/RamseyContact100.lean) and [RamseyEndpoint100](../MathProofs/Erdos151/RamseyEndpoint100.lean) are **UNVERIFIED**. General Erdős #151 is open.

### What the kernel accepted

| Module | Checked declarations | Role in the copy implication |
| --- | --- | --- |
| [RamseyMap100](../MathProofs/Erdos151/RamseyMap100.lean) | `keep`, `Goal`, `Interval`, `part`, `join`, `finish`, `Span`, `single`, `merge`, `each` | `part` turns a kernel-decided alignment of numbered targets with a filtered band into an `Interval`. `join`, `finish`, `merge` and `each` assemble intervals and spans into one `Goal` and one `Each`. |
| [RamseyGuard100](../MathProofs/Erdos151/RamseyGuard100.lean) | `trial`, `excluded`, `Settled`, `positive`, `copy` | `copy` derives `Contains34 X` from `Rank99.Stages (Fin 34) 6 25 67 6 Window94.outer Settled`, a residual graph and an eight leaving 67 edges. This is the last step of the proposed `Copy67` proof. |
| [RamseyRank99](../MathProofs/Erdos151/RamseyRank99.lean) | `Stage`, `restore`, `rank`, `Stages`, `assemble`, `inner_known`, `middle_known`, `copy` | `restore` supplies a numbering only when every restored vertex passes the rank inequality. |
| [RamseySeed100](../MathProofs/Erdos151/RamseySeed100.lean) with its [tables](../MathProofs/Erdos151/RamseySeed100Tables.lean), [small maps](../MathProofs/Erdos151/RamseySeed100Small.lean) and ten blocks | `checkedQ*`, `viaQ*`, `covered14_23` | `covered14_23` passes: the 1,588 tables from 72 inputs with the 807 small maps. The ten blocks are generated by [seed100.py](../../preprints/erdos151-h13/checks/seed100.py). |
| [RamseySeed100Bridge](../MathProofs/Erdos151/RamseySeed100Bridge.lean) | `inputs`, `known_inputs`, `Images`, `of_images` | Fixes the nine input families of the 19/40 stage and turns the image certificate into `Known V 6 19 40 gs`. Passes, as do the 173 table modules `RamseyMid100P0`–`P168` and the root `RamseyMid100` with `family19_40`, `Mid` and `numbered`. |
| [RamseyFree99](../MathProofs/Erdos151/RamseyFree99.lean), [RamseySlots99](../MathProofs/Erdos151/RamseySlots99.lean), [RamseyHigh99](../MathProofs/Erdos151/RamseyHigh99.lean), [RamseyPair99](../MathProofs/Erdos151/RamseyPair99.lean), [RamseyModels99](../MathProofs/Erdos151/RamseyModels99.lean) | all declarations | Exclusion by a sweep or by support, slot degrees and sums, the two high-score stages, the two deletion orders and the four single-edge models. |

### The 19/40 tables and one interval page

The 173 generated table modules hold the 172,534 numbered targets of the 19/40 stage. All pass with 175 constants. One interval page, `RamseyVia100Q15E25P0N0`, passes with twelve theorems after 1,461.9 seconds and 11,348,204 KiB. The kernel thus accepted the generator's format, the alignment of the emitted integers with the numbered targets and the reduction on one page. The other 943 pages, the nine input roots and `RamseyMiddle100` are **UNVERIFIED**. Each page needs about 25 minutes and 10.8 GiB on the tranche host, 1.2 GiB below the lane limit.

### The 25/67 stage is measured, not built

The first cut page `RamseyOut100P0`, with 24 certificates by `decide +kernel` on `spokeCheck 7 8`, reached 8.0 GiB after 952.5 seconds and was stopped by the lane. The 25,554 cut pages, the 925 raw map modules, the 10,445 interval modules and `RamseyCopy100` remain **UNVERIFIED**. They need a coordinator decision between a long run on a larger host and a cheaper cut certificate. [The log](../../preprints/erdos151-h13/checks/tranche101-lean.log) gives every timing.

### Four Lean hypotheses after tranche 101

| Hypothesis | Progress and remaining evidence |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Unchanged. [RamseyContact100](../MathProofs/Erdos151/RamseyContact100.lean) has a closure of 10,653 modules and was not built. The standalone test is not covered by the census route. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | The implications from the stages to `Copy67` and from the 19/40 images to `Known` are kernel-checked. The finite stages are not: 943 interval pages at 19/40, the whole 25/67 stage and `RamseyCopy67Bridge` (closure 10,652) remain UNVERIFIED. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | Unchanged. [RamseyEndpoint100](../MathProofs/Erdos151/RamseyEndpoint100.lean) has a closure of 10,701 modules. Eleven profiles remain open even externally. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | Unchanged. The placement checks of §§728–741 remain external. |

All four tests and general Erdős #151 remain open in Lean. The preceding sections record earlier stages.

## Tranche 100 · Source for the copy implication

**PARTIAL. New Lean UNVERIFIED.** The [external counts](../../preprints/erdos151-h13/checks/tranche100-external.log) and [replay](../../preprints/erdos151-h13/checks/README.md#numberings-and-reserved-rows) concern §§864–879. The lane's 12 GiB limit blocked the required 24 GiB run. No new module or generated interval has a fresh build or axiom audit. The previous [415-module replay](../../preprints/erdos151-h13/checks/tranche98-lean.log) remains the evidence for the order-free K₄-free result and two-vertex extension.

### From the smaller covers to Copy67

1. [RamseySeed100](../MathProofs/Erdos151/RamseySeed100.lean) uses slope two at 14/23 and the original 1,588 target numberings. [RamseySeed100Bridge](../MathProofs/Erdos151/RamseySeed100Bridge.lean) fixes the nine middle inputs in `Seed100.known_inputs`. Its `of_images` reduces the cover at 19/40 to the minimum-list images. The [smaller cover generator](../../preprints/erdos151-h13/checks/raw100.py) transports the maps of the 20/46, 19/39 and 18/32 steps to their original target families.
2. [RamseyMap100](../MathProofs/Erdos151/RamseyMap100.lean) uses the slot degrees and neighbor sums in [RamseySlots99](../MathProofs/Erdos151/RamseySlots99.lean) before permuting. `Map100.part` checks the filtered lists in an interval of the first two masks. `join` and `finish` cover a single input. `Span` combines consecutive input indices. An empty list of codes still requires a check on the input.
3. [RamseyGuard100](../MathProofs/Erdos151/RamseyGuard100.lean) splits `Settled` into an ordinary spoke bound, an unrestricted exclusion and a supported layout. The second case excludes each reserved row using the full pool, then drops those rows and tests any remaining lists on the supplied six. The third uses [RamseyCover98](../MathProofs/Erdos151/RamseyCover98.lean).
4. [stream100.py](../../preprints/erdos151-h13/checks/stream100.py) emits `RamseyRaw100`, `RamseyMiddle100`, the guarded and direct tests, and the ten outer branches. Its final `RamseyCopy100` proposes `ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Map100.copy67 : MarkSums.Copy67` within `Erdos151`. The 37,614 streamed modules are generated on demand. The [packed decoder](../../preprints/erdos151-h13/checks/decode100.py) compares all nineteen branches with external forward counts. Lean still has to accept the dependencies, the computations and the final application. In particular this does not supply the separate 68-edge tests.

### Four Lean hypotheses after tranche 100

| Hypothesis | Progress and remaining evidence |
| --- | --- |
| [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | [RamseyContact100](../MathProofs/Erdos151/RamseyContact100.lean) gives a lower bound seven and a persistent witness of size seven for independent domination in triangle-free extensions. The pocket five dominates. Under `Copy67` it suffices to test mass at least 260, or at least 262 under `Census34`. The standalone test has no upper limit. |
| [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | External census through 130 in tranche 99. The proposed `Copy67` source and both low and high 68-edge stage hypotheses of [RamseyCensus99](../MathProofs/Erdos151/RamseyCensus99.lean) still need Lean verification. |
| [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | [RamseyEndpoint100](../MathProofs/Erdos151/RamseyEndpoint100.lean) splits the nineteen profiles under `Copy67` and `Endpoint99.At131`. Four require `Test Upper` and `Test Lower`, with their numerical incompatibility written separately. The four in `other` require the three earlier four-blank exclusions and the two-triple matching at (3,23,41). The eleven in `remaining` are open even externally. |
| [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | The external exclusions of §§728–741 still require formal placement and contact checks. |

All four remain open in Lean. The preceding scope notes below describe earlier stages. General Erdős #151 is open.

## Tranche 99 · External census through 130 · New Lean UNVERIFIED

The [order-free theorem](../MathProofs/Erdos151/RamseyAllH13.lean) and [two-vertex extension](../MathProofs/Erdos151/RamseyTwoCenters.lean) retain the audited tranche 98 proof. The additional sources below are conditional and have had static review only. See [the replay](../../preprints/erdos151-h13/checks/README.md#unrestricted-copy-test-and-high-branches) and [external log](../../preprints/erdos151-h13/checks/tranche99-external.log).

### From numbered cuts to the sparse test

1. [RamseyFree99](../MathProofs/Erdos151/RamseyFree99.lean) uses the zero charge on enlarged rows. A negative table needs only the exclusion of every pairwise compatible eight-row list passing the full miss test. A positive table uses [RamseyCover98](../MathProofs/Erdos151/RamseyCover98.lean). This route to a spanning copy avoids the ambient 129-edge floor.
2. [RamseySlots99](../MathProofs/Erdos151/RamseySlots99.lean) transfers degrees and neighbor sums from root, row and old-vertex positions. [RamseyRank99](../MathProofs/Erdos151/RamseyRank99.lean) asks for an image only after the proposed score is minimal. The 14/23 and 19/40 stages supply smaller covers. The 25/67 stage requires either exclusion or one of the five covered layouts. All three stages still need their finite evidence in Lean.
3. [RamseyHigh99](../MathProofs/Erdos151/RamseyHigh99.lean) uses the exact tie comparison of [RamseyTwo97](../MathProofs/Erdos151/RamseyTwo97.lean). At high scores either unrestricted exclusion or absence of completions at the specified budget suffices. The budget is 54 at 130 and 55 at 131. [RamseyPair99](../MathProofs/Erdos151/RamseyPair99.lean) separately compares the two deletion orders and gives the Hall inequalities.
4. [RamseyStageBridge99](../MathProofs/Erdos151/RamseyStageBridge99.lean) states `MarkSums.Copy67.of_stages`, transfers an actual spanning map for each list at scores through 76 via `actualAt`, and combines the three staged hypotheses in `Window96.sparse_of_stages`. No external computation is imported as a theorem.

### The census and the next two sizes

[RamseyCensus99](../MathProofs/Erdos151/RamseyCensus99.lean) states that under `Copy67`, the low-score and high-score tests together are equivalent to [Census34](../MathProofs/Erdos151/RamseyRemaining.lean). The resulting earlier `ShortTest34` bypasses the short-layer obstruction. It does not establish the standalone `PocketContactTest 258`. Under this census every graph without a copy at 131 edges must be critical. At 132 it contains a critical spanning subgraph with at least 131 edges. [RamseyModels99](../MathProofs/Erdos151/RamseyModels99.lean) reduces the 130-edge models to four representatives under the census. Its [generator](../../preprints/erdos151-h13/checks/models99.py) checks the thirteen maps externally.

[RamseyEndpoint99](../MathProofs/Erdos151/RamseyEndpoint99.lean) states `Endpoint99.At131.of_stages` for `actualAt 55` and `highStageAt 55`. This proves the implication from a 68-edge cut to a copy **under those finite hypotheses**. With `Copy67` it gives the 69-edge floor outside a spanning copy. The degree calculation in `Endpoint99.degrees` uses parity on the vertices below degree eight. It rules out fives, limits sixes to two and requires at least 12, 18 or 22 cuts at 69 according to the number of sixes. The [independent arithmetic check](../../preprints/erdos151-h13/checks/endpoint99.py) also treats the converse on all 66 two-edge additions. The 132-edge exceptions of §789 prevent extending this copy implication to that size.

### Four Lean hypotheses after tranche 99

| Edges | Original hypothesis | Evidence and remaining work |
| --- | --- | --- |
| 129–130, short | [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Excluded externally in §255. The contact tests still need Lean proofs. |
| 129–130, long | [MarkSums.Sparse94](../MathProofs/Erdos151/RamseySparse94.lean) | All 613,285 tables at 25/67 and all twelve branches at 130 are covered externally, including 1,097,404 assigned tables at 19/39 and 279,649 at 18/34. The numbering and exclusion certificates remain open in Lean. |
| 131 | [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | 22 in the original list. Under `Copy67` and `At131`, `Endpoint99.reduce` needs 19. The earlier four-blank exclusions and §863 leave sixteen externally. |
| 132 | [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | Excluded externally in §§728–741. The weighted count of §§840–841 leaves the placement checks. |

All four hypotheses and general Erdős #151 remain open in Lean. Earlier sections below record the scope at the time of each replay.

## Tranche 98 · Order-free theorem verified · Separate tests PARTIAL

For every finite K₄-free host with H(n) = 13, [Erdos151.bound_h13](../MathProofs/Erdos151/RamseyAllH13.lean) gives a transversal of the nonsingleton maximal cliques of size at most n − 13, without an order assumption. [bound_of_two_centers and bound_of_two_live_six](../MathProofs/Erdos151/RamseyTwoCenters.lean) extend the result under the local four-clique conditions with H(n) ≥ 13. In particular, in each undetermined four-clique it suffices to have two vertices each incident to at most six edges lying in triangles. The four layer tests below are independent of these conclusions. General Erdős #151 remains open.

The [serial Lean replay](../../preprints/erdos151-h13/checks/README.md#replaying-the-order-free-proof) uses two generated block proofs with the original four theorem statements. All downstream graph modules come directly from the checkout. The [build log and axiom audit](../../preprints/erdos151-h13/checks/tranche98-lean.log) cover 25,566 declarations in the 415-module proof tree. Only propositional extensionality, classical choice and quotient soundness occur. See [verification and scope](../../VERIFY-179.md#tranche-98-2026-12-30) for the fresh builds and the 188 unchanged imports. The original interval chains and whole-project build remain unverified.

### From the four blocks to the transversal

1. [RamseyLane98](../MathProofs/Erdos151/RamseyLane98.lean) proves simultaneous lower bounds on prices using natural-number digits. [RamseyPrice98](../MathProofs/Erdos151/RamseyPrice98.lean) gives 404 direct checks on 19/38 and 479 joint checks on 20/45. [RamseyFourPrice98](../MathProofs/Erdos151/RamseyFourPrice98.lean) covers degree four on 20/45. [RamseyReprice98](../MathProofs/Erdos151/RamseyReprice98.lean) verifies successive deletions for the thirteen exceptions via [1,503 rounds](../../preprints/erdos151-h13/checks/reprice98.json). The [generator](../../preprints/erdos151-h13/checks/active98.py) joins all 1,854 decisions.
2. [RamseySlope97](../MathProofs/Erdos151/RamseySlope97.lean) and [RamseyJoin97](../MathProofs/Erdos151/RamseyJoin97.lean) give the floors of 65, 83 and 93 edges at orders 25, 27 and 28. The earlier inputs at 23, 26 and 29 complete [active_inputs](../MathProofs/Erdos151/RamseyActiveInputs.lean). This gives `ramsey_ten43` and `Thin.bound125`. Under minimum degree five the separate route through [RamseyHigh98](../MathProofs/Erdos151/RamseyHigh98.lean) and [RamseyFive98](../MathProofs/Erdos151/RamseyFive98.lean) finds twelve 19/38 cuts of maximum degree at most five and needs only five repriced tables.
3. [RamseyPair46](../MathProofs/Erdos151/RamseyPair46.lean), [RamseyStar39](../MathProofs/Erdos151/RamseyStar39.lean) and [RamseyActive61](../MathProofs/Erdos151/RamseyActive61.lean) prove the free-set statement from 61. [RamseyWitness60](../MathProofs/Erdos151/RamseyWitness60.lean) and its [tree](../MathProofs/Erdos151/RamseyWitness60Tree.lean) force that order under H(n) ≥ 13. [RamseyAllH13](../MathProofs/Erdos151/RamseyAllH13.lean) removes the order assumption. [RamseyLiveSix](../MathProofs/Erdos151/RamseyLiveSix.lean) and [RamseyTwoCenters](../MathProofs/Erdos151/RamseyTwoCenters.lean) supply the host extensions.

### The 25/67 copy test

[RamseyPeel98](../MathProofs/Erdos151/RamseyPeel98.lean) removes a row when six missed sevens cover its possible partners. [RamseyColumns98](../MathProofs/Erdos151/RamseyColumns98.lean) checks the signatures by singleton intersections. [RamseyShort98](../MathProofs/Erdos151/RamseyShort98.lean) completes the reduced list on layout zero. The five [generated checks](../../preprints/erdos151-h13/checks/cover98.py) give [Peel98.positive](../MathProofs/Erdos151/RamseyCover98.lean) unconditionally. The nine enlarged lists yield one rejection and eight forced spanning copies.

[RamseyOutside98](../MathProofs/Erdos151/RamseyOutside98.lean) combines the three actual budgets into one test on maximal rows with total deficit at most two. The [sample](../../preprints/erdos151-h13/checks/README.md#the-five-layouts-and-a-negative-sample) exhausts 125 pools externally and proves index 31 in Lean. The copy implication still needs the 129-edge floor, numbering and all outside exclusions. No unconditional `Copy67` follows here.

### Four Lean hypotheses after tranche 98

[RamseySparse94](../MathProofs/Erdos151/RamseySparse94.lean) retains four hypotheses. Each remains open in Lean.

| Edges | Original hypothesis | Current evidence |
| --- | --- | --- |
| 129–130, short | [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | External exclusion in §255. [RamseyContact97](../MathProofs/Erdos151/RamseyContact97.lean) gives three patterns at eighteen contacts. |
| 129–130, long | `MarkSums.Sparse94` | 167 and 78 profiles. Under [Copy67](../MathProofs/Erdos151/RamseyCopy67Bridge.lean) the marked reduction retains 70 at 130. Ten of twelve unmarked branches have external coverage. [RamseyBranch98](../MathProofs/Erdos151/RamseyBranch98.lean) gives an exact last-row test for 18/34 and 19/39, with [samples](../../preprints/erdos151-h13/checks/README.md#a-last-spoke-on-the-two-remaining-branches) on both. |
| 131 | [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | 22 profiles in source, seventeen after external exclusions. |
| 132 | [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | One profile, excluded externally by §§728–741. [RamseyEndpoint98](../MathProofs/Erdos151/RamseyEndpoint98.lean) proves a weighted lower bound on the number of failed deletions under the linked-six assumptions. The placement tests remain external. |

The entries below record earlier stages. The verification status above supersedes the earlier order and price limits.

## Tranche 97 · PARTIAL · Full Lean build UNVERIFIED

[Sections 806–827](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) give integer exclusion certificates, forced spanning copies, and two further external exclusions at 130 edges. Both PDFs have been rebuilt. The [verification record](../../VERIFY-179.md#tranche-97-2026-12-30) distinguishes fresh module builds, isolated implications and external calculations. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and the two-small-vertex extension remain written.

### Four Lean hypotheses after tranche 97

The four tests of [RamseySparse94](../MathProofs/Erdos151/RamseySparse94.lean), the copy hypotheses and general Erdős #151 remain open in Lean.

| Edges | Original hypothesis | Current status |
| --- | --- | --- |
| 129–130, short | [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Excluded externally by §255. [Contact97.sharpen](../MathProofs/Erdos151/RamseyContact97.lean) leaves three patterns at eighteen contacts on the 80-edge cut. The [adapter](../MathProofs/Erdos151/RamseyPocket97.lean) remains unbuilt. |
| 129–130, long | `MarkSums.Sparse94` | 167 and 78 profiles. Under [Copy67](../MathProofs/Erdos151/RamseyCopy67Bridge.lean) the marked reduction retains 70 at 130. The unmarked route has external coverage on ten of twelve branches. |
| 131 | [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | 22 in source, seventeen after external exclusions. |
| 132 | [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | One in source, excluded externally by §§728–741. |

### The two large budget tests

* [RamseyWeighted97](../MathProofs/Erdos151/RamseyWeighted97.lean) proves `Weight97.empty` for arbitrary nonnegative prices on independent tests. The [integer check and generators](../../preprints/erdos151-h13/checks/README.md#price-certificates-and-spanning-maps) cover 1,841 of 1,854 decisions by prices, the other thirteen by earlier intervals. First generated parts, one shared pair of decisions and the conditional joins passed Lean. Both complete families are **UNVERIFIED**.
* [RamseySlope97](../MathProofs/Erdos151/RamseySlope97.lean) proves coverage and exclusion for the single 18/30 table, then `floor25_of_19` from the 19/38 family. [RamseyJoin97](../MathProofs/Erdos151/RamseyJoin97.lean) supplies the higher orders and proves `Join97.inputs` under `priced19`, `Blocked exceptions 6 5 21` and `priced20`. The latter applies one price to both degrees six and seven. [RamseyActiveInputs](../MathProofs/Erdos151/RamseyActiveInputs.lean) uses this supporting line at order 25. Its aggregate build remains outstanding.
* [RamseyNine97](../MathProofs/Erdos151/RamseyNine97.lean) proves `Join97.floor64` and `many38` without the two large families. Every triangle-free graph at order 25 and cap seven with at most 64 edges has exactly 64 and at least nine roots leaving 19/38. [RamseyDegree97](../MathProofs/Erdos151/RamseyDegree97.lean) proves there are 22 fives and three sixes if minimum degree is at least five. [RamseyPair97](../MathProofs/Erdos151/RamseyPair97.lean) checks the thirteen shapes and proves the two-neighbor restrictions. Under that minimum degree, `floor_of_nine` needs `priced19` and only nine further exclusions for 65. The separate paired-deletion calculation in §§816–817 remains external.

### The 25/67 copy test

* [RamseySpanning97](../MathProofs/Erdos151/RamseySpanning97.lean) proves `Positive97.Support.copy` and `of_layout` from the points forced in enlarged rows. [RamseyPositive97](../MathProofs/Erdos151/RamseyPositive97.lean) supplies five layouts, eight lists of required entries and eight orders. [RamseySupport97](../MathProofs/Erdos151/RamseySupport97.lean) verifies every spanning map. [RamseyReduce97](../MathProofs/Erdos151/RamseyReduce97.lean) rejects a ninth packing by an independent pair and proves `from_cover`.
* [RamseyCover97](../MathProofs/Erdos151/RamseyCover97.lean) proves `cover_of_tests` from the 129-edge floor, a numbering by the outside family and the five layouts, a negative check on actual lists of 54, 55 or 56 entries outside, and a pair-list check on the five. The two new `Copy67` implications passed an isolated check with an explicit floor. The bridge itself remains unbuilt.
* [RamseyNarrow97](../MathProofs/Erdos151/RamseyNarrow97.lean) prices the independent sevens missed by a maximal row. [RamseyShortlist97](../MathProofs/Erdos151/RamseyShortlist97.lean) verifies the restricted searches on layouts 1–4. [RamseyFour97](../MathProofs/Erdos151/RamseyFour97.lean) joins the separate results. The split replays verify pair coverage on layouts 1–4. Their join leaves layout zero, numbering, the negative test outside and the 129-edge floor. See the [replay](../../preprints/erdos151-h13/checks/README.md#fewer-maximal-rows-on-four-of-the-five-layouts).

### Two high branches remain externally

* [RamseyParity97](../MathProofs/Erdos151/RamseyParity97.lean) proves `even_row` and applies it at 19/40, forcing at least six minimizing vertices, an independent triple and at least two minima outside the closed neighborhood of each minimum. [RamseyOverlap97](../MathProofs/Erdos151/RamseyOverlap97.lean) proves the neighbor-sum bound and its form on any subset of overlaps. [RamseyTwo97](../MathProofs/Erdos151/RamseyTwo97.lean) characterizes the tie rule by local inequalities. Its `two_left` assumes the earlier alternatives are absent.
* The complete [18/33](../../preprints/erdos151-h13/checks/README.md#completing-the-1833-stream) and [19/40](../../preprints/erdos151-h13/checks/README.md#all-minimum-roots-at-1940) streams exclude actual lists externally on 5,222,372 and 251 assigned tables. The remaining external tests are 18/34 and 19/39. The [Lean reduction](../MathProofs/Erdos151/RamseyPartition96.lean) still needs its copy and exclusion hypotheses.

## Tranche 96 · PARTIAL · Full Lean build UNVERIFIED

[Sections 782–805](../../preprints/erdos151-h13/paper.md) and the [supplement](../../preprints/erdos151-h13/active-transfers.tex) exclude five sixes at 130 under the 68-edge floor and give external coverage on eight of the twelve nonempty minimum branches. The last kernel-checked unconditional K₄-free range at H(n) = 13 starts at 65. The order-free proof and the two-small-vertex extension remain written. Both PDFs were rebuilt through §805. The [build record](../../VERIFY-179.md#tranche-96-2026-12-30) lists the separately checked Lean modules.

### Four Lean hypotheses after tranche 96

The [original reduction](../MathProofs/Erdos151/RamseySparse94.lean) retains all four tests. For K₄-free hosts of order at least 63 satisfying H13, the two new routes replace the sparse test using [Copy67](../MathProofs/Erdos151/RamseyCopy67Bridge.lean). The four tests, the separate copy hypotheses and general Erdős #151 remain open in Lean.

| Edges | Original hypothesis | Current scope |
| --- | --- | --- |
| 129–130, short | [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Excluded externally by §255. |
| 129–130, long | `MarkSums.Sparse94` | 167 and 78 profiles. Under `Copy67` only 70 marked profiles at 130 remain in `Sparse96`. |
| 131 | [Endpoint117 131 forty131](../MathProofs/Erdos151/RamseyForty94.lean) | 22 in source, seventeen after external exclusions. |
| 132 | [Endpoint117 132 only132](../MathProofs/Erdos151/RamseyFloor117Limits.lean) | One in source, excluded externally by §§728–741. |

### Two routes at 130 edges

* [RamseyFiveSix96](../MathProofs/Erdos151/RamseyFiveSix96.lean) counts contacts from five sixes. In `Erdos151.MarkSums.FiveSix96`, `pair` forces two sevens sharing four neighbors. `Pair.center` selects their common six by parity.
* [RamseyDouble96](../MathProofs/Erdos151/RamseyDouble96.lean) uses [leaf_coverage](../MathProofs/Erdos151/RamseyLeafCoverage.lean) and [read_layout](../MathProofs/Erdos151/RamseyBudgetCatalogue.lean) for `min22`. The cut in `Pair.cut` has at most 61 edges. Thus its minimum degree is at least five.
* [RamseyNoFiveSix96](../MathProofs/Erdos151/RamseyNoFiveSix96.lean) counts at least 24 incidences into this cut of order 22 in `exclude`. At equality in [degree_budget](../MathProofs/Erdos151/RamseyEndpointDegrees.lean), `saturated` rules out excess five. [Sparse96.reduce](../MathProofs/Erdos151/RamseySparse96.lean) passes both restrictions through `bound_from_sparse96`, removing three entries from the previous 73. This argument is independent of the restoration at 25/68.
* [RamseyWindow96](../MathProofs/Erdos151/RamseyWindow96.lean) gives `bound_from_windows96` via `Window96.reduce`. It replaces `Sparse96` by `Copy68At early` and `Copy68At late`. The former concerns 17/25–26, 18/30–31, 19/37 and 20/44. The latter concerns 18/32–34 and 19/38–40. Given the first test, `narrow` puts every 68-edge cut of a counterexample in the second list and uses `many` to require at least two vertices scoring at most 80.
* The [17-vertex replay](../../preprints/erdos151-h13/checks/branch17.py) and the [four new branches](../../preprints/erdos151-h13/checks/README.md#four-more-branches-at-2568) support the first copy test externally. Both hypotheses concern 130 edges. The [reverse search](../../preprints/erdos151-h13/checks/reverse96.py) exhibits exceptions to the corresponding claim at 132. See [verification](../../VERIFY-179.md#tranche-96-2026-12-30).

### Repair of the large cap-seven checks

[Sections 792–795](../../preprints/erdos151-h13/paper.md) return to the budgets of §154. [RamseyBudgetReuse](../MathProofs/Erdos151/RamseyBudgetReuse.lean) drops the first enlarged row. [RamseyForcedScreen](../MathProofs/Erdos151/RamseyForcedScreen.lean) generalizes the missed-five test to five remaining partners. [RamseyBudgetGuard](../MathProofs/Erdos151/RamseyBudgetGuard.lean) uses this to omit one impossible mask on eight inputs. The proofs of `grow_succ` and `empty_guarded_six` were freshly checked.

[RamseyBlock19E38](../MathProofs/Erdos151/RamseyBlock19E38.lean) and [RamseyBlock20E45](../MathProofs/Erdos151/RamseyBlock20E45.lean) now join 6,175 and 2,728 intervals respectively. The original public statements are unchanged. Both first parts passed the kernel, along with complete joins on 19/38 index 416, 20/45 index zero and the two higher orders on 20/45 index 274. The [full external checks and source audit](../../preprints/erdos151-h13/checks/README.md#first-row-intervals-at-1938-and-2045) passed. **The complete families remain UNVERIFIED in Lean.**

### Eight branches and four exclusions

[Sections 796–805](../../preprints/erdos151-h13/active-transfers.tex) extend the [unmarked search](../../preprints/erdos151-h13/checks/README.md#the-two-branches-at-score-76) to 18/32 and 19/38. These two streams have 982,158 identical tied tables and 4,930,300 distinct numbered tables in their union. All five 130-edge lists contain the reference. The eight externally tested branches leave **18/33, 18/34, 19/39 and 19/40** open. The new definitions use degree and size. For an input q/c the degree is 24 − q.

* [RamseyHigh96](../MathProofs/Erdos151/RamseyHigh96.lean) gives the split `alternative` using the freshly checked [at68_reduced](../MathProofs/Erdos151/RamseyNo17.lean). `High` includes the local neighbor degree inequality and the exact deficit with surplus.
* [RamseyPriority96](../MathProofs/Erdos151/RamseyPriority96.lean) proves `every_minimum` and `priority`. If no root belongs to `through76`, pick a minimum of largest degree. Then a minimum of degree five is needed only if all minimizing degrees are five.
* [RamseyCopyScores96](../MathProofs/Erdos151/RamseyCopyScores96.lean) tests the neighbor sums on every reference variant. [RamseyNoHigh96](../MathProofs/Erdos151/RamseyNoHigh96.lean) transfers the strict violation through the spanning bijection from [covers34](../MathProofs/Erdos151/RamseyCover.lean). At 130 edges `no_high_copy` rules out a spanning copy whenever a degree-eight cut leaving 68 satisfies `High`.
* [RamseyPartition96](../MathProofs/Erdos151/RamseyPartition96.lean) proves `copy_iff_absent` and `cover_cut`. These four steps are kernel-checked. They make the remaining copy demand equivalent to an exclusion test. They do not prove `NoHigh`. The [first 128 inputs per branch](../../preprints/erdos151-h13/checks/README.md#the-four-higher-score-samples) gave no actual lists on 333,501 retained tables.
* [RamseyHigh96Bridge](../MathProofs/Erdos151/RamseyHigh96Bridge.lean) supplies `bound_from_high96` in source, using `Copy68At through76` and `NoHigh` in addition to the short, 67-edge and two endpoint hypotheses. This final bridge depends on the unverified aggregate.

## Tranche 95 · PARTIAL · Lean UNVERIFIED

[Sections 760–781](../../preprints/erdos151-h13/paper.md) and the [supplement](../../preprints/erdos151-h13/active-transfers.tex) treat equality in the seven-row test, five blanks at 130 and four at 131. The kernel-checked unconditional K₄-free range at H(n) = 13 still begins at 65. The order-free proof and two-small-vertex extension remain written. Both PDFs through §403 await coordinator rebuilds through §781.

### Four Lean hypotheses after tranche 95

The original [bound_from_sparse94](../MathProofs/Erdos151/RamseySparse94.lean) has the four hypotheses below. [RamseySparse95](../MathProofs/Erdos151/RamseySparse95.lean) gives the alternative `Erdos151.bound_from_sparse95` for a K₄-free host of order at least 63 satisfying H13. It splits the second hypothesis into [Copy67](../MathProofs/Erdos151/RamseyCopy67Bridge.lean) and `MarkSums.Sparse95` via [bound_from_copy67](../MathProofs/Erdos151/RamseySparse130.lean). All four tests, the separate unmarked copy test and general Erdős #151 remain open.

| Edges | Original hypothesis | Current scope |
| --- | --- | --- |
| 129–130, short | [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Excluded externally by §255. |
| 129–130, long | `MarkSums.Sparse94` | 167 and 78 profiles. Under `Copy67` the marked test needs only 73 profiles at 130. |
| 131 | `MarkSums.Endpoint117 131 forty131` | [22 in source](../MathProofs/Erdos151/RamseyForty94.lean), seventeen after the external exclusions. |
| 132 | `MarkSums.Endpoint117 132 only132` | One in source, excluded externally by §§728–741. |

### From 44 forced entries to the marked test at 130

* [RamseyRecheck95](../MathProofs/Erdos151/RamseyRecheck95.lean) gives `Recheck95.exclude` in `Erdos151.ActiveCuts.RowMasks.CutSearch`. At equality the forced rows are the original rows. [RamseyScreen66](../MathProofs/Erdos151/RamseyScreen66.lean) and [RamseyUnion66](../MathProofs/Erdos151/RamseyUnion66.lean) pass the test to [the two exceptional tables](../MathProofs/Erdos151/RamseyLocal66Spoke0958.lean). [Thin.seven67_small](../MathProofs/Erdos151/RamseyFloor117.lean) now works through 117 edges.
* [budget117_of_six](../MathProofs/Erdos151/RamseyBlank117.lean) retains the intermediate mass. [floors95](../MathProofs/Erdos151/RamseyPair95.lean) charges two at both 25 and 26 after a six when e + t = 135. [Floors95.limit](../MathProofs/Erdos151/RamseyBudget95.lean) bounds the net gain above by eleven at (5,18,40).
* [RamseyPrice95](../MathProofs/Erdos151/RamseyPrice95.lean) gives p ≤ 20 at five blanks and forty incidences when each neighborhood has loss at least two. The [contact bound](../MathProofs/Erdos151/RamseyPrice95Contacts.lean), [positive support estimate](../MathProofs/Erdos151/RamseyPrice95Support.lean) and [private19_130](../MathProofs/Erdos151/RamseyPrice95Private.lean) exclude p = 20. At nineteen the [equality cases](../MathProofs/Erdos151/RamseyPrice95Equality.lean) force a [double seeing three blanks](../MathProofs/Erdos151/RamseyPrice95Spare.lean) and hence [seven independent vertices using three marks](../MathProofs/Erdos151/RamseyPrice95One.lean).
* At eighteen the [last cost estimate](../MathProofs/Erdos151/RamseyPrice95Zero.lean) conflicts with a net gain of twelve. [Charges95.each](../MathProofs/Erdos151/RamseyCharges95.lean) pays for a mixed pair using the intersection or a missed row. [Charges95.net and no_five130](../MathProofs/Erdos151/RamseyNet95.lean) complete the contradiction.
* [Thin.many_cuts68](../MathProofs/Erdos151/RamseyCuts130.lean) and [capped130](../MathProofs/Erdos151/RamseyLoss95.lean) give the number of 68-edge cuts and 11a + 2b ≤ 16. [RamseyWindow95](../MathProofs/Erdos151/RamseyWindow95.lean) gives minimum-score branches. [Window95.floor17](../MathProofs/Erdos151/RamseyNo17.lean) removes 17/24. `Cuts95` retains the twelve remaining branches, the neighbor loss and at least six degree-eight neighbors per such cut.
* The [three external exclusions at 131](../../preprints/erdos151-h13/checks/README.md#restored-cuts-at-four-blanks) use §758. The [inner-stage replay](../../preprints/erdos151-h13/checks/README.md#inner-stages-for-the-68-edge-cuts) stops before the outer restoration. The [separate three-branch replay](../../preprints/erdos151-h13/checks/README.md#controls-and-the-17-vertex-inputs-at-2568) excludes 17-vertex inputs externally at 130. The other ten branches remain open. See [verification](../../VERIFY-179.md#tranche-95-2026-12-28).

## Tranche 94 · PARTIAL · Lean UNVERIFIED

[Sections 742–759](../../preprints/erdos151-h13/paper.md) and the [supplement](../../preprints/erdos151-h13/active-transfers.tex) treat a six meeting a seven, four restored marks at 131 edges and six triples at 129. The last unconditional K₄-free range checked by the kernel at H(n) = 13 starts at order 65. The order-free argument and the extension with two small vertices are written. The PDFs cover §403 and both await coordinator rebuilds through §759.

### Four Lean hypotheses after tranche 94

[RamseySparse94](../MathProofs/Erdos151/RamseySparse94.lean) gives `Erdos151.bound_from_sparse94` for K₄-free hosts of order at least 63 satisfying H13. It applies [bound_from_floor117](../MathProofs/Erdos151/RamseyFloor117Limits.lean) using `Sparse94.reduce` and `reduce_forty131`. All four formal tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 129–130, short | [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | The two searches in §255 are external. |
| 129–130, long | `MarkSums.Sparse94` | 167 and 78 in source. The external counts are zero and 78 after the 25/67 search. |
| 131 | `MarkSums.Endpoint117 131 forty131` | 22 in source, 20 after the external exclusions. |
| 132 | `MarkSums.Endpoint117 132 only132` | One entry (2,24,40) in source, excluded externally in §§728–741. |

### Separating the unmarked test at 67

[RamseyCopy67Bridge](../MathProofs/Erdos151/RamseyCopy67Bridge.lean) states `MarkSums.Copy67` as a hypothesis. It says that any degree-eight cut leaving 67 edges forces a spanning copy of `base34`. This is the conclusion of the [external enumeration](../../preprints/erdos151-h13/checks/full94.py). In source, `Copy67.unique` combines that assumption with the 66-edge argument and the count of cuts to identify every residual at 129. Outside a spanning copy, `Copy67.lower` and `Copy67.cuts` give floors 130 on the graph and 68 on every degree-eight cut.

[RamseySparse130](../MathProofs/Erdos151/RamseySparse130.lean) gives an alternative `Erdos151.bound_from_copy67`. It splits the sparse hypothesis into `Copy67` and `Sparse130`, retaining the short test and both endpoint tests. At exactly 130 every vertex needs at least two units of loss on its neighbors by `MarkSums.loss130`. Formal certification of the 25/67 cover and of all its restorations is open.

### The incidence floor and the tight cuts

* [RamseyBonus94Repeat](../MathProofs/Erdos151/RamseyBonus94Repeat.lean) gives at most one repeated mark pair at 39 incidences and three blanks. [RamseyBonus94Cross](../MathProofs/Erdos151/RamseyBonus94Cross.lean) counts distinct meetings and [RamseyBonus94](../MathProofs/Erdos151/RamseyBonus94.lean) adds the extra gain at order 26. [RamseyForty94](../MathProofs/Erdos151/RamseyForty94.lean) gives `MarkSums.long40` and filters the 131 list. The two entries with 39 incidences were already excluded externally.
* [RamseyCuts129](../MathProofs/Erdos151/RamseyCuts129.lean) gives `Thin.many_cuts67`. The new `Cuts94` records the count and exact loss on these neighborhoods. [RamseyWindow94](../MathProofs/Erdos151/RamseyWindow94.lean) proves a root can minimize the adjusted score in one of ten branches at 25/67, with seven and nine branches at 14/23 and 19/40. This only selects a cut. The row enumeration is separate.
* [RamseySevens94](../MathProofs/Erdos151/RamseySevens94.lean) counts eights that miss the triples. [RamseyShared94](../MathProofs/Erdos151/RamseyShared94.lean) gives nonadjacency of the sevens, two triple neighbors each, a common-neighbor bound and at most five edges on the triples. The 129-edge part of `Sparse94` uses these at excess six.
* The [external counts](../../preprints/erdos151-h13/checks/README.md#forty-incidences-and-six-sparse-exclusions) at 129 and 131 use the stored covers and ordinary finite searches. They are absent from the Lean proof. See the [verification record](../../VERIFY-179.md#tranche-94-2026-12-28) for replay scope and pending audits.

## Tranche 93 · PARTIAL · Lean UNVERIFIED

[Sections 718–741](../../preprints/erdos151-h13/paper.md) and the [supplement](../../preprints/erdos151-h13/active-transfers.tex) exclude the 132-edge endpoint externally. The unconditional K₄-free result at H(n) = 13 was last kernel-checked from order 65. The order-free proof and two-small-vertex extension remain written. Both PDFs are through §403 and await coordinator rebuilds through §741.

### Four Lean hypotheses after tranche 93

[RamseyFloor117Limits](../MathProofs/Erdos151/RamseyFloor117Limits.lean) gives `Erdos151.bound_from_floor117` for K₄-free hosts of order at least 63 satisfying H13. It applies [bound_from_floor129](../MathProofs/Erdos151/RamseyFloor129Limits.lean) after strengthening the three long tests. All four formal tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 129–130, short | [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Unchanged. Both searches of §255 remain external. |
| 129–130, long | `MarkSums.Sparse117` | At least forty incidences. At most 135 edges plus blanks through 41 incidences. Additional restrictions at 129 with excess six. The two counts are 167 and 78, totaling 245. |
| 131 | `MarkSums.Endpoint117 131 gain131` | 24 triples in source, 22 with external exclusions. The new restoration and blank bounds apply. |
| 132 | `MarkSums.Endpoint117 132 only132` | One triple (2,24,40) with a contact sum on every six. Zero after the external tests. |

### From the deletion tables to the contact sum

* [RamseyLocalNumbering](../MathProofs/Erdos151/RamseyLocalNumbering.lean) tightens the signature threshold on 26 vertices apart from the one [six-row table](../MathProofs/Erdos151/RamseySix75.lean). The five missed positions give `Thin.six76`. The previous conclusions at 25 and 26 remain available.
* [RamseyForcedScreen](../MathProofs/Erdos151/RamseyForcedScreen.lean) and [RamseyScreen66](../MathProofs/Erdos151/RamseyScreen66.lean) test seven neighbors while allowing for repeated enlarged rows. [RamseyCover66](../MathProofs/Erdos151/RamseyCover66.lean) now also supplies the exclusion with at most 43 entries. [RamseyFloor117](../MathProofs/Erdos151/RamseyFloor117.lean) uses it only through 116 edges on 33 vertices. [RamseyBlank117](../MathProofs/Erdos151/RamseyBlank117.lean) applies the resulting unmarked floor to five restored marks.
* [RamseyExcess93Rows](../MathProofs/Erdos151/RamseyExcess93Rows.lean) reserves twelve of fourteen missing degrees at the triples. [RamseyExcess93](../MathProofs/Erdos151/RamseyExcess93.lean) uses the two spare units to cap incidence at 44. [RamseyExcess93Degrees](../MathProofs/Erdos151/RamseyExcess93Degrees.lean) excludes degree five. [RamseyExcess93Blocks](../MathProofs/Erdos151/RamseyExcess93Blocks.lean) and [RamseyExcess93Sevens](../MathProofs/Erdos151/RamseyExcess93Sevens.lean) then fix the degree counts at six sixes and two sevens.
* [RamseyGoodSixPrices](../MathProofs/Erdos151/RamseyGoodSixPrices.lean) bounds the sum over five pairs by 53 plus the contacts of the two doubles. [RamseySixPair93](../MathProofs/Erdos151/RamseySixPair93.lean) preserves the second gain at 26 and applies the sum even to a six missed by an eight. This is the last Lean step at 132.

The [external checks](../../preprints/erdos151-h13/checks/README.md#the-last-profile-at-132-edges) then test the placement of four marks, count losses in reverse on 27 vertices, and use 72 combinations of inequalities and 337,856 tests on seventeen vertices. These exclusions have no Lean bridge. See the [verification record](../../VERIFY-179.md#tranche-93-2026-12-28).

## Tranche 92 · PARTIAL · Lean UNVERIFIED

[Sections 698–717](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) raise the unmarked order-34 floor to 129 in source. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written. The two PDFs cover §403 and await coordinator rebuilds through §717.

### Four Lean hypotheses after tranche 92

[RamseyFloor129Limits](../MathProofs/Erdos151/RamseyFloor129Limits.lean) gives `Erdos151.bound_from_floor129` for K₄-free hosts of order at least 63 satisfying H13. It reduces [the preceding theorem](../MathProofs/Erdos151/RamseyFloor128Limits.lean) to these four tests. All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 129–130, short | [PocketContactTest 258](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Mass is twice the number of edges. Cuts at 76–79 and the special case at 80 remain, with at least eighteen contacts in the latter. Both §255 searches remain external. |
| 129–130, long | `MarkSums.Sparse129` | At least forty incidences. At 129 with forty incidences, at most six blanks and at most eighteen private vertices if there are six blanks. There are 175 and 83 combinations respectively, also after the external exclusions. |
| 131 | `MarkSums.Endpoint129 131 gain131` | Retain the 24 entries, including two excluded externally. The deletion bound holds alongside the restrictions on saturated neighborhoods. |
| 132 | `MarkSums.Endpoint129 132 only132` | Only (2,24,40). The doubles have two to twelve edges. At least two rows are good sixes. The two doubles on each such row have total degree at least two among the doubles. |

All three long tests have `Cuts76` at degree seven and `Cuts67` at degree eight. The latter uses `¬ Contains34`. In `base34` itself two eights leave 66 edges.

### Proof dependencies for the 129-edge floor

* [RamseyCuts128](../MathProofs/Erdos151/RamseyCuts128.lean) uses `Thin.seven76` and the earlier floors. The line of slope twelve forces six eights leaving 66 edges. [RamseyCover66](../MathProofs/Erdos151/RamseyCover66.lean) covers the 18- and 25-vertex families via [RamseyLocal66All](../MathProofs/Erdos151/RamseyLocal66All.lean). [RamseyJointCuts](../MathProofs/Erdos151/RamseyJointCuts.lean) adds a fourth conclusion to the 10,447 numberings of §655.
* [RamseyUnion66](../MathProofs/Erdos151/RamseyUnion66.lean) applies the order-23 Ramsey bound outside two closed neighborhoods. Even two enlarged rows with empty signatures must cover at least nine positions. This leaves one numbered table. [RamseyForced66](../MathProofs/Erdos151/RamseyForced66.lean) tests the list of maximal rows there, proves the cost exceeds 54 and derives `Thin.floor129`. [RamseyCopy66](../MathProofs/Erdos151/RamseyCopy66.lean) transfers every forced edge to get `Contains34`. With [blank cuts](../MathProofs/Erdos151/RamseyBlankCuts.lean), this excludes 39 incidences through 130.
* At 129 and forty incidences, [RamseyLoss129Rows](../MathProofs/Erdos151/RamseyLoss129Rows.lean) gives sixteen units after adjusting the neighbor losses. [RamseyLoss129](../MathProofs/Erdos151/RamseyLoss129.lean) combines a weighted bound and a blank bound to exclude seven and eight blanks. At six blanks [RamseyLoss129Support](../MathProofs/Erdos151/RamseyLoss129Support.lean) counts on the positive labels. [RamseyLoss129Gap](../MathProofs/Erdos151/RamseyLoss129Gap.lean) counts unused loss in reverse, giving the strict estimate for [RamseyLoss129Six](../MathProofs/Erdos151/RamseyLoss129Six.lean).
* At 132 [RamseyGoodSixRows](../MathProofs/Erdos151/RamseyGoodSixRows.lean) finds two sixes missed by no eight. Each of their five restored pairs requires eleven contacts. [RamseyGoodSixPrices](../MathProofs/Erdos151/RamseyGoodSixPrices.lean) compares the resulting sum with the five private groups. [RamseyGoodSixEdges](../MathProofs/Erdos151/RamseyGoodSixEdges.lean) gives the per-row lower bound and the ordered weight floor of four.

The [replay instructions](../../preprints/erdos151-h13/checks/README.md#eight-rows-at-66-edges) separate exhaustive restoration, decoding, independent signature search and the two counts at 132. The [verification record](../../VERIFY-179.md#tranche-92-2026-12-28) gives the digests and outstanding kernel checks.

## Tranche 91 · PARTIAL · Lean UNVERIFIED

[Sections 678–697](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) raise the unmarked floor to 128 in source. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written. Both PDFs cover §403 and await coordinator rebuilds through §697.

### Four Lean hypotheses after tranche 91

[RamseyFloor128Limits](../MathProofs/Erdos151/RamseyFloor128Limits.lean) gives `Erdos151.bound_from_floor128` for K₄-free hosts of order at least 63 satisfying H13. The theorem reduces [the four previous hypotheses](../MathProofs/Erdos151/RamseyJointLimits.lean) to the following ones. All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 128–130, short | [PocketContactTest 256](../MathProofs/Erdos151/RamseyPocket91Test.lean) | Mass is twice the number of edges. Cuts with 76–79 edges and the special case at 80 remain. In the latter the six pair vertices send at least 18 edges to the other fifteen outsiders of §650. Both searches of §255 remain external. |
| 128–130, long | `MarkSums.Sparse128` | 288, 186 and 85 entries, totaling 559. Sections 263–264 and 672–674 leave 554 externally. At 128 and 129 at least forty incidences are required. |
| 131 | [MarkSums.Endpoint128 131 MarkSums.gain131](../MathProofs/Erdos151/RamseyEndpoint128.lean) | 24 entries, or 22 externally. All 15 saturated profiles require a positive neighbor at each positive vertex. Five profiles additionally exclude four-mark vertices. |
| 132 | `MarkSums.Endpoint128 132 MarkSums.only132` | Only (2,24,40) remains. The eight doubles span at most twelve edges. |

### Source dependencies for the floor of 128

* [RamseyCuts127](../MathProofs/Erdos151/RamseyCuts127.lean) gives two supporting lines and forces twelve sevens leaving 75 edges and ten eights leaving 66. [RamseyFloor128](../MathProofs/Erdos151/RamseyFloor128.lean) reduces the contradiction to the covering predicate at order 26.
* [RamseyLocalNumbering](../MathProofs/Erdos151/RamseyLocalNumbering.lean) and [RamseyJointCuts](../MathProofs/Erdos151/RamseyJointCuts.lean) add one conclusion each to the 20- and 19-vertex numberings. [RamseyCover74](../MathProofs/Erdos151/RamseyCover74.lean) and [RamseyCover65](../MathProofs/Erdos151/RamseyCover65.lean) project the original conclusions. The new data use the earlier raw masks before those conclusions are bundled, keeping imports acyclic.
* [RamseyTwoMasks](../MathProofs/Erdos151/RamseyTwoMasks.lean) partitions the search at the first two masks. [RamseyLocal75All](../MathProofs/Erdos151/RamseyLocal75All.lean) collects the eight generated branches. [RamseyCover75](../MathProofs/Erdos151/RamseyCover75.lean) proves `window75` in source and supplies `Thin.seven76` and `Thin.floor128` to the tests.
* [RamseyEnd132Twelve](../MathProofs/Erdos151/RamseyEnd132Twelve.lean) counts ordered disjoint pairs and two-step walks. [RamseyEnd132Sides](../MathProofs/Erdos151/RamseyEnd132Sides.lean) counts the possible crossings at a triple. [RamseyBlank39](../MathProofs/Erdos151/RamseyBlank39.lean) and [RamseyBlankCuts](../MathProofs/Erdos151/RamseyBlankCuts.lean) use both weight bounds to give `Price39` and exclude 39 incidences through 129 edges.
* At 132 edges [RamseyEnd132](../MathProofs/Erdos151/RamseyEnd132.lean) uses the triple's degree. For the short group follow [row floors](../MathProofs/Erdos151/RamseyEnd132Rows.lean), [private contacts](../MathProofs/Erdos151/RamseyEnd132Prices.lean) and [the count of partners](../MathProofs/Erdos151/RamseyEnd132Short.lean). [RamseySaturatedNeighbors](../MathProofs/Erdos151/RamseySaturatedNeighbors.lean) treats 131 edges.
* For the short test follow [singleton owners](../MathProofs/Erdos151/RamseyPocket91Owners.lean), [forced edges](../MathProofs/Erdos151/RamseyPocket91Edges.lean), [the five leaves](../MathProofs/Erdos151/RamseyPocket91Star.lean) and [the last owner](../MathProofs/Erdos151/RamseyPocket91Last.lean). See [replay instructions](../../preprints/erdos151-h13/checks/README.md#seven-rows-at-75-edges) and [pending verification](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-91).

## Tranche 90 · PARTIAL · Lean UNVERIFIED

[Sections 654–677](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) reduce the sparse long test from 947 to 780 entries in source. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written. Both PDFs await coordinator rebuilds.

### Four Lean hypotheses after tranche 90

[RamseyJointLimits](../MathProofs/Erdos151/RamseyJointLimits.lean) states `Erdos151.bound_from_joint_limits` for K₄-free hosts of order at least 63 satisfying H13. Each new hypothesis implies its counterpart in [RamseyFloor127Limits](../MathProofs/Erdos151/RamseyFloor127Limits.lean). All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 127–130, short | [PocketSumTest](../MathProofs/Erdos151/RamseyPocketSum.lean) | Cuts with 76–79 edges or the special case at 80. Both searches of §255 remain external. |
| 127–130, long | `MarkSums.SparseJoint` | 780 entries, or 771 with §§263–264 and 672–674. At 127 edges only 217 remain. |
| 131 | [MarkSums.EndpointGainTest 131 MarkSums.gain131](../MathProofs/Erdos151/RamseyEndpointGainTests.lean) | 24 entries, or 22 with §§672–674. The six entries removed in source include both previous external exclusions. |
| 132 | `MarkSums.EndpointGainTest 132 MarkSums.deep132` | Three entries in source. Only (2,24,40) remains externally. |

### Source dependencies for the two cuts

* [RamseyJointCuts](../MathProofs/Erdos151/RamseyJointCuts.lean) pairs a five-row continuation with a forced-entry inequality on seven maximal rows. [RamseyLocal65All](../MathProofs/Erdos151/RamseyLocal65All.lean) imports the generated families. [RamseyCover65](../MathProofs/Erdos151/RamseyCover65.lean) provides the two covering lines, the continuation and the exclusion of a seven leaving 39 edges through 85 edges at order 27.
* [RamseyFloor84](../MathProofs/Erdos151/RamseyFloor84.lean) proves in source `Thin.cut25_at_seven` for an extendible 25-set and `Thin.floor84` for every 27-set of cap seven. [RamseyCut65Budget](../MathProofs/Erdos151/RamseyCut65Budget.lean) and [RamseyBudget127Rows](../MathProofs/Erdos151/RamseyBudget127Rows.lean) give the degree and neighbor loss bounds. [RamseyThree127](../MathProofs/Erdos151/RamseyThree127.lean) rules out both low cuts and bounds the number of sixes and triples by three.
* [RamseyEndpointGain](../MathProofs/Erdos151/RamseyEndpointGain.lean) handles the order of deletion. [RamseyEndpointGainLimits](../MathProofs/Erdos151/RamseyEndpointGainLimits.lean) sums the pair floors and [RamseyRowBonus](../MathProofs/Erdos151/RamseyRowBonus.lean) bounds the net bonuses. Combine [the mixed product](../MathProofs/Erdos151/RamseyBudget127Price.lean) and [the spare weight at a six](../MathProofs/Erdos151/RamseySpareSix.lean) for §§664–669.
* At 39 incidences use [twelve bonuses](../MathProofs/Erdos151/RamseyEndpointGainTwelve.lean), [seven doubles](../MathProofs/Erdos151/RamseyEndpointGainSeven.lean) and [nine doubles](../MathProofs/Erdos151/RamseyEndpointGainNine.lean). The separate [private-row search](../../preprints/erdos151-h13/checks/endpoint_gain_three.py) supplies no Lean premises.
* [RamseyPocketSumGaps](../MathProofs/Erdos151/RamseyPocketSumGaps.lean) counts the pocket terms. [RamseyPocketSumOrder](../MathProofs/Erdos151/RamseyPocketSumOrder.lean) orders the gaps and checks both lists. See [replay instructions](../../preprints/erdos151-h13/checks/README.md#two-uses-of-the-19-vertex-family) and [pending verification](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-90).

## Tranche 89 · PARTIAL · Lean UNVERIFIED

[Sections 642–653](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) raise the 34-vertex floor to 127 in source. All 313 entries at 126 edges in §641 disappear. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written. Both PDFs await coordinator rebuilds.

### Four Lean hypotheses after tranche 89

[RamseyFloor127Limits](../MathProofs/Erdos151/RamseyFloor127Limits.lean) states `Erdos151.bound_from_floor127` for K₄-free hosts of order at least 63 satisfying H13. All four tests and general Erdős #151 remain open. The table gives the scope of the necessary conditions. External counts use §§263–264 on the sparse interval and §§192–195 at 131 edges.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 127–130, short | `PocketTest127` | Both searches of §255 remain external. The cut has 75–79 edges or the special 80-edge shape. |
| 127–130, long | `MarkSums.SparseFrom127` | 947 scalar combinations in source, 942 with external exclusions. Every seven leaves at least 75 edges. |
| 131 | `MarkSums.EndpointDegrees 131 MarkSums.reach131` | 30 entries, or 28 externally. Retain `Full39Shape` and impose `DegreeBudget`. |
| 132 | `MarkSums.EndpointDegrees 132 MarkSums.deep132` | Three entries. All have zero degree slack. |

### From two exceptional sevens to the new floor

* [RamseyTwoCuts74](../MathProofs/Erdos151/RamseyTwoCuts74.lean) proves `Thin.line74` and `Thin.two_cuts74`. With d the degree and c the edges left, only (7,74) gives negative surplus over 10d + 178. At 126 edges the aggregate shortfall is four.
* [RamseyLocalNumbering](../MathProofs/Erdos151/RamseyLocalNumbering.lean) uses [RamseyPackedCuts](../MathProofs/Erdos151/RamseyPackedCuts.lean) with a list of targets local to each interval. A `Good P` target supplies its property P. [RamseyLocalCover](../MathProofs/Erdos151/RamseyLocalCover.lean) transports it through a layout and one restoration. The choice of local indices and the enumeration of tables require no uniqueness assumption.
* [RamseyLocal74All](../MathProofs/Erdos151/RamseyLocal74All.lean) imports the generated checks. At order 20 the targets carry the next five-row search with budget 23. At order 26 they carry `spokeCheck 7 6`. [RamseyCover74](../MathProofs/Erdos151/RamseyCover74.lean) supplies `window46` and `window74` using the lines 7d + 60 and 6d + 114. See the [replay and decoder](../../preprints/erdos151-h13/checks/README.md#six-rows-at-74-edges).
* [RamseyFloor127](../MathProofs/Erdos151/RamseyFloor127.lean) uses [RamseySpokeBound](../MathProofs/Erdos151/RamseySpokeBound.lean) to prove `Thin.cut26_at_six`. A 26-vertex cut with at least six deleted neighbors has mass at least 150. The resulting `Thin.bound127` has no hypotheses on the marks. For a triangle-free 34-set with cap eight it gives mass at least 254.
* [RamseyPocketFifteen](../MathProofs/Erdos151/RamseyPocketFifteen.lean) counts at least 23 edges between the seven and the other fifteen outsiders in the special cut. [RamseyPocket127](../MathProofs/Erdos151/RamseyPocket127.lean) assigns at least seventeen of these to the six pair vertices and reduces `GapPocketTest` to `PocketTest127`.
* [RamseyEndpointDegrees](../MathProofs/Erdos151/RamseyEndpointDegrees.lean) gives the total slack 306 − 2e − s − t, with pointwise saturation when the total vanishes. The final reduction keeps the previous long-test filters including the fifteen-neighbor bound. It supplies the earlier conditional theorem with both endpoint reductions, the short reduction and `SparseFrom127.reduce`.

## Tranche 88 · PARTIAL · Lean UNVERIFIED

[Sections 632–641](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) remove the last fifteen combinations at 126 edges and excess five. The last kernel-checked unconditional K₄-free range at H(n) = 13 starts at 65. The order-free proof and two-small-vertex extension remain written. Both PDFs await coordinator rebuilds.

### Four Lean hypotheses after tranche 88

[RamseyLeafFiveLimits](../MathProofs/Erdos151/RamseyLeafFiveLimits.lean) states `Erdos151.bound_from_leaf_five_limits` for K₄-free hosts of order at least 63 satisfying H13. All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterLeafFive` | 1,260 scalar combinations in source, 1,254 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### Three independent sixes and the bound at 126 edges

* [RamseyLeafOverlap](../MathProofs/Erdos151/RamseyLeafOverlap.lean) applies §566 after deleting a pair of sixes with two common neighbors. A third independent six retains at least five neighbors. [RamseyLeafFifteen](../MathProofs/Erdos151/RamseyLeafFifteen.lean) gives at least fifteen distinct neighbors for every independent three of sixes, without using the labels or the edge count.
* [RamseyLeafClasses](../MathProofs/Erdos151/RamseyLeafClasses.lean) counts contacts by degree. [RamseyLeafReach](../MathProofs/Erdos151/RamseyLeafReach.lean) bounds repeated contacts with sevens. For an [edge missed by two independent triples](../MathProofs/Erdos151/RamseyLeafEdge.lean), the sum of the two endpoint degrees among sixes is at least four. [RamseyLeafSplit](../MathProofs/Erdos151/RamseyLeafSplit.lean) excludes the paths of orders three and two.
* [RamseyLeafPath](../MathProofs/Erdos151/RamseyLeafPath.lean) and [RamseyLeafChain](../MathProofs/Erdos151/RamseyLeafChain.lean) give an oriented path x,b,c,y and the isolated triple z. [RamseyLeafSix](../MathProofs/Erdos151/RamseyLeafSix.lean) forces an extra six. [RamseyLeafDegrees](../MathProofs/Erdos151/RamseyLeafDegrees.lean) compares three unions of sevens and gives degrees 1,3,2,2,1 among the sixes, in the order x,b,c,y,z.
* [RamseyLeafSevens](../MathProofs/Erdos151/RamseyLeafSevens.lean) separates the four sevens at x from the two at c. Both sevens at c see z and hence no seven. [RamseyLeafSevenMarks](../MathProofs/Erdos151/RamseyLeafSevenMarks.lean) combines these six vertices with b to contradict the three-mark bound of §35.
* `MarkSums.no_five126` excludes s + 2t + p = 73. The new long test retains the earlier conditions, adds s + 2t + p ≤ 72 at 126 edges and keeps the fifteen-neighbor bound throughout. `SparseAfterLeafFive.reduce` recovers `SparseAfterOpposite`. The [independent replay](../../preprints/erdos151-h13/checks/leaf_five.py) compares multisets of neighborhoods and checks the exact scalar differences.

## Tranche 87 · PARTIAL · Lean UNVERIFIED

[Sections 618–631](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) remove six more scalar combinations from the 126-edge long test. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written. Both PDFs await coordinator rebuilds.

### Four Lean hypotheses after tranche 87

[RamseyOppositeLimits](../MathProofs/Erdos151/RamseyOppositeLimits.lean) states `Erdos151.bound_from_opposite_limits` for K₄-free hosts of order at least 63 satisfying H13. All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterOpposite` | 1,275 scalar combinations in source, 1,269 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### The two tree shapes at 126 edges and excess five

* [RamseyOppositePairs](../MathProofs/Erdos151/RamseyOppositePairs.lean) counts blanks meeting both sides against missing opposite pairs. [RamseyOppositePlaces](../MathProofs/Erdos151/RamseyOppositePlaces.lean) bounds the internal degree sum of a block of order four or five by four plus the number of crossing labels. This excludes [one block](../MathProofs/Erdos151/RamseyOppositeFive.lean) and a [separate square](../MathProofs/Erdos151/RamseyOppositeSquare.lean). [RamseyOppositeShape](../MathProofs/Erdos151/RamseyOppositeShape.lean) gives three edges, two blocks and a triple contact for every double.
* [RamseyOppositeIndependent](../MathProofs/Erdos151/RamseyOppositeIndependent.lean) rules out an independent four of triples. The [copies](../MathProofs/Erdos151/RamseyOppositeCopies.lean) and [repeat count](../MathProofs/Erdos151/RamseyOppositeRepeats.lean) limit each repeated label to one common double. [RamseyOppositeSingles](../MathProofs/Erdos151/RamseyOppositeSingles.lean) bounds independent sets of doubles with one triple neighbor by two.
* For the paths of orders three and two, [RamseyOppositeSixth](../MathProofs/Erdos151/RamseyOppositeSixth.lean) and [RamseyOppositeDistinct](../MathProofs/Erdos151/RamseyOppositeDistinct.lean) account for the sixth six when present. [RamseyOppositeCount](../MathProofs/Erdos151/RamseyOppositeCount.lean) bounds the doubles by four plus the number fitting both partitions. [RamseyOppositeUnion](../MathProofs/Erdos151/RamseyOppositeUnion.lean) charges any set outside two rows. At six blanks the [endpoint count](../MathProofs/Erdos151/RamseyOppositeEndpoint.lean) forces two doubles in the [opposite cell](../MathProofs/Erdos151/RamseyOppositeTransfer.lean) whenever one cell holds four entries.
* With an [isolated triple](../MathProofs/Erdos151/RamseyOppositeIsolated.lean), at most two doubles cross the larger partition. At s ≥ 42 their [labels cover three marks](../MathProofs/Erdos151/RamseyOppositeCrossing.lean). [RamseyOppositeContacts](../MathProofs/Erdos151/RamseyOppositeContacts.lean) gives the same bound on doubles as for the two smaller paths.
* [RamseyOppositeLimits](../MathProofs/Erdos151/RamseyOppositeLimits.lean) reduces `SparseAfterWalks` to the new hypothesis. For s + 2t + p = 73 at 126 edges it gives s ≤ 43 from six blanks and t + s ≤ 49 from seven. The [replay](../../preprints/erdos151-h13/checks/opposite_limits.py) finds six removals and leaves fifteen combinations in that case.

## Tranche 86 · PARTIAL · Lean UNVERIFIED

[Sections 602–617](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) remove 64 scalar combinations from the 126-edge long test. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written. Both PDFs await coordinator rebuilds.

### Four Lean hypotheses after tranche 86

[RamseyWalkLimits](../MathProofs/Erdos151/RamseyWalkLimits.lean) states `Erdos151.bound_from_walk_limits` for K₄-free hosts of order at least 63 satisfying H13. All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterWalks` | 1,281 scalar combinations in source, 1,275 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### From a tight deletion to bounds on five or six triples

* [RamseyWalkDeficit](../MathProofs/Erdos151/RamseyWalkDeficit.lean) counts walks from a six whose closed deletion leaves 83 edges. Each walk is weighted by eight minus the degree at its last vertex. [RamseyWalkFive](../MathProofs/Erdos151/RamseyWalkFive.lean) excludes such a root at 126 edges with at least five vertices of degree at most six. Two different middle vertices would violate §595. [RamseyWalkBalance](../MathProofs/Erdos151/RamseyWalkBalance.lean) gives the equality case with six sixes and eight sevens.
* [RamseyWalkMass](../MathProofs/Erdos151/RamseyWalkMass.lean) and [RamseyWalkCeiling](../MathProofs/Erdos151/RamseyWalkCeiling.lean) bound the induced edge count on six sixes between six and seven. At most two sevens can miss this set. [RamseyWalkPartition](../MathProofs/Erdos151/RamseyWalkPartition.lean) forces one partition at excess six and bounds s by 40. The private count at equality excludes all 37 remaining entries.
* [RamseyWalkWeights](../MathProofs/Erdos151/RamseyWalkWeights.lean) uses the deficit on neighbors of four-mark vertices to show that excess never exceeds the number of low vertices at 126 edges. With five triples the remaining ten units of loss may include a sixth six. [RamseyWalkBudget](../MathProofs/Erdos151/RamseyWalkBudget.lean) bounds their weighted degree sum. [RamseyWalkMisses](../MathProofs/Erdos151/RamseyWalkMisses.lean) counts doubles missing the triples.
* [RamseyWalkBlocks](../MathProofs/Erdos151/RamseyWalkBlocks.lean) gives at most two complementary blocks. With a missed double and two blocks, [RamseyWalkSquare](../MathProofs/Erdos151/RamseyWalkSquare.lean) controls the weight outside the partition of a square. [RamseyWalkFortyFour](../MathProofs/Erdos151/RamseyWalkFortyFour.lean) gives s ≤ 44 at excess five, removing another 27 entries.
* [RamseyWalkLimits](../MathProofs/Erdos151/RamseyWalkLimits.lean) reduces `SparseAfterRare` to the new hypothesis. The [replay](../../preprints/erdos151-h13/checks/walk_limits.py) compares each parameter set with §601. The graph restrictions remain in the hypothesis even where the parameter sets agree.

## Tranche 85 · PARTIAL · Lean UNVERIFIED

[Sections 590–601](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) give an excess bound of six across the sparse long test. At 127, 128 and 129 edges the counts fall by eight, seven and three. The last kernel-checked unconditional K₄-free result at H(n) = 13 starts at order 65. The order-free proof and two-small-vertex extension remain written. Both PDFs cover §403 and await coordinator rebuilds.

### Four Lean hypotheses after tranche 85

[RamseyRareLimits](../MathProofs/Erdos151/RamseyRareLimits.lean) states `Erdos151.bound_from_rare_limits` for K₄-free hosts of order at least 63 satisfying H13. All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterRare` | 1,345 combinations in source, 1,339 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### From rows of a cut to a unique walk

1. [ForceRows](../MathProofs/Erdos151/RamseyForceRows.lean) tests independent sets attaining equality in the bound on misses. [ForcePoint](../MathProofs/Erdos151/RamseyForcePoint.lean) proves that any singleton intersection with such a set must lie in the original row. [ForceBudget](../MathProofs/Erdos151/RamseyForceBudget.lean) sums the distinct entries with row multiplicities. `Forced.exclude` transfers a catalogue certificate to the graph.
2. [ForcedScreen](../MathProofs/Erdos151/RamseyForcedScreen.lean) deals with a row meeting every independent six. [ForcedRanges](../MathProofs/Erdos151/RamseyForcedRanges.lean) joins intervals through successive choices. [Forced83](../MathProofs/Erdos151/RamseyForced83.lean) supplies `PackedCuts.forced83_19_38` for the 417 graphs covered by `covered19_38`.
3. [Tight83](../MathProofs/Erdos151/RamseyTight83.lean) raises the degree-seven deletion floor to 39 in a triangle-free graph on 27 vertices with 83 edges and independence cap seven. The sum of 2c + 2d² − 12d − 92 is six. Thus `Thin.rare83` excludes degree four and allows at most one degree five. [Rare83](../MathProofs/Erdos151/RamseyRare83.lean) proves `Thin.unique_walk83` at a tight degree-six vertex of the 34-vertex residual. At most one walk of length two can end at another vertex of degree six.
4. [RareSevenFork](../MathProofs/Erdos151/RamseyRareSevenFork.lean) rules out the path and two isolated edges. When a positive vertex misses the triples, [RareSevenPath](../MathProofs/Erdos151/RamseyRareSevenPath.lean) gives a block on three vertices even with at most one double. [RareSevenMiss](../MathProofs/Erdos151/RamseyRareSevenMiss.lean) uses the two leaves to contradict uniqueness, by two different destinations at a missed triple or two middle vertices at a tight leaf with a missed double.
5. [RareSeven](../MathProofs/Erdos151/RamseyRareSeven.lean) rules out excess seven from 127 edges on. `MarkSums.sparse_six` combines this with `rounded126`, `no_seven126`, `quad_charge`, `not_extreme` and `no_eight127`. The resulting bound s + 2t + p ≤ 74 needs a passing layer at 126–130 edges and at least 39 incidences. `SparseAfterRare.reduce` also supplies the two degree conditions after each tight deletion.

See the [three new replays](../../preprints/erdos151-h13/checks/README.md#forced-entries-at-83-edges) and the [pending coordinator audit](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-85).

## Tranche 84 · PARTIAL · Lean UNVERIFIED

[Sections 574–589](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) exclude thirteen combinations at excess seven. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs still cover §403 and await coordinator rebuilds.

### Four Lean hypotheses after tranche 84

[RamseyCutLimits](../MathProofs/Erdos151/RamseyCutLimits.lean) states `Erdos151.bound_from_cut_limits` for K₄-free hosts of order at least 63 satisfying H13. All four formal tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterCuts` | 1,363 combinations in source, 1,357 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### From a degree-four vertex to the long test

1. [GrowBudget](../MathProofs/Erdos151/RamseyGrowBudget.lean) transfers 490 exclusions using maximal rows. [Cut83](../MathProofs/Erdos151/RamseyCut83.lean) adds 66 maximal-row checks and nine searches with all rows. [BudgetPair](../MathProofs/Erdos151/RamseyBudgetPair.lean) subdivides 91 expensive intervals by the second row. [Order83](../MathProofs/Erdos151/RamseyOrder83.lean) combines these with the earlier NoSix exclusion. At 83 edges a degree-four vertex and its neighbors spend the entire allowance of fourteen above the deletion line. The theorem `Thin.low83` is independent of the layer.
2. [CutMissTriple](../MathProofs/Erdos151/RamseyCutMissTriple.lean) transfers this to three pairwise nonadjacent degree-six vertices. [CutFork](../MathProofs/Erdos151/RamseyCutFork.lean) then forces every payer to meet a leaf. By [CutForkLimit](../MathProofs/Erdos151/RamseyCutForkLimit.lean) two doubles would have to meet the same two isolated ends. The deletion at either end rules this out. This gives `cut_dense` via `dense_fork`.
3. At 127 edges assume at least forty incidences and two or more doubles. A [missed double](../MathProofs/Erdos151/RamseyCutMissDouble.lean) forces a [shared two-unit payment](../MathProofs/Erdos151/RamseyCutDoubleLeaves.lean) and a [second square](../MathProofs/Erdos151/RamseyCutDoubleSquare.lean). The [two squares](../MathProofs/Erdos151/RamseyCutSquares.lean) require 28 exterior neighbors in 26 places. A missed triple with at least three doubles forces both leaves to use the same double, contradicting the cut at a leaf.
4. With exactly two doubles a [missed triple](../MathProofs/Erdos151/RamseyCutMissTripleCap.lean) shares at most one neighbor with every other triple. Otherwise a [block of at most five](../MathProofs/Erdos151/RamseyCutSmallBlock.lean) forces a [square disjoint from three closed neighborhoods](../MathProofs/Erdos151/RamseyCutMissTripleSquare.lean), requiring 35 vertices. The [two paths](../MathProofs/Erdos151/RamseyCutMissTriplePaths.lean) use [both doubles](../MathProofs/Erdos151/RamseyCutMissTriplePayer.lean). They repeat the same pair of marks. The [shared rows](../MathProofs/Erdos151/RamseyCutMissTripleRows.lean) force [at least 45 incidences](../MathProofs/Erdos151/RamseyCutMissTripleLayer.lean) after restoring four marks. The [private bound](../MathProofs/Erdos151/RamseyCutMissTripleTwo.lean) permits only 44.
5. `cut_seven` combines `cut127` and `cut_dense`. At excess seven, t + p ≤ 25 would force s ≥ 42 and e ≤ 128. Thus the conclusion t + p ≥ 26 holds from 127 edges on without a separate lower bound on s. `SparseAfterCuts.reduce` supplies the new test with the previous conditions, the new scalar bound and the degree restriction for every degree-six deletion leaving 83 edges. The [previous theorem](../MathProofs/Erdos151/RamseyLeafExclusion.lean) then gives the conditional result.

See the [replays](../../preprints/erdos151-h13/checks/README.md#deletions-at-83-edges) and the pending [coordinator audit](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-84).

## Tranche 83 · PARTIAL · Lean UNVERIFIED

[Sections 564–573](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) exclude (6,17,46) at 127 edges. This removes the last four-double case at excess seven there. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs still cover §403. Coordinator builds through §573 are pending.

### Four Lean hypotheses after tranche 83

[RamseyLeafExclusion](../MathProofs/Erdos151/RamseyLeafExclusion.lean) states `Erdos151.bound_from_leaf_exclusion` for K₄-free hosts of order at least 63 satisfying H13. All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseWithoutLeaves` | 1,376 combinations in source, 1,370 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### Removing the last four-double case

1. [MissedClasses](../MathProofs/Erdos151/RamseyMissedClasses.lean) counts four triple entries in each of two rows on the leaf side. [MissedGroups](../MathProofs/Erdos151/RamseyMissedGroups.lean) proves the private counts of §386. The contradiction uses the two leaves directly. [LeafDoubles](../MathProofs/Erdos151/RamseyLeafDoubles.lean) counts the center and one common double. [LeafReduction](../MathProofs/Erdos151/RamseyLeafReduction.lean) puts the missed double at degree four in the 22 remaining vertices.
2. [LeafRows](../MathProofs/Erdos151/RamseyLeafRows.lean) records four independent sets indexed by the exclusive neighbors of one leaf. Each independent six misses at most one set. At most one set contains the missed double. [LeafBound](../MathProofs/Erdos151/RamseyLeafBound.lean) applies the obstruction to every qualifying degree-six pair. Any vertex retaining degree four has ambient degree eight and two contacts on each side.
3. [LeafCore](../MathProofs/Erdos151/RamseyLeafCore.lean) collects the five classifications at order 17. [LeafBudget](../MathProofs/Erdos151/RamseyLeafBudget.lean) covers all extensions at once using the sum of the four row lengths. [LeafCoverage](../MathProofs/Erdos151/RamseyLeafCoverage.lean) combines the seven extensions with the [six layouts](../MathProofs/Erdos151/RamseyLeafRowsData.lean).
4. [LeafRowsCheck](../MathProofs/Erdos151/RamseyLeafRowsCheck.lean) preserves membership of the distinguished vertex when enlarging rows. [LeafRowsLayouts](../MathProofs/Erdos151/RamseyLeafRowsLayouts.lean) tests all possible positions of that vertex. The proof of `TripleBlocks.no_leaf_rows` supplies the finite premise of [SparseWithoutLeaves.reduce](../MathProofs/Erdos151/RamseyLeafLimits.lean).
5. [TwinCut](../MathProofs/Erdos151/RamseyTwinCut.lean) and [TwinSupport](../MathProofs/Erdos151/RamseyTwinSupport.lean) require at least nine edges and independence cap four on the eight exclusive neighbors for the [square](../MathProofs/Erdos151/RamseyTwinSquare.lean) and the [two-double fork](../MathProofs/Erdos151/RamseyTwinFork.lean). The latter still constrains four combinations at 128 edges.

The [three new Python checks](../../preprints/erdos151-h13/checks/README.md#four-rows-on-22-vertices) passed. A fresh [coordinator audit](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-83) is required, including the computational proofs and their private dependencies.

## Tranche 82 · PARTIAL · Lean UNVERIFIED

[Sections 554–563](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) exclude (7,13,47) and (8,12,46) at 126 edges. With §551 this excludes tight excess six at that edge count. Both PDFs still cover §403 and await coordinator rebuilds. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written.

### Four Lean hypotheses after tranche 82

[RamseySixTightLimits](../MathProofs/Erdos151/RamseySixTightLimits.lean) states `Erdos151.bound_from_six_tight_limits` for K₄-free hosts of order at least 63 satisfying H13. The [independent replay](../../preprints/erdos151-h13/checks/README.md#the-last-two-tight-cases-at-126-edges) passed. The [coordinator audit](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-82) remains pending. All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterSixTight` | 1,377 combinations in source, 1,371 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### The six-triple profile at 46 and 47 incidences

1. The [earlier reduction](../MathProofs/Erdos151/RamseyHighSixLimits.lean) gives the six-triple profile and s ≠ 48 for m = 252, s + t = 54, s + 2t + p = 74. Here m is the residual degree sum. With t ≤ 8 and six rows of length at most eight, [Shared](../MathProofs/Erdos151/RamseySixShared.lean) gives `HighSix.Tight` and the restoration bound on five common entries. [Sizes](../MathProofs/Erdos151/RamseySixSizes.lean) bounds the numbers of triples and fitting doubles on each side.
2. If two blocks cover the triples, [Cells](../MathProofs/Erdos151/RamseySixCells.lean) bounds their common fits at 46 incidences. [Diagonal](../MathProofs/Erdos151/RamseySixDiagonal.lean) finds doubles joining the two cells of size two. [Overlap](../MathProofs/Erdos151/RamseySixOverlap.lean) handles 47 incidences and bounds the total fits by nine. [FullCells](../MathProofs/Erdos151/RamseySixFullCells.lean) identifies the rows attaining their bounds after one double is removed.
3. For blocks of size at most three, [SmallPools](../MathProofs/Erdos151/RamseySixSmallPools.lean) excludes an isolated edge alongside an isolated triple. [SmallMarks](../MathProofs/Erdos151/RamseySixSmallMarks.lean) and [SmallMatching](../MathProofs/Erdos151/RamseySixSmallMatching.lean) bound nine required contacts by eight. [SmallSplit](../MathProofs/Erdos151/RamseySixSmallSplit.lean) leaves two blocks of size three, requiring ten fits.
4. For a single block, [SingleMass](../MathProofs/Erdos151/RamseySixSingleMass.lean) forces at least seven edges on the triples. [SingleKept](../MathProofs/Erdos151/RamseySixSingleKept.lean) counts the nontriples that miss every copy of a side. [Single](../MathProofs/Erdos151/RamseySixSingle.lean) rules out both splits.
5. A block of four and an outside edge need ten fits. With no outside edge [SmallStar](../MathProofs/Erdos151/RamseySixSmallStar.lean) rules out 3 + 1. For 2 + 2, [ApartEndsPool](../MathProofs/Erdos151/RamseySixApartEndsPool.lean) places three doubles on one side. [ApartEndsRow](../MathProofs/Erdos151/RamseySixApartEndsRow.lean) forces a short row sharing five entries and [ApartEnds](../MathProofs/Erdos151/RamseySixApartEnds.lean) concludes.
6. For five triples in one block [LonePool](../MathProofs/Erdos151/RamseySixLonePool.lean) forces equality in the nine-fit bound. [Lone](../MathProofs/Erdos151/RamseySixLone.lean) gives a double needing two double neighbors with only one available. [Tight](../MathProofs/Erdos151/RamseySixTight.lean) combines all cases in `HighSix.Tight.impossible`.

## Tranche 81 · PARTIAL · Lean UNVERIFIED

[Sections 540–553](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) exclude (6,14,48) at 126 edges. Both PDFs still cover §403 and await coordinator rebuilds. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written.

### Four Lean hypotheses after tranche 81

[RamseyHighSixLimits](../MathProofs/Erdos151/RamseyHighSixLimits.lean) states `Erdos151.bound_from_high_six_limits` for K₄-free hosts of order at least 63 satisfying H13. The [independent check](../../preprints/erdos151-h13/checks/README.md#six-triples-at-126-edges) passed. The [bakkie audit](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-81) is pending. All four tests and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterHighSix` | 1,379 combinations in source, 1,373 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### The six-triple proof

1. At 126 edges with s + t = 54 and s + 2t + p = 74, [Profile](../MathProofs/Erdos151/RamseyHighSixProfile.lean) fixes the positive vertices and gives neighbor demands. [Mass](../MathProofs/Erdos151/RamseyHighSixMass.lean) gives 22 + N ≤ 4M for the internal degree sums M on triples and N on doubles. This profile still applies at (7,13,47) and (8,12,46).
2. At s = 48, [Rows](../MathProofs/Erdos151/RamseyHighSixRows.lean) forces two labels outside any two partitions. [Classes](../MathProofs/Erdos151/RamseyHighSixClasses.lean) and [Sides](../MathProofs/Erdos151/RamseyHighSixSides.lean) bound the doubles opposite repeated triples. [Cross](../MathProofs/Erdos151/RamseyHighSixCross.lean) and [OneBlock](../MathProofs/Erdos151/RamseyHighSixOneBlock.lean) rule out six triples in a single block.
3. With blocks of size at most three, [SmallBlocks](../MathProofs/Erdos151/RamseyHighSixSmallBlocks.lean) gives M ≤ 6 and [Matching](../MathProofs/Erdos151/RamseyHighSixMatching.lean) forces three edges with distinct labels. [DoubleSplit](../MathProofs/Erdos151/RamseyHighSixDoubleSplit.lean) places each double on one side of a partition into two and four marks. [Slots](../MathProofs/Erdos151/RamseyHighSixSlots.lean) gives the contradiction 39 ≤ 38.
4. [Remainder](../MathProofs/Erdos151/RamseyHighSixRemainder.lean) bounds the needs of the two triples outside a block of size four. [Isolated](../MathProofs/Erdos151/RamseyHighSixIsolated.lean) rules out nonadjacency. [Cells](../MathProofs/Erdos151/RamseyHighSixCells.lean) and [Edge](../MathProofs/Erdos151/RamseyHighSixEdge.lean) rule out adjacency. The [reduction](../MathProofs/Erdos151/RamseyHighSixLimits.lean) combines these facts in `HighSix.Full.impossible` and strengthens `sevenRoomLimits`.

## Tranche 80 · PARTIAL · Lean UNVERIFIED

[Sections 530–539](../../preprints/erdos151-h13/paper.md) and the [supplement](../../preprints/erdos151-h13/active-transfers.tex) exclude (7,18,43) at 128 edges and give exact deletion counts at excess seven. Both PDFs cover §403 and await coordinator rebuilds. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written.

### Four Lean hypotheses after tranche 80

[RamseySevenRoomLimits](../MathProofs/Erdos151/RamseySevenRoomLimits.lean) states `Erdos151.bound_from_seven_room_limits` for K₄-free hosts of order at least 63 satisfying H13. All four tests and general Erdős #151 remain open. The [finite check](../../preprints/erdos151-h13/checks/README.md#seven-blanks-at-128-edges) passed. The [coordinator audit](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-80) is pending.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterSevenRoom` | 1,380 combinations in source, 1,374 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### From the fork to the private groups

1. [SevenCutMass](../MathProofs/Erdos151/RamseySevenCutMass.lean) expresses the edge count after deleting a closed neighborhood in terms of degree, triple neighbors and spare units. [SevenCuts](../MathProofs/Erdos151/RamseySevenCuts.lean) gives degree six at every triple and records both possibilities from §§530–531. The restriction applies to 18, 11 and three remaining combinations at 127, 128 and 129 edges.
2. [SevenRoomFork](../MathProofs/Erdos151/RamseySevenRoomFork.lean) orients the two doubles and bounds each blank's number of blank or private neighbors by seven. [SevenRoomUnion](../MathProofs/Erdos151/RamseySevenRoomUnion.lean) finds four entries shared by the two rows on one double. Restoring the other marks excludes a union of size ten or less.
3. [SevenRoom](../MathProofs/Erdos151/RamseySevenRoom.lean) counts private neighbors at a leaf. [SevenRoomCost](../MathProofs/Erdos151/RamseySevenRoomCost.lean) bounds the excess over the five group costs after reserving a full group. [SevenRoomDense](../MathProofs/Erdos151/RamseySevenRoomDense.lean) excludes eight or more edges among the blanks by finding an independent pair with repeated contacts.
4. [SevenRoomSparse](../MathProofs/Erdos151/RamseySevenRoomSparse.lean) forces six blank edges and seven places used at every blank. [SevenRoomDouble](../MathProofs/Erdos151/RamseySevenRoomDouble.lean) bounds the number of private vertices on the two marks by six. This contradicts the union bound in `SevenRoom.impossible`. The [reduction](../MathProofs/Erdos151/RamseySevenRoomLimits.lean) retains `fullSideLimits` and adds both new conclusions.

## Tranche 79 · PARTIAL · Lean UNVERIFIED

[Sections 520–529](../../preprints/erdos151-h13/paper.md) and the [supplement](../../preprints/erdos151-h13/active-transfers.tex) exclude the last three sparse combinations with five blanks and 23 private vertices. Both PDFs cover §403 and await coordinator rebuilds. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and the two-small-vertex extension remain written.

### Four Lean hypotheses after tranche 79

[RamseyFullSideLimits](../MathProofs/Erdos151/RamseyFullSideLimits.lean) states `Erdos151.bound_from_full_side_limits` for K₄-free hosts of order at least 63 satisfying H13. All four tests and general Erdős #151 remain open. The [finite checks](../../preprints/erdos151-h13/checks/README.md#three-full-groups-at-five-blanks) passed. The [coordinator audit](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-79) is pending.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterFullSide` | 1,381 combinations in source, 1,375 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### How the five-blank bound enters the test

1. [Frame](../MathProofs/Erdos151/RamseyFullSideFrame.lean) numbers the blanks along two disjoint edges and an isolated vertex. [Masks](../MathProofs/Erdos151/RamseyFullSideMasks.lean) codes independent blank sets. [Layout](../MathProofs/Erdos151/RamseyFullSideLayout.lean) sorts the four neighborhoods in a full group with multiplicity. [Hall](../MathProofs/Erdos151/RamseyFullSideHall.lean) proves the necessary coverage inequality for every independent set of blanks.
2. [Columns](../MathProofs/Erdos151/RamseyFullSideColumns.lean) and [Check](../MathProofs/Erdos151/RamseyFullSideCheck.lean) use `decide +kernel` for the lists of six and sixty patterns and the 2,376 joint cases. [Deletion](../MathProofs/Erdos151/RamseyFullSideDeletion.lean) rules out a surviving blank of degree above four. [Found](../MathProofs/Erdos151/RamseyFullSideFound.lean) and [Witness](../MathProofs/Erdos151/RamseyFullSideWitness.lean) extract an independent six from four fixed vertices and a triangle-free triple.
3. [Obstruction](../MathProofs/Erdos151/RamseyFullSideObstruction.lean) combines the two checks. [Budget](../MathProofs/Erdos151/RamseyFullSideBudget.lean) shows that any positive vertex missing the mark with three private vertices must see a blank. There is room for at most one such vertex.
4. [FullSide.exclude41](../MathProofs/Erdos151/RamseyFullSide41.lean) uses an isolated triple and the spare degrees. [FullSide.exclude40](../MathProofs/Erdos151/RamseyFullSide40.lean) treats the double on and off the reserved row. The resulting `MarkSums.five_full_side` bounds p by 22 at t = 5. `SparseAfterFullSide.reduce` retains the preceding restrictions and supplies this bound for every long layer in the sparse interval.

## Tranche 78 · PARTIAL · Lean UNVERIFIED

[Sections 508–519](../../preprints/erdos151-h13/paper.md) and the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) extend the private bound at five blanks and forty incidences through 129 edges. Both PDFs cover §403 and await coordinator rebuilds. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and the two-small-vertex extension remain written.

### Four Lean hypotheses after tranche 78

[RamseyFive129Limits](../MathProofs/Erdos151/RamseyFive129Limits.lean) gives `Erdos151.bound_from_five129_limits` for K₄-free hosts of order at least 63 satisfying H13. All four tests and general Erdős #151 remain open. The [finite replay](../../preprints/erdos151-h13/checks/README.md#five-blanks-at-129-and-130-edges) passed. The [coordinator audit](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-78) is pending.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterFive129Limits` | 1,384 combinations in source, 1,378 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | 30 entries in `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### Five blanks, 23 private vertices and a matching

* [FiveDoubleContacts](../MathProofs/Erdos151/RamseyFiveDoubleContacts.lean) bounds contacts from blanks to triples by two whenever a double exists. The triples then induce a matching with possible isolated vertices.
* At 129 edges and forty incidences, [quad_gain](../MathProofs/Erdos151/RamseyFive129QuadGain.lean) would require ordered weight at least 34. [Deleting the four-mark vertex](../MathProofs/Erdos151/RamseyFive129Quad.lean) gives at most 32.
* Among the five remaining triples, [three vertices beyond distance two](../MathProofs/Erdos151/RamseyFive129Distance.lean) force [at most one vertex of degree five](../MathProofs/Erdos151/RamseyFive129Pair.lean). The [two gain estimates](../MathProofs/Erdos151/RamseyFive129Gain.lean) force exactly one. The double meets it and sees at most two triples. [Five129.private40](../MathProofs/Erdos151/RamseyFive129Weight.lean) compares the resulting upper bound of 24 with the required 26. The combined result `five_through40` gives at most 22 private vertices through 129 edges and forty incidences.
* [FiveHighShape](../MathProofs/Erdos151/RamseyFiveHighShape.lean) excludes four-mark labels when p ≥ 23 and e + s + t ≥ 175. At 130 edges and 41 incidences the six triples form a perfect matching. [FiveHighDegrees](../MathProofs/Erdos151/RamseyFiveHighDegrees.lean) locates a possible five at 129 edges and every eight at 130 edges. The three remaining combinations with (t,p) = (5,23) have (e,s) = (129,41), (130,40) or (130,41). These restrictions enter `five129Limits` through `SparseAfterFive129Limits.reduce`.

## Tranche 77 · PARTIAL · Lean UNVERIFIED

[Sections 496–507](../../preprints/erdos151-h13/paper.md) and the [supplement](../../preprints/erdos151-h13/active-transfers.tex) exclude (5,23,41) at 127 and 128 edges. They also remove the four-mark inventory at (4,24,39). Both PDFs still cover §403. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written.

### Four Lean hypotheses after tranche 77

[RamseyFive41Limits](../MathProofs/Erdos151/RamseyFive41Limits.lean) gives `Erdos151.bound_from_five41_limits` for K₄-free hosts of order at least 63 satisfying H13. All four hypotheses and general Erdős #151 remain open. The [coordinator audit](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-77) and the [independent replays](../../preprints/erdos151-h13/checks/README.md#five-blanks-through-128-edges) have separate roles.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterFive41Limits` | 1,385 combinations in source, 1,379 with §§263–264. |
| 131 | `MarkSums.EndpointAfterQuadReach` | The 30 entries of `reach131` with `Full39Shape`, or 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### Five blanks and the four-mark inventory

* At 127 edges the [gain estimate](../MathProofs/Erdos151/RamseyFive127Gain.lean) distinguishes degree-five vertices carrying at least three marks. Two of them would exceed the [spare degree budget](../MathProofs/Erdos151/RamseyFive127Spare.lean) when the blank load is below six. [Both bounds on ordered weight](../MathProofs/Erdos151/RamseyFive127Weight.lean) contradict the corresponding restoration requirements in [`five127_private`](../MathProofs/Erdos151/RamseyFive127Limits.lean).
* At (4,24,39) the [distance bound](../MathProofs/Erdos151/RamseyQuadReach.lean) and [two deletions](../MathProofs/Erdos151/RamseyQuadReachWeight.lean) would give weight at most 22 against a required 24. [`full39_shape`](../MathProofs/Erdos151/RamseyQuadReachLimits.lean) keeps three triples and three doubles in both tests. The external search at 131 edges still handles this inventory.
* At 128 edges [at most one triple](../MathProofs/Erdos151/RamseyFiveCenter.lean) sees two triples. [Distant vertices](../MathProofs/Erdos151/RamseyFiveFar.lean) force any degree-five triple to be such a center. Its gain discount is smaller than its cost at the blanks. The [matching on six triples](../MathProofs/Erdos151/RamseyFiveMatch41.lean) then makes [every row short enough](../MathProofs/Erdos151/RamseyFiveRows41.lean) for restoration without loss. The combined result `five_through41` bounds the private count by 22 at five blanks, at most 128 edges and at most 41 incidences.

## Tranche 76 · PARTIAL · Lean UNVERIFIED

[Sections 480–495](../../preprints/erdos151-h13/paper.md) exclude (5,21,39) at 131 edges and (4,23,39) at 127 edges. They also force the two double labels in the three-double fork at 47 incidences. The [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) covers the same arguments. Both PDFs cover §403 and await coordinator rebuilds. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written.

### Four Lean hypotheses after tranche 76

[RamseyForkPairLimits](../MathProofs/Erdos151/RamseyForkPairLimits.lean) gives `Erdos151.bound_from_fork_pair_limits` for K₄-free hosts of order at least 63 satisfying H13. All four hypotheses and general Erdős #151 remain open. See the [audit list](../../VERIFY-179.md#pending-coordinator-verification-for-tranche-76) and the [independent replays](../../preprints/erdos151-h13/checks/README.md#two-exclusions-and-the-three-double-fork).

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterForkPairLimits` | 1,387 combinations in source, 1,381 with §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.reach131` | 30 entries in source, 28 with §§192–195. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three entries. |

### Two exclusions at 39 incidences

* At 131 edges the degree caps at (5,21,39) sum to 262. A triple of degree five would force at most 130 edges. [The degree split](../MathProofs/Erdos151/RamseySixReachSplit.lean) now uses that upper bound only in the branches with a five. [`SixPairs.exclude39`](../MathProofs/Erdos151/RamseySixReachBound.lean) applies at the endpoint too. [`five39_shapes`](../MathProofs/Erdos151/RamseyReachLimits.lean) permits 129, 130 or 131 edges, exactly five blanks and either ten doubles or eight doubles and one triple when there are at least five blanks and 39 incidences. [`reduce_reach131`](../MathProofs/Erdos151/RamseyReachEndpoint.lean) removes the two-triple entry from `pairLoad131`.
* At 127 edges [neighbor deficits](../MathProofs/Erdos151/RamseyLowNeighbors.lean) for two [separated](../MathProofs/Erdos151/RamseyLowApart.lean) or [adjacent](../MathProofs/Erdos151/RamseyLowJoined.lean) vertices of degree five force more than ten vertices below degree eight. At (4,23,39) this gives [gain at least eleven](../MathProofs/Erdos151/RamseyLowGain.lean) and weight at least 34, contradicting the [upper bound of 32](../MathProofs/Erdos151/RamseyLowWeight.lean). [`shapes127`](../MathProofs/Erdos151/RamseyLowLimits.lean) leaves the four inventories of §488, each with at most one triple and no quad.

### The fork at 47 incidences

At 127 edges let s + 2t + p = 75 and t + p ≤ 24. There are seven triples and at least three doubles. If a triple x misses all triples and s ≥ 47, [`MissedCenters`](../MathProofs/Erdos151/RamseyMissedCenters.lean) gives two blocks of size three. Each center label contains a pair avoiding the label of x. [`Seven127.missed_limit`](../MathProofs/Erdos151/RamseyMissedRows.lean) finds two distinct rows of length at most seven, a contradiction.

The [missed-double bound](../MathProofs/Erdos151/RamseyMissedDoubleLimit.lean) then forces every vertex carrying two or more marks to meet a triple. [`Seven127.fork_pairs`](../MathProofs/Erdos151/RamseyForkPairs.lean) proves that the doubles use two disjoint pairs, one inside the path center and one meeting it in exactly one mark. [`fork47`](../MathProofs/Erdos151/RamseyForkPairLimits.lean) fixes (t,p,s) = (4,20,47) with three doubles. The predicate `forkPairLimits` retains `lowLimits` and adds this restriction. The two-double case (3,22,47) still permits the alternatives of §403. These are necessary conditions only.

## Tranche 75 · PARTIAL · Lean UNVERIFIED

[Sections 468–479](../../preprints/erdos151-h13/paper.md) exclude (5,21,39) at 129 and 130 edges. Both PDFs still cover §403. The [coordinator audit](../../VERIFY-179.md#tranche-75-2026-12-28) and rebuilds through §479 are pending. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written.

### Four Lean hypotheses after tranche 75

[RamseyReachLimits](../MathProofs/Erdos151/RamseyReachLimits.lean) gives `Erdos151.bound_from_reach_limits` for K₄-free hosts of order at least 63 satisfying H13. The predicate `reachLimits` retains [`contactLimits`](../MathProofs/Erdos151/RamseyContactLimits.lean) and adds p ≤ 20 when t = 5 and s = 39. The proof of `SparseAfterReachLimits.reduce` supplies the previous sparse test. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterReachLimits` | 1,388 combinations in source, 1,382 with §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Two triples and six doubles at 39 incidences

1. [`SixPairs.tight39`](../MathProofs/Erdos151/RamseySixPairs.lean) puts degree eight on every blank and private vertex. [`SixPairs.far_count`](../MathProofs/Erdos151/RamseySixReach.lean) forces at least two vertices beyond distance two from a degree-five center. Equality fills all five groups with one contact each. Every distant vertex has degree at most seven.
2. With [adjacent triples](../MathProofs/Erdos151/RamseySixReachJoined.lean), the [full groups](../MathProofs/Erdos151/RamseySixReachJoinedSingle.lean) and the [edge count](../MathProofs/Erdos151/RamseySixReachJoinedEdges.lean) bound contacts with the six doubles. With [two separated fives](../MathProofs/Erdos151/RamseySixReachFive.lean), the double graph would be a four-cycle with two isolated vertices. With [two separated sixes](../MathProofs/Erdos151/RamseySixReachSeparate.lean), deleting the shared neighbors leaves a [cover](../MathProofs/Erdos151/RamseySixReachCubic.lean) or forces distinct pairs on too few marks.
3. In the [mixed case](../MathProofs/Erdos151/RamseySixReachCases.lean) the two sides have sizes two and three. With [nine edges on the doubles](../MathProofs/Erdos151/RamseySixReachMixedCubic.lean) the five has too large a neighbor sum. With [eight](../MathProofs/Erdos151/RamseySixReachDense.lean) both pairs on the smaller side fit the opposite triple, [forcing complementary labels](../MathProofs/Erdos151/RamseySixReachMixed.lean).
4. [`SixPairs.exclude39`](../MathProofs/Erdos151/RamseySixReachBound.lean) eliminates (5,21,39) through 130 edges. Combining this with the [three-triple obstruction](../MathProofs/Erdos151/RamseyThreeObstruction.lean) gives `MarkSums.five39_private`. For 126–130 edges, 39 incidences and at least five blanks, `MarkSums.five39_shapes` leaves exactly five blanks and either 129 or 130 edges. The possible counts of private vertices, doubles and triples are (19,10,0) and (20,8,1), both without four-mark labels. Neither corollary assumes any of the tests.

The [independent replays](../../preprints/erdos151-h13/checks/README.md#five-blanks-at-39-incidences) give 401, 389, 306, 199 and 93 combinations for 126 through 130 edges. These are necessary conditions only.

## Tranche 74 · PARTIAL · Lean UNVERIFIED

[Sections 450–467](../../preprints/erdos151-h13/paper.md) remove two combinations at 128 edges and one at 129. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written. The [coordinator audit](../../VERIFY-179.md#tranche-74-2026-12-28) and both PDF rebuilds from §403 to §467 remain pending.

### Four Lean hypotheses after tranche 74

[RamseyContactLimits](../MathProofs/Erdos151/RamseyContactLimits.lean) gives `Erdos151.bound_from_contact_limits` for K₄-free hosts of order at least 63 satisfying H13. Its predicate `contactLimits` retains [`blankLimits`](../MathProofs/Erdos151/RamseyBlankLimits.lean). The implication `SparseAfterContactLimits.reduce` supplies the preceding test. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterContactLimits` | 1,390 combinations in source, 1,384 with §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Contact bounds for passing layers

1. `MarkSums.five128_floor` requires forty incidences at 128 edges with at least five blanks and long rows. The earlier `five39_limit` reduces the last case to [one triple and eight doubles](../MathProofs/Erdos151/RamseyEight128.lean). The [numerical alternatives](../MathProofs/Erdos151/RamseyEight128Cases.lean) fail for a [cycle](../MathProofs/Erdos151/RamseyEight128Cycle.lean), a [path](../MathProofs/Erdos151/RamseyEight128Path.lean) or a [star](../MathProofs/Erdos151/RamseyEight128Star.lean) among doubles missed by the triple.
2. `MarkSums.six_private_limit` gives p ≤ 20 at six blanks for every passing layer in the 126–130 interval. [SixBlanks.excludeDouble](../MathProofs/Erdos151/RamseySix41.lean) needs only `SixBudget`. The [independent triples](../MathProofs/Erdos151/RamseySix41Cut.lean) obstruct both a [matching](../MathProofs/Erdos151/RamseySix41Quiet.lean) and a [path with a separate edge](../MathProofs/Erdos151/RamseySix41Path.lean). Without doubles, the four-mark charge forces seven triples. At 126 and 127 use the [six edges among seven triples](../MathProofs/Erdos151/RamseySevenExcess.lean) and [spare degrees](../MathProofs/Erdos151/RamseySixSpare.lean). From 128 the triples would form a perfect matching of odd order.
3. [SixPairs.tight39](../MathProofs/Erdos151/RamseySixPairs.lean) gives maximum label size three, degree eight on all 26 blanks and private vertices, and w < P + R + 2 + 4q at (5,21,39) with long rows. The [cost of a side](../MathProofs/Erdos151/RamseySixPairsSide.lean) and [overlapping double labels](../MathProofs/Erdos151/RamseyPairSquare.lean) distinguish the [nonadjacent](../MathProofs/Erdos151/RamseySixApart.lean) and [adjacent](../MathProofs/Erdos151/RamseySixPairsJoined.lean) cases. Both counts at 129 and 130 still pass the numerical filters.

The [replays](../../preprints/erdos151-h13/checks/README.md#contacts-at-five-and-six-blanks) give 401, 389, 306, 200 and 94 combinations at 126 through 130 edges. These are necessary conditions only.

## Tranche 73 · PARTIAL · Lean UNVERIFIED

[Sections 438–449](../../preprints/erdos151-h13/paper.md) remove three combinations at 127 edges and one at 128. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and two-small-vertex extension remain written. Both PDFs cover §403. The [coordinator audit](../../VERIFY-179.md#tranche-73-2026-12-28) and rebuilds through §449 remain pending.

### Four Lean hypotheses after tranche 73

[RamseyBlankLimits](../MathProofs/Erdos151/RamseyBlankLimits.lean) gives `Erdos151.bound_from_blank_limits` for K₄-free hosts of order at least 63 satisfying H13. Its predicate `blankLimits` includes [`fortyLimits`](../MathProofs/Erdos151/RamseyFortyLimits.lean). The implication `SparseAfterBlankLimits.reduce` supplies the preceding test. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterBlankLimits` | 1,393 combinations in source, 1,387 with §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Five and six blanks at 127 edges

The following three lemmas need a passing long layer and the stated counts. None assumes an open test.

1. `MarkSums.five39_limit` gives exactly twenty private vertices at five blanks and 39 incidences through 128 edges. The [two weight bounds](../MathProofs/Erdos151/RamseySixDoubleBudget.lean) use both the blank degree sum and the row contacts. For 21 private vertices, [six doubles](../MathProofs/Erdos151/RamseySixDoubles.lean) remain alongside two triples. [Nonadjacent triples](../MathProofs/Erdos151/RamseySixSeparate.lean) require too much mass on the doubles. For [adjacent triples](../MathProofs/Erdos151/RamseySixJoined.lean) count [common neighbors](../MathProofs/Erdos151/RamseySixJoinedCosts.lean) using the actual degree of each double.
2. `MarkSums.five127_floor` gives forty or more incidences at 127 edges and at least five blanks. With [one triple and eight doubles](../MathProofs/Erdos151/RamseyOneTriple127.lean), [walks between neighbors of the triple](../MathProofs/Erdos151/RamseyEightDoubleSides.lean) force equality in the [weight bound](../MathProofs/Erdos151/RamseyEightDoubleBudget.lean). Then [all 25 outside degrees are eight](../MathProofs/Erdos151/RamseyEightGain.lean), leaving at most 54 degrees on the support where 55 are required.
3. `MarkSums.six127_limit` bounds the private count by twenty at six blanks and 127 edges for every incidence count. At 21 only seven triples need consideration. [Deficits](../MathProofs/Erdos151/RamseySixSpareRows.lean), [outside incidence](../MathProofs/Erdos151/RamseySixSpareCount.lean) and the [common-neighbor count](../MathProofs/Erdos151/RamseySixSparePair.lean) force two degree-six vertices. Their [neighborhoods](../MathProofs/Erdos151/RamseySixSpareFrame.lean) together cover the seven triples and four closed blanks. [Coverage](../MathProofs/Erdos151/RamseySixSpareCoverage.lean) and the [private group costs](../MathProofs/Erdos151/RamseySixSpare.lean) require at least three contacts where at most two fit.

The [replay](../../preprints/erdos151-h13/checks/README.md#five-and-six-blanks-at-127-edges) leaves 401, 389, 308, 201 and 94 combinations at 126 through 130 edges. The 128-edge list still includes (5,20,39) and (6,21,41).

## Tranche 72 · PARTIAL · Lean UNVERIFIED

[Sections 426–437](../../preprints/erdos151-h13/paper.md) remove three combinations at forty incidences. At 126 edges there are at most six blanks. Six allow at most eighteen private vertices. At 128 edges five blanks allow at most twenty-two private vertices. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free proof and the extension to two small vertices remain written. Both PDFs cover §403. Rebuilds through §437 and the [coordinator audit](../../VERIFY-179.md#tranche-72-2026-12-28) remain pending.

### Four Lean hypotheses after tranche 72

[RamseyFortyLimits](../MathProofs/Erdos151/RamseyFortyLimits.lean) gives `Erdos151.bound_from_forty_limits` for K₄-free hosts of order at least 63 satisfying H13. The predicate `fortyLimits` retains [`pricePass`](../MathProofs/Erdos151/RamseyPriceTests.lean), adds a contact inequality through 41 incidences at 126 edges and records the three new limits at forty. The implication `SparseAfterFortyLimits.reduce` supplies the previous test. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterFortyLimits` | 1,397 combinations in source, 1,391 with §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Three exclusions at forty incidences

The two direct lemmas `MarkSums.limits126` and `MarkSums.limits128` require a passing long layer and the indicated counts. Neither uses any of the four open tests. At 126 edges the first lemma also gives equality at forty whenever the incidence count is at most forty.

1. [RamseyContactPrices](../MathProofs/Erdos151/RamseyContactPrices.lean) adds 116 per mark seen from a blank. [RamseyContactPriceRows](../MathProofs/Erdos151/RamseyContactPriceRows.lean) and [RamseyContactPriceEdges](../MathProofs/Erdos151/RamseyContactPriceEdges.lean) sum the two comparisons. In [RamseyContactBound](../MathProofs/Erdos151/RamseyContactBound.lean) the [private group bound](../MathProofs/Erdos151/RamseyTallContacts.lean) charges at least 2p contacts at six blanks. The square bound on triples then excludes (6,19,40) at 126 edges.
2. At (7,14,40) the thirteen positive vertices are all doubles. [RamseySevenPrices](../MathProofs/Erdos151/RamseySevenPrices.lean) and [RamseySevenPriceRows](../MathProofs/Erdos151/RamseySevenPriceRows.lean) use the [rounded deficit](../MathProofs/Erdos151/RamseyRounded.lean) and the [common-neighbor bound](../MathProofs/Erdos151/RamseyLowPairs.lean). [RamseySevenPriceEdges](../MathProofs/Erdos151/RamseySevenPriceEdges.lean) keeps both the mass on blanks and the mass M on n degree-seven doubles. [RamseySevenPriceBound](../MathProofs/Erdos151/RamseySevenPriceBound.lean) gives 526 ≤ 64n and 46n ≤ 190 + 6M. For 9 ≤ n ≤ 13 this contradicts [7M ≤ n(n + 19)](../MathProofs/Erdos151/RamseyOutsideIncidence.lean).
3. At 128 edges and (5,23,40), [RamseyFive128Gain](../MathProofs/Erdos151/RamseyFive128Gain.lean) uses the deficit around a four-mark vertex to exclude it. [RamseyFive128Rows](../MathProofs/Erdos151/RamseyFive128Rows.lean) counts two edges in a matching on five triples and three contacts to the double. Each row has at most seven entries. [RamseyFive128](../MathProofs/Erdos151/RamseyFive128.lean) applies the [lossless restoration](../MathProofs/Erdos151/RamseySlopeNine.lean), requiring ordered weight at least 30 against a maximum of 28.

The [three replays](../../preprints/erdos151-h13/checks/README.md#three-exclusions-at-forty-incidences) check the counts independently. The list gives necessary conditions only. In particular it still includes (6,18,40) at 126 and (5,22,40) at 128.

## Tranche 71 · PARTIAL · Lean UNVERIFIED

[Sections 420–425](../../preprints/erdos151-h13/paper.md) exclude seven more combinations at 126 edges and 40 incidences. Seven blanks force fourteen private vertices. Eight blanks need at least 41 incidences by §272. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §403 and await coordinator builds through §425. See the [verification record](../../VERIFY-179.md#tranche-71-2026-12-28).

### Four Lean hypotheses after tranche 71

[RamseyPriceTests](../MathProofs/Erdos151/RamseyPriceTests.lean) gives `Erdos151.bound_from_prices` for K₄-free hosts of order at least 63 satisfying H13. The predicate `pricePass` retains [`placePass`](../MathProofs/Erdos151/RamseyPlaceTests.lean). The implication `SparseAfterPrices.reduce` supplies the preceding long-row test. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches of §255 remain external. |
| 126–130, long | `MarkSums.SparseAfterPrices` | 1,400 combinations in source, 1,394 with §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Seven blanks at forty incidences

1. [RamseyLocalPrices](../MathProofs/Erdos151/RamseyLocalPrices.lean) gives the integer multipliers from §421. Its two tables compare the fourteen vertex types and both ends of each admissible edge. The edge formula uses `copies` and `charge` from [§102](../MathProofs/Erdos151/RamseyMarkWeights.lean) so all expressions use natural numbers.
2. [RamseyPriceRows](../MathProofs/Erdos151/RamseyPriceRows.lean) proves coverage at every vertex and recovers the four neighbor deficit requirements from [the deletion floors](../MathProofs/Erdos151/RamseyDeepFloors.lean). Each neighborhood has at most three blanks. Multiplication by the local coefficients gives `price_row`.
3. [RamseyPriceEdges](../MathProofs/Erdos151/RamseyPriceEdges.lean) counts both directions and isolates the ordered mass M on the triples. [RamseyPriceBound](../MathProofs/Erdos151/RamseyPriceBound.lean) cancels the directed sums and the [gain](../MathProofs/Erdos151/RamseyRestorationGain.lean) with [one possible lost edge](../MathProofs/Erdos151/RamseyTallPairs.lean). At 126 edges through 41 incidences, `LocalPrices.price_bound` gives 96074 + 1479t + 312p ≤ 2777s + 68M.
4. At forty incidences [the excess bound](../MathProofs/Erdos151/RamseyRounded.lean), [the exact label count](../MathProofs/Erdos151/RamseySixEquality.lean) and [the triangle-free square bound](../MathProofs/Erdos151/RamseyLowPairs.lean) yield `LocalPrices.forty`. The [replay](../../preprints/erdos151-h13/checks/README.md#seven-blanks-at-forty-incidences) removes (7,p,40) for p = 15–17 and (8,p,40) for p = 12–15. Exactly one overlaps the external eight-blank calculation. The list still permits (7,14,40) at 126 edges and gives necessary conditions only.

## Tranche 70 · PARTIAL · Lean UNVERIFIED

[Sections 412–419](../../preprints/erdos151-h13/paper.md) exclude (t,p,s) = (6,21,41) at 127 edges and (6,21,42) at 128 and 129 edges. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. The PDFs cover §403 and await coordinator builds through §419. See the [verification record](../../VERIFY-179.md#tranche-70-2026-12-28) for the pending bakkie checks.

### Four Lean hypotheses after tranche 70

[RamseyPlaceTests](../MathProofs/Erdos151/RamseyPlaceTests.lean) gives `Erdos151.bound_from_places` for K₄-free hosts of order at least 63 satisfying H13. The new `placePass` retains [`matchingPass`](../MathProofs/Erdos151/RamseyMatchingTests.lean). The implication `SparseAfterPlaces.reduce` supplies the previous long-row test. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both external searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterPlaces` | 1,407 combinations in source, 1,400 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Free places at six blanks

1. [RamseySixPlaces](../MathProofs/Erdos151/RamseySixPlaces.lean) counts the neighbors of a blank among the blanks and private vertices. [RamseySixAccounting](../MathProofs/Erdos151/RamseySixAccounting.lean) charges an unused place at each blank missing a small private group and two if it misses all three.
2. [RamseySixMisses](../MathProofs/Erdos151/RamseySixMisses.lean) locates the misses of a group with at most five contacts. [RamseySixEdges](../MathProofs/Erdos151/RamseySixEdges.lean) bounds the number of blanks of internal degree at least two. [RamseySixFree](../MathProofs/Erdos151/RamseySixFree.lean) combines the two bounds to leave at most two blanks with room.
3. [RamseySixDistinct](../MathProofs/Erdos151/RamseySixDistinct.lean) proves adjacency of a free pair, at most one blank neighbor for each positive vertex and distinctness of the doubles. [RamseySixTripleLimit](../MathProofs/Erdos151/RamseySixTripleLimit.lean) counts the blanks kept by the two sides of a fork. Its matching bound contradicts [`dense_fork`](../MathProofs/Erdos151/RamseySevenDense.lean) at 42 incidences from 128 edges on.
4. [RamseySixDeficit](../MathProofs/Erdos151/RamseySixDeficit.lean) gets four units of deficit outside the positive support at 127 edges. [RamseySixWeight](../MathProofs/Erdos151/RamseySixWeight.lean) bounds the contribution of a quad by six. At 41 incidences [RamseySixEquality](../MathProofs/Erdos151/RamseySixEquality.lean) leaves a perfect matching on six triples and a silent double. [RamseySixRestorations](../MathProofs/Erdos151/RamseySixRestorations.lean) removes the possible loss at order 26 and rules out equality.

At (t,p) = (6,21) the [inventory](../../preprints/erdos151-h13/checks/README.md#free-places-at-six-blanks) still permits 42 incidences at 127 edges and 41 at 128 or 129 edges. The latter two cases have no quad by `quad_limit` and [`quad_shortfall`](../MathProofs/Erdos151/RamseyQuadShortfall.lean). The counts give necessary conditions only.

## Tranche 69 · PARTIAL · Lean UNVERIFIED

[Sections 404–411](../../preprints/erdos151-h13/paper.md) remove (t,p,s) = (6,21,40) at 128, 129 and 130 edges. At H(n) = 13 the last kernel-checked unconditional K₄-free range begins at 65. The order-free argument and two-small-vertex extension remain written. The PDFs cover §403 and await coordinator builds through §411. See the [verification record](../../VERIFY-179.md#tranche-69-2026-12-27) for the pending bakkie checks.

### Four Lean hypotheses after tranche 69

[RamseyMatchingTests](../MathProofs/Erdos151/RamseyMatchingTests.lean) gives `Erdos151.bound_from_matching` for K₄-free hosts of order at least 63 satisfying H13. The predicate `matchingPass` retains [`sparePass`](../MathProofs/Erdos151/RamseySpareTests.lean). At t = 6 and p = 21 it excludes s = 40 and permits at most four contacts from blanks to the positive support. With two or more doubles the triples induce a matching. With three or more doubles their pairs are distinct. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both external searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterMatching` | 1,410 combinations in source, 1,403 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### A matching at six blanks

1. [RamseySixContacts](../MathProofs/Erdos151/RamseySixContacts.lean) bounds contacts from blanks to the positive support by four, or two if any double misses the blanks. [RamseySixRoom](../MathProofs/Erdos151/RamseySixRoom.lean) combines these estimates with the cost of a repeated pair and the degree sum on an edge between triples.
2. [RamseyOuterGain](../MathProofs/Erdos151/RamseyOuterGain.lean) retains the gain of a deficient neighbor outside the support. [RamseyQuadShortfall](../MathProofs/Erdos151/RamseyQuadShortfall.lean) charges the neighbors of a four-mark vertex against the total slack. [RamseySixQuad](../MathProofs/Erdos151/RamseySixQuad.lean) excludes that vertex on both sides of the 128-edge threshold.
3. [RamseyFiveDeficit](../MathProofs/Erdos151/RamseyFiveDeficit.lean) determines the degrees if two triples have degree five above 128 edges. [RamseyFiveIsolate](../MathProofs/Erdos151/RamseyFiveIsolate.lean) rules this out using the isolated triple. [RamseyFiveMatching](../MathProofs/Erdos151/RamseyFiveMatching.lean) bounds the ordered weight by 40 and packages the remaining requirements in `FiveMatching`.
4. [RamseyMatchingCopies](../MathProofs/Erdos151/RamseyMatchingCopies.lean) shows that two common neighbors on the triples must both be isolated. [RamseyMatchingUnion](../MathProofs/Erdos151/RamseyMatchingUnion.lean) excludes any common neighbor by counting the matching edges missed by the union. [RamseyMatchingCharge](../MathProofs/Erdos151/RamseyMatchingCharge.lean) charges both doubles in each of two disjoint blocks, contradicting the contact bound.
5. `SparseAfterMatching.reduce` gives the previous long test from the restricted test. The [independent replay](../../preprints/erdos151-h13/checks/README.md#a-matching-at-six-blanks) verifies the scalar inventory differences. The counts give necessary conditions only.

## Tranche 68 · PARTIAL · Lean UNVERIFIED

[Sections 396–403](../../preprints/erdos151-h13/paper.md) exclude (t,p,s) = (2,23,48) and (3,21,48) at 127 edges. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. The coordinator rebuilt both PDFs through §403. The [verification record](../../VERIFY-179.md#tranche-68-2026-12-27) lists the pending bakkie checks.

### Four Lean hypotheses after tranche 68

[RamseySpareTests](../MathProofs/Erdos151/RamseySpareTests.lean) gives `Erdos151.bound_from_spare` for K₄-free hosts of order at least 63 satisfying H13. The predicate `sparePass` retains [`repeatPass`](../MathProofs/Erdos151/RamseyRepeatTests.lean). At 127 edges with s + 2t + p = 75 and t + p ≤ 25, it requires s ≤ 47. Equality requires a path on three triples and two isolated edges or a triple with no triple neighbor. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterSpare` | 1,413 combinations in source, 1,406 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Four spare degrees at 127 edges

1. [RamseySpareMiss](../MathProofs/Erdos151/RamseySpareMiss.lean) accounts for all four spare degrees in the closed neighborhood of a vertex with at least two marks and no triple neighbor. When that vertex is a triple, every double has a second triple neighbor.
2. [RamseyThreeMiss](../MathProofs/Erdos151/RamseyThreeMiss.lean) and [RamseyMissCenters](../MathProofs/Erdos151/RamseyMissCenters.lean) use three doubles to force uniqueness and cover every other label by two partitions. The general lemmas in [RamseyMissingTriple](../MathProofs/Erdos151/RamseyMissingTriple.lean) and [RamseyDoubleBlocks](../MathProofs/Erdos151/RamseyDoubleBlocks.lean) also serve the earlier four-double proofs. [RamseyMissedDoubleLimit](../MathProofs/Erdos151/RamseyMissedDoubleLimit.lean) needs only two doubles to give s ≤ 46 when a double misses the triples.
3. For a path and two isolated edges, [RamseyForkCells](../MathProofs/Erdos151/RamseyForkCells.lean) shows that overlapping pairs coincide. [RamseyForkBalance](../MathProofs/Erdos151/RamseyForkBalance.lean) counts every copy of every pair, giving p + 2D ≤ 26 for D doubles when a pair lies in the center label. [RamseyForkSlots](../MathProofs/Erdos151/RamseyForkSlots.lean) records which double contains a mark with a smaller private group in the other case. [RamseyForkFull](../MathProofs/Erdos151/RamseyForkFull.lean) gives p ≤ 22 for every such path with at least two doubles.
4. With two doubles and p ≥ 23, [RamseyMissedSides](../MathProofs/Erdos151/RamseyMissedSides.lean) shows that the two pairs determine the partition at a missed triple. Every other occupied block needs at least three triples. [RamseyMissedTripleLimit](../MathProofs/Erdos151/RamseyMissedTripleLimit.lean) covers the remaining labels by two partitions and gives s ≤ 44 + 3.
5. `SparseAfterSpare.reduce` combines these bounds. The [independent replay](../../preprints/erdos151-h13/checks/README.md#four-spare-degrees-at-127-edges) finds (3,22,47) and (4,20,47) at equality in this branch. All counts give necessary conditions only.

## Tranche 67 · PARTIAL · Lean UNVERIFIED

[Sections 388–395](../../preprints/erdos151-h13/paper.md) exclude (t,p,s) = (2,24,47) at 128 edges and (5,22,39) at 129 and 130. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §273 and await coordinator builds through §395. See the [verification record](../../VERIFY-179.md#tranche-67-2026-12-27) for the pending bakkie audit.

### Four Lean hypotheses after tranche 67

[RamseyRepeatTests](../MathProofs/Erdos151/RamseyRepeatTests.lean) gives `Erdos151.bound_from_repeat` for K₄-free hosts of order at least 63 satisfying H13. Its long test uses `repeatPass`, which retains [the tranche 66 conditions](../MathProofs/Erdos151/RamseyMissedTests.lean) through `leafPass`. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterRepeat` | 1,415 combinations in source, 1,408 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Isolated edges and repeated contacts

1. [RamseyForkEnds](../MathProofs/Erdos151/RamseyForkEnds.lean) proves that every vertex paying positive spare sees one end of each isolated edge. [RamseyForkSlots](../MathProofs/Erdos151/RamseyForkSlots.lean) uses a double to find a mark with at most three private entries on the leaves. [RamseyLeafTests](../MathProofs/Erdos151/RamseyLeafTests.lean) requires this for every fork and imposes p ≤ 23 when e ≥ 128, s + 2t + p = 75 and t + p ≤ 26.
2. [RamseyThreeCharges](../MathProofs/Erdos151/RamseyThreeCharges.lean) derives the three triples and four doubles at (5,22,39). One or two triples have degree six. [RamseyThreeWalks](../MathProofs/Erdos151/RamseyThreeWalks.lean) counts ordered pairs through the doubles to force an edge on the triples.
3. [RamseyRepeatPath](../MathProofs/Erdos151/RamseyRepeatPath.lean) rules out a path since at most two doubles can meet it at 39 incidences. [RamseyRepeatEdge](../MathProofs/Erdos151/RamseyRepeatEdge.lean) shows that a repeated contact at one end of the only edge forces the other end to pay a charge the weight bound cannot afford. [RamseyThreeObstruction](../MathProofs/Erdos151/RamseyThreeObstruction.lean) orients the edge and concludes the contradiction.
4. `SparseAfterRepeat.reduce` requires p ≤ 21 at five blanks and 39 incidences. Composing with `SparseAfterLeaf.reduce` gives the earlier hypotheses for `bound_from_missed`. The [replay](../../preprints/erdos151-h13/checks/README.md#isolated-edges-and-repeated-contacts) counts thirteen remaining combinations with the path and two isolated edges at 128 edges and four at 129. All inventory counts give necessary conditions only.

## Tranche 66 · PARTIAL · Lean UNVERIFIED

[Sections 380–387](../../preprints/erdos151-h13/paper.md) exclude (t,p,s) = (7,16,45) and (8,15,44) at 127 edges. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §273 and await coordinator builds through §387. See the [verification record](../../VERIFY-179.md#tranche-66-2026-12-27) for the pending bakkie audit.

### Four Lean hypotheses after tranche 66

[RamseyMissedTests](../MathProofs/Erdos151/RamseyMissedTests.lean) gives `Erdos151.bound_from_missed` for K₄-free hosts of order at least 63 satisfying H13. The long test uses `missedPass`, which retains `forkPass`. When e = 127, s + 2t + p = 75 and t + p ≤ 23, it requires (6,17,46) and `ElevenCut`. The path and two isolated edges remain necessary in eighteen combinations at 128 and 129 edges. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterMissed` | 1,418 combinations in source, 1,411 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### A repeated pair and a four-cycle

1. [RamseyMissedPair](../MathProofs/Erdos151/RamseyMissedPair.lean) splits the seven triples into blocks of sizes three and four. The missed double straddles both partitions. [RamseyThreeCopies](../MathProofs/Erdos151/RamseyThreeCopies.lean) shows that the other doubles all have the same pair of marks.
2. [RamseyCrossedMarks](../MathProofs/Erdos151/RamseyCrossedMarks.lean) finds four common entries in the two rows of this pair. If one row has length eight, the other has length at most seven and the pair straddles the larger block. [RamseyDoubleSquare](../MathProofs/Erdos151/RamseyDoubleSquare.lean) gives internal degree at least two there and at most one contact from each outside vertex.
3. [RamseyRowUnion](../MathProofs/Erdos151/RamseyRowUnion.lean) isolates the common entries. [RamseySquareCut](../MathProofs/Erdos151/RamseySquareCut.lean) bounds the mass of the union by eighteen and by twice its size less four. [RamseySharedCut](../MathProofs/Erdos151/RamseySharedCut.lean) derives the exact cost of the union from equality in the degree budget and applies the restoration bound after a short first deletion.
4. [RamseyElevenCut](../MathProofs/Erdos151/RamseyElevenCut.lean) first rules out two rows of length at most seven. Equality then forces 46 incidences and rows of lengths seven and eight spanning nine edges on eleven vertices. Restoring four marks gives a graph of order 27 with 83 edges and independence number at most seven. These are necessary conditions only. The [replay](../../preprints/erdos151-h13/checks/README.md#a-repeated-pair-and-a-four-cycle) also checks the private group counts from the written argument in §386.

## Tranche 65 · PARTIAL · Lean UNVERIFIED

[Sections 368–379](../../preprints/erdos151-h13/paper.md) exclude (t,p,s) = (4,19,48) and (5,18,47) at 127 edges and (2,23,48) at 128. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §273 and await coordinator builds through §379. See the [verification record](../../VERIFY-179.md#tranche-65-2026-12-27) for the pending bakkie audit.

### Four Lean hypotheses after tranche 65

[RamseyForkTests](../MathProofs/Erdos151/RamseyForkTests.lean) gives `Erdos151.bound_from_fork` for K₄-free hosts of order at least 63 satisfying H13. In [RamseySparseEight](../MathProofs/Erdos151/RamseySparseEight.lean), `SparseWithLayer` passes the graph and labels as well as the four counts. The previous `SparseWithMass` specializes it to the counts. The new `forkPass` retains `fortyOnePass` and restricts the triple graph at excess seven. All four hypotheses and general Erdős #151 remain open. The counts are necessary conditions only.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterFork` | 1,420 combinations in source, 1,413 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Seven triples and four restored marks

1. [RamseyTripleSpare](../MathProofs/Erdos151/RamseyTripleSpare.lean) gives the local deficit bound for arbitrary mass. [RamseyCrowdedSides](../MathProofs/Erdos151/RamseyCrowdedSides.lean) orients two occupied blocks. [RamseyUnionSpare](../MathProofs/Erdos151/RamseyUnionSpare.lean) charges the row union and a disjoint neighborhood. [RamseySevenSideCover](../MathProofs/Erdos151/RamseySevenSideCover.lean) cancels the edge count and excludes the two-partition cover.
2. If every positive vertex meets the triples, [RamseySevenBlocks](../MathProofs/Erdos151/RamseySevenBlocks.lean) and [RamseySevenFork](../MathProofs/Erdos151/RamseySevenFork.lean) force a path on three vertices and two isolated edges. [RamseySevenDense](../MathProofs/Erdos151/RamseySevenDense.lean) proves this at excess seven from 128 edges. With two doubles, [RamseyForkContacts](../MathProofs/Erdos151/RamseyForkContacts.lean) separates their labels. [RamseyMarkSlots](../MathProofs/Erdos151/RamseyMarkSlots.lean) sums restricted rows and [RamseyForkMarks](../MathProofs/Erdos151/RamseyForkMarks.lean) gives p ≤ 22.
3. At 127 edges [RamseyFourDoubles](../MathProofs/Erdos151/RamseyFourDoubles.lean) accounts for the four spare units when t + p ≤ 23. [RamseyEdgeDoubles](../MathProofs/Erdos151/RamseyEdgeDoubles.lean) splits the doubles on an isolated edge and counts the doubles seen by two leaves. [RamseyForkDoubles](../MathProofs/Erdos151/RamseyForkDoubles.lean) excludes that edge.
4. [RamseyMissingTriple](../MathProofs/Erdos151/RamseyMissingTriple.lean) proves uniqueness of the missed positive vertex. [RamseyDoubleBlocks](../MathProofs/Erdos151/RamseyDoubleBlocks.lean) covers the others by two partitions. [RamseyTripleCells](../MathProofs/Erdos151/RamseyTripleCells.lean) bounds their incidences by 44.
5. If the missed vertex is a triple and s ≥ 40, [RamseySevenCenters](../MathProofs/Erdos151/RamseySevenCenters.lean) forces two paths. [RamseyCenterDoubles](../MathProofs/Erdos151/RamseyCenterDoubles.lean) finds a repeated pair. [RamseyCenterRows](../MathProofs/Erdos151/RamseyCenterRows.lean) contradicts the restoration bound. A missed double gives s ≤ 46. The [independent replay](../../preprints/erdos151-h13/checks/README.md#seven-triples-and-four-restored-marks) checks the numerical changes and the two remaining shapes.

## Tranche 64 · PARTIAL · Lean UNVERIFIED

[Sections 358–367](../../preprints/erdos151-h13/paper.md) exclude (5,23) and (6,21) as counts of blanks and private vertices at both 126 edges with 41 incidences and 127 edges with 40 incidences. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §273 and await coordinator builds through §367. See the [verification record](../../VERIFY-179.md#tranche-64-2026-12-27) for the pending bakkie audit.

### Four Lean hypotheses after tranche 64

[RamseyFortyOneTests](../MathProofs/Erdos151/RamseyFortyOneTests.lean) gives `Erdos151.bound_from_forty_one` for K₄-free hosts of order at least 63 satisfying H13. The long test uses `fortyOnePass`, which preserves the row union and seven-blank conditions and requires 2t + p ≤ 32 at the two indicated edge and incidence counts. The lemma `private_alternative` restricts possible violations to the two pairs above. All four hypotheses and general Erdős #151 remain open. The counts give necessary conditions only.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterFortyOne` | 1,423 combinations in source, 1,416 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Edges between triples at 40 and 41 incidences

1. [RamseySideBudget](../MathProofs/Erdos151/RamseySideBudget.lean) separates the five-blank budget. [RamseyShortBlocks](../MathProofs/Erdos151/RamseyShortBlocks.lean) bounds the sum of the triple degrees on each edge by three. [RamseySideCopies](../MathProofs/Erdos151/RamseySideCopies.lean) bounds each degree by one when the blanks see less than six units of weight.
2. [RamseyTripleDegreeSum](../MathProofs/Erdos151/RamseyTripleDegreeSum.lean) sums the edge inequality over ordered edges, allowing the degrees to count an additional vertex. [RamseyShortWeight](../MathProofs/Erdos151/RamseyShortWeight.lean) applies this to six triples with at most one double.
3. [RamseyDeletionCost](../MathProofs/Erdos151/RamseyDeletionCost.lean) retains the actual number of four-mark vertices. [RamseyFortyOneGain](../MathProofs/Erdos151/RamseyFortyOneGain.lean) keeps the weight of blank contacts through 41 incidences. At 126 edges, [RamseyFortyOne](../MathProofs/Erdos151/RamseyFortyOne.lean) shows the required ordered weight exceeds the upper bound, including the equality case with zero load.
4. At 127 edges [RamseyFiveExtraGain](../MathProofs/Erdos151/RamseyFiveExtraGain.lean) charges for each four-mark vertex. [RamseyQuadSlots](../MathProofs/Erdos151/RamseyQuadSlots.lean) keeps its actual number of positive neighbors. [RamseyQuadForty](../MathProofs/Erdos151/RamseyQuadForty.lean) uses the extra cost of a repeated double to exclude all four-mark vertices.
5. [RamseyFiveTripleSides](../MathProofs/Erdos151/RamseyFiveTripleSides.lean) charges each edge among the five triples to an endpoint missed by a given double. [RamseyFiveTripleWeight](../MathProofs/Erdos151/RamseyFiveTripleWeight.lean) bounds the weight with one or two doubles. [RamseyForty127](../MathProofs/Erdos151/RamseyForty127.lean) combines these bounds at 40 incidences. The [independent replay](../../preprints/erdos151-h13/checks/README.md#edges-between-triples-at-40-and-41-incidences) compares the exact remaining sets.

## Tranche 63 · PARTIAL · Lean UNVERIFIED

[Sections 350–357](../../preprints/erdos151-h13/paper.md) remove nine long-row combinations by excluding nineteen private vertices at seven blanks. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §273 and await coordinator builds through §357. See the [verification record](../../VERIFY-179.md#tranche-63-2026-12-27) for the pending bakkie audit.

### Four Lean hypotheses after tranche 63

[RamseySevenBlankTests](../MathProofs/Erdos151/RamseySevenBlankTests.lean) gives `Erdos151.bound_from_seven_blanks` for K₄-free hosts of order at least 63 satisfying H13. All four hypotheses and general Erdős #151 remain open. The counts give necessary conditions only.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterSevenBlanks` | 1,427 combinations in source, 1,420 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Seven blanks and nineteen private vertices

The new proofs are in `Erdos151.MarkSums.SevenBlanks`. The main local bound `seven_eighteen` needs only `Frozen.Rows`, `Frozen.CoversBlanks` and the count of seven blanks.

1. [RamseySevenGroups](../MathProofs/Erdos151/RamseySevenGroups.lean) reserves a row with the smallest private group using [RamseySideBudget](../MathProofs/Erdos151/RamseySideBudget.lean). The only remaining group sizes are 4,3,3,3,3,3. [RamseySevenLeaves](../MathProofs/Erdos151/RamseySevenLeaves.lean) applies the five-vertex bounds of [RamseyEightLow](../MathProofs/Erdos151/RamseyEightLow.lean) and [RamseyEightRepeats](../MathProofs/Erdos151/RamseyEightRepeats.lean) at every leaf.
2. [RamseySevenMass](../MathProofs/Erdos151/RamseySevenMass.lean) counts the contacts to the full group twice. This forces six blank edges and at least forty private contacts. [RamseySevenPlaces](../MathProofs/Erdos151/RamseySevenPlaces.lean) finds two adjacent leaves and a blank of degree two spending all six exterior places on private groups.
3. [RamseySevenMiss](../MathProofs/Erdos151/RamseySevenMiss.lean) shows that a group of three with six contacts must receive two at one blank. [RamseySevenForced](../MathProofs/Erdos151/RamseySevenForced.lean) places all such repeats on one nonadjacent pair and limits the five smaller groups to 31 contacts. Four or more repeats are necessary.
4. [RamseySevenEighteen](../MathProofs/Erdos151/RamseySevenEighteen.lean) uses the common missed-group lemma from [RamseyEightPairCut](../MathProofs/Erdos151/RamseyEightPairCut.lean) to allow at most three repeats. Thus seven blanks permit at most eighteen private vertices. `SparseAfterSevenBlanks.reduce` applies this to the [previous test](../MathProofs/Erdos151/RamseyRowUnionTests.lean). Lean imports no data from the [independent replay](../../preprints/erdos151-h13/checks/README.md#seven-blanks-and-nineteen-private-vertices).

## Tranche 62 · PARTIAL · Lean UNVERIFIED

[Sections 342–349](../../preprints/erdos151-h13/paper.md) remove four combinations at 126 edges and one at 128. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §273 and await coordinator builds through §349. See the [verification record](../../VERIFY-179.md#tranche-62-2026-12-27) for the pending bakkie audit.

### Four Lean hypotheses after tranche 62

[RamseyRowUnionTests](../MathProofs/Erdos151/RamseyRowUnionTests.lean) gives `Erdos151.bound_from_row_unions` for K₄-free hosts of order at least 63 satisfying H13. The four hypotheses and general Erdős #151 remain open. Counts are necessary conditions only.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterRowUnions` | 1,436 scalar combinations in source, 1,429 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Row unions and full private groups

Write E = s + 2t + p − 68 with s incidences, t blanks and p private vertices. In the Lean predicate `rowUnionPass` the first argument is the degree sum m = 2e.

1. At (e,E) = (126,7), [RamseyMissedSeven](../MathProofs/Erdos151/RamseyMissedSeven.lean) bounds the doubles missing all triples by two and [RamseySevenLimit](../MathProofs/Erdos151/RamseySevenLimit.lean) now supplies a cover by two partitions from 41 incidences. At s = 44 both blocks must be nonempty.
2. [RamseyCrowdedSides](../MathProofs/Erdos151/RamseyCrowdedSides.lean) selects two sides sharing two marks with at least four copies between them. [RamseyCrowdedNeighbors](../MathProofs/Erdos151/RamseyCrowdedNeighbors.lean) finds a shared triple with at most one triple neighbor.
3. [RamseyRowUnion](../MathProofs/Erdos151/RamseyRowUnion.lean) uses the order-28 floor after deleting both rows. [RamseyUnionSpare](../MathProofs/Erdos151/RamseyUnionSpare.lean) places at least four of six spare units of deficit in their union, forcing two triple neighbors at every shared triple. [RamseyNoSeven126](../MathProofs/Erdos151/RamseyNoSeven126.lean) combines the two arguments in `TripleBlocks.no_seven126`.
4. For (t,p,s) = (4,24,39), [RamseyFullTripleWeight](../MathProofs/Erdos151/RamseyFullTripleWeight.lean) gives w ≤ 24 + 4q. Through 128 edges every blank must meet each row exactly once. The shared lemma `EightBlanks.private_neighbors` in [RamseyEightRepeats](../MathProofs/Erdos151/RamseyEightRepeats.lean) bounds the blank neighbors of each private vertex by one. [RamseyFullBlankDeficit](../MathProofs/Erdos151/RamseyFullBlankDeficit.lean) derives 2t + 2q ≤ 2R + G, which contradicts R = 0 and G = 6 + 2q.
5. `SparseAfterRowUnions.reduce` supplies the new restrictions to the [tranche 61 test](../MathProofs/Erdos151/RamseyBlankPartitionTests.lean). The [replay](../../preprints/erdos151-h13/checks/README.md#row-unions-and-full-private-groups) checks the local arguments and both inventory differences. Lean imports no replay data.

## Tranche 61 · PARTIAL · Lean UNVERIFIED

[Sections 330–341](../../preprints/erdos151-h13/paper.md) remove twelve combinations from the long-row test. Ten were already excluded externally. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §273. See the [verification record](../../VERIFY-179.md#tranche-61-2026-12-27) for the pending bakkie checks.

### Four Lean hypotheses after tranche 61

[RamseyBlankPartitionTests](../MathProofs/Erdos151/RamseyBlankPartitionTests.lean) gives `Erdos151.bound_from_blank_partitions` for K₄-free hosts of order at least 63 satisfying H13. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterBlankPartitions` | 1,441 scalar combinations in source, 1,434 with the external exclusions of §§263–264. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Private groups at seven and eight blanks

Write E = s + 2t + p − 68 for excess, with s incidences, t blanks and p private vertices. The new restrictions use the existing row and blank coverage hypotheses.

1. At (e,E) = (126,7), [RamseySharedSides](../MathProofs/Erdos151/RamseySharedSides.lean) orients the two partitions to get a common mark with a full group on each side if p ≥ 23. There would be at most six triples. [RamseyTightSeven](../MathProofs/Erdos151/RamseyTightSeven.lean) rules out (t,p,s) = (7,18,43) by exhausting the blank degrees and charging a silent double. Four combinations remain at this excess.
2. For eight blanks and sixteen private vertices, [RamseyEightRepeats](../MathProofs/Erdos151/RamseyEightRepeats.lean) forces a repeated contact to every group of three. [RamseyEightPlaces](../MathProofs/Erdos151/RamseyEightPlaces.lean) forces four blanks of internal degree two. [RamseyEightLow](../MathProofs/Erdos151/RamseyEightLow.lean) shows that every blank has exactly one neighbor among those four.
3. [RamseyEightLedger](../MathProofs/Erdos151/RamseyEightLedger.lean) proves equality in 11g ≤ 2C + A + 14, counting group size g, all blank contacts C and contacts A from the four low blanks. Four groups have (g,C,A) = (3,7,5) and two have (2,4,0).
4. [RamseyEightPairCut](../MathProofs/Erdos151/RamseyEightPairCut.lean) uses minimum degree four after deleting one blank. [RamseyEightMissing](../MathProofs/Erdos151/RamseyEightMissing.lean) forces the same small pair of marks on every double, including any silent one. [RamseyEightDoubles](../MathProofs/Erdos151/RamseyEightDoubles.lean) gives at most two doubles and derives `EightBlanks.eight_fifteen`.
5. `MarkSums.blank_partition_pass` and `SparseAfterBlankPartitions.reduce` supply the restrictions to the [previous test](../MathProofs/Erdos151/RamseyPartitionTests.lean). The [replay](../../preprints/erdos151-h13/checks/README.md#private-groups-at-seven-and-eight-blanks) checks the local costs, the cut and the exact changes in the census. Lean imports no enumeration of blank graphs or groups for these proofs.

## Tranche 60 · PARTIAL · Lean UNVERIFIED

[Sections 316–329](../../preprints/erdos151-h13/paper.md) remove 28 long-row combinations at 126 edges and 16 at 127. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §273. The [verification record](../../VERIFY-179.md#tranche-60-2026-12-27) lists the pending bakkie checks.

### Four Lean hypotheses after tranche 60

[RamseyPartitionTests](../MathProofs/Erdos151/RamseyPartitionTests.lean) gives `Erdos151.bound_from_partitions` for K₄-free hosts of order at least 63 satisfying H13. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterPartitions` | 1,453 scalar combinations in source, 1,436 with the external eight-blank exclusions. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Two partitions of the six marks

Write E = s + 2t + p − 68 for the excess, where s counts incidences, t blanks and p private vertices. A block groups the triples carrying a fixed three-mark label or its complement.

1. [RamseyTripleCells](../MathProofs/Erdos151/RamseyTripleCells.lean) and [RamseySideCover](../MathProofs/Erdos151/RamseySideCover.lean) bound the incidences by 36 on a single partition, or 44 when each label may use either of two partitions. [RamseySideCharge](../MathProofs/Erdos151/RamseySideCharge.lean) counts each blank on both sides, with a discount for contacts to triples. [RamseySideBudget](../MathProofs/Erdos151/RamseySideBudget.lean) bounds these contacts by ten when 5 ≤ t and 2t + p ≥ 32.
2. At (127,8), [RamseyTripleSpare](../MathProofs/Erdos151/RamseyTripleSpare.lean) reserves two missing degrees per triple. [RamseyPairedBlocks](../MathProofs/Erdos151/RamseyPairedBlocks.lean) forces two blocks with both sides occupied. [RamseyTwoPartitions](../MathProofs/Erdos151/RamseyTwoPartitions.lean) requires at least t + 6 contacts, excluding the case.
3. At (126,7), [RamseySixSeven](../MathProofs/Erdos151/RamseySixSeven.lean) excludes degree five. [RamseyEightSixes](../MathProofs/Erdos151/RamseyEightSixes.lean) and [RamseySevenExcess](../MathProofs/Erdos151/RamseySevenExcess.lean) force at least six edges among the seven triples. [RamseySmallBlock](../MathProofs/Erdos151/RamseySmallBlock.lean) and [RamseyBlockSplit](../MathProofs/Erdos151/RamseyBlockSplit.lean) then allow at most two blocks.
4. [RamseyMissedSeven](../MathProofs/Erdos151/RamseyMissedSeven.lean) bounds s by 44 and p by 15 if a double misses the triples. [RamseyBlockContacts](../MathProofs/Erdos151/RamseyBlockContacts.lean) bounds the size of each block when p ≥ 16 and the contact budget applies. [RamseySevenLimit](../MathProofs/Erdos151/RamseySevenLimit.lean) leaves only s = 44 or (t,p,s) = (7,18,43).
5. `MarkSums.partition_pass` and `SparseAfterPartitions.reduce` supply the two restrictions to the [previous test](../MathProofs/Erdos151/RamseyDeficientBlanks.lean). The [replay](../../preprints/erdos151-h13/checks/README.md#two-partitions-of-the-six-marks) checks the arithmetic and the change in the surviving sets.

## Tranche 59 · PARTIAL · Lean UNVERIFIED

[Sections 306–315](../../preprints/erdos151-h13/paper.md) narrow the long-row combinations at 39 incidences. At 127 or 128 edges, five blanks require twenty or twenty-one private vertices. At 127 edges, four blanks allow at most twenty-three. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs cover §273. The [verification record](../../VERIFY-179.md#tranche-59-2026-12-27) lists the pending bakkie checks.

### Four Lean hypotheses after tranche 59

[RamseyDeficientBlanks](../MathProofs/Erdos151/RamseyDeficientBlanks.lean) gives `Erdos151.bound_from_deficient_blanks` for K₄-free hosts of order at least 63 satisfying H13. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterDeficientBlanks` | 1,497 scalar combinations in source, 1,478 with the external eight-blank exclusions. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Neighbors of degree below eight

1. [RamseyFivePacking](../MathProofs/Erdos151/RamseyFivePacking.lean) counts the disjoint neighborhoods of vertices of degree five and the deficits of unmatched centers. [RamseyBlankDeficit](../MathProofs/Erdos151/RamseyBlankDeficit.lean) counts the missing degrees outside the positive support and the contacts from blanks to deficient neighbors.
2. [RamseyThreeSurplus](../MathProofs/Erdos151/RamseyThreeSurplus.lean) compares these bounds with the weight after deleting a four-mark vertex or counting walks between three triples. This removes (4,24,39) at 127 edges and (5,22,39) at 127 and 128.
3. [RamseyFiveBlankEdges](../MathProofs/Erdos151/RamseyFiveBlankEdges.lean) uses a private group of four to show that the five blanks span at most five edges. For ten doubles, [RamseyTenReserve](../MathProofs/Erdos151/RamseyTenReserve.lean) bounds the ambient degree sum on their support and forces exactly nineteen internal edges.
4. [RamseyMissedBlanks](../MathProofs/Erdos151/RamseyMissedBlanks.lean) proves that the blanks missed by a repeated pair are independent when both copies exhaust the load. Their complementary pair must also be independent. [RamseyTenPairs](../MathProofs/Erdos151/RamseyTenPairs.lean) forces an extra contact on one row and uses [the distinct-label bound](../MathProofs/Erdos151/RamseyDistinctDoubles.lean) to exclude (5,19,39) at 127 and 128 edges.
5. `MarkSums.deficient39` combines these restrictions. `SparseAfterDeficientBlanks.reduce` supplies them to the previous test. The [replay](../../preprints/erdos151-h13/checks/README.md#degree-deficits-at-39-incidences) checks both reductions and the exact remaining sets.

## Tranche 58 · PARTIAL · Lean UNVERIFIED

[Sections 298–305](../../preprints/erdos151-h13/paper.md) show that every passing long layer with six or more blanks needs at least forty incidences. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. The [verification record](../../VERIFY-179.md#tranche-58-2026-12-27) lists the pending bakkie checks. Both PDFs still cover §273.

### Four Lean hypotheses after tranche 58

[RamseySixFloor](../MathProofs/Erdos151/RamseySixFloor.lean) gives `Erdos151.bound_from_six_floor` for K₄-free hosts of order at least 63 satisfying H13. All four hypotheses and general Erdős #151 remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterSixFloor` | 1,502 scalar combinations in source, 1,483 with the external eight-blank exclusions. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Eleven units of positive weight

1. [RamseySixBlanks39](../MathProofs/Erdos151/RamseySixBlanks39.lean) supplies `six_ledger` and the previous bound on singleton labels. The ordered weight is at least 44. [RamseyRepeatCharge](../MathProofs/Erdos151/RamseyRepeatCharge.lean) retains the private count p in `repeat_cost`. A repeated double requires weight at least 30 + p before degree charges.
2. For distinct doubles, [RamseyPairFrequency](../MathProofs/Erdos151/RamseyPairFrequency.lean) bounds the number of ordered pairs of disjoint labels by counting common marks. [RamseyPairWalks](../MathProofs/Erdos151/RamseyPairWalks.lean) pairs up complementary labels in a neighborhood. [RamseyDistinctDoubles](../MathProofs/Erdos151/RamseyDistinctDoubles.lean) counts these walks and edges together. For d doubles of ordered mass m, it gives 3m + 7d ≤ d² + 72. With nine distinct doubles and one triple the resulting ordered weight bound is 42. The separate matching replay gives 40.
3. For repetitions, [RamseyInternalReserve](../MathProofs/Erdos151/RamseyInternalReserve.lean) keeps the ambient degree deficit of each neighbor and the slack at internal degrees below four. [RamseyOneTripleSide](../MathProofs/Erdos151/RamseyOneTripleSide.lean) applies the sum at a triple and its neighbors.
4. [RamseyElevenWeight](../MathProofs/Erdos151/RamseyElevenWeight.lean) handles eleven doubles or nine doubles with one triple. `MarkSums.long40_of_six` combines this with the earlier bounds at seven and eight blanks. `SparseAfterSixFloor.reduce` supplies the stronger condition to the previous test. The [replay](../../preprints/erdos151-h13/checks/README.md#six-blanks-force-forty-incidences) checks the arithmetic independently.

## Tranche 57 · PARTIAL · Lean UNVERIFIED

[Sections 290–297](../../preprints/erdos151-h13/paper.md) prove that six blanks and 39 incidences force at most eighteen private vertices in a passing long layer. The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs still cover §273. The [verification record](../../VERIFY-179.md#tranche-57-2026-12-27) lists the pending bakkie checks.

### Four Lean hypotheses after tranche 57

[RamseySixBlanks39](../MathProofs/Erdos151/RamseySixBlanks39.lean) gives `Erdos151.bound_from_six_blanks` for K₄-free hosts of order at least 63 satisfying H13. All four hypotheses and the general problem remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterSixBlanks` | 1,510 scalar combinations in source, 1,491 with the external eight-blank exclusions. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### From blank contacts to a bound on the private count

1. [RamseyBlankBalance](../MathProofs/Erdos151/RamseyBlankBalance.lean) keeps the exact contribution of blank edges. [RamseySharedPair](../MathProofs/Erdos151/RamseySharedPair.lean) bounds the two private groups and the blanks missed by two copies of a pair. [RamseyRepeatCharge](../MathProofs/Erdos151/RamseyRepeatCharge.lean) combines these counts when there are nineteen private vertices. Repetition raises the ordered weight floor from 46 to 50 before the degree charges.
2. [RamseyQuadSlots](../MathProofs/Erdos151/RamseyQuadSlots.lean) gives a general deletion bound. At weight eleven a quad would leave too little weight, so the nine positive vertices comprise two triples and seven doubles.
3. [RamseyDoubleSides](../MathProofs/Erdos151/RamseyDoubleSides.lean) counts edges into the two neighborhoods in the doubles. [RamseySeparateTriples](../MathProofs/Erdos151/RamseySeparateTriples.lean) excludes nonadjacent triples, bounding the degree at any double in both neighborhoods. For adjacent triples, [RamseyNeutralDouble](../MathProofs/Erdos151/RamseyNeutralDouble.lean) bounds the neighbors of a double outside both sets when the double labels are distinct. [RamseyJoinedTriples](../MathProofs/Erdos151/RamseyJoinedTriples.lean) compares that bound and the alternative with repetition.
4. [RamseyTwoTriples](../MathProofs/Erdos151/RamseyTwoTriples.lean) applies the two cases using [opposite marks](../MathProofs/Erdos151/RamseyTripleSlots.lean). `MarkSums.six_blanks39` strengthens `private39`. The reduction `SparseAfterSixBlanks.reduce` supplies the new bound to the previous test. The [Python replay](../../preprints/erdos151-h13/checks/README.md#two-triples-and-seven-doubles) is independent of the Lean proof.

## Tranche 56 · PARTIAL · Lean UNVERIFIED

The [new argument](../../preprints/erdos151-h13/paper.md) in §§282–289 concerns the long test. It excludes 2t + p = 32 when the degree sum is 252 and the incidence sum is 40. The unconditional kernel-checked K₄-free range at H(n) = 13 still begins at 65. The order-free argument and two-small-vertex extension remain written. Both PDFs through §273 await rebuilding. See the [verification record](../../VERIFY-179.md#tranche-56-2026-12-27) for pending bakkie checks.

### Four Lean hypotheses after tranche 56

[RamseyFortySlots](../MathProofs/Erdos151/RamseyFortySlots.lean) gives `Erdos151.bound_from_forty_slots` for a K₄-free host of order at least 63 satisfying H13. All four hypotheses below and the general problem remain open.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Both searches in §255 with the three-pocket inequality supplied. |
| 126–130, long | `MarkSums.SparseAfterSlots` | 1,514 scalar combinations in source, 1,495 with the external eight-blank exclusions. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### Excluding four extra units of weight

1. [RamseyMarkSlots](../MathProofs/Erdos151/RamseyMarkSlots.lean) sums the private group and positive neighbor counts over all marks absent from one label. [RamseyQuadSlots](../MathProofs/Erdos151/RamseyQuadSlots.lean) uses that sum on the two marks opposite a quad and the affine contact bound on its four marks. Deleting the quad then gives too little ordered weight.
2. With four triples and two or three doubles, [RamseyTripleSlots](../MathProofs/Erdos151/RamseyTripleSlots.lean) bounds each triple's degree in the support. At twelve contacts every triple has three. Adjacent triples then use complementary marks, forcing a matching.
3. For larger supports [RamseyFourMoments](../MathProofs/Erdos151/RamseyFourMoments.lean) counts walks between triples. [RamseyExteriorWalk](../MathProofs/Erdos151/RamseyExteriorWalk.lean) uses the actual degree at the end of each crossing edge. With M the internal degree sum on the u positive vertices and Q the sum of their degrees above five, it gives 6M ≤ 18 + 8u + uQ.
4. [RamseyFourBudget](../MathProofs/Erdos151/RamseyFourBudget.lean) compares these bounds with the gain from restoration. `MarkSums.forty_slots` supplies the restriction to `SparseAfterSlots.reduce`. The [Python replays](../../preprints/erdos151-h13/checks/README.md#four-units-and-opposite-marks) check the arithmetic separately.

## Tranche 54 · PARTIAL · Lean UNVERIFIED

The last kernel-checked unconditional K₄-free range at H(n) = 13 starts at 65. The order-free argument and two-small-vertex extension remain written. The PDFs cover §273. The sources through §281 await coordinator builds. The [verification record](../../VERIFY-179.md#tranche-54-2026-12-27) identifies the earlier diagnostics and the targets for bakkie.

### Four Lean hypotheses after tranche 54

[RamseyPocketGapTest](../MathProofs/Erdos151/RamseyPocketGapTest.lean) gives `Erdos151.bound_from_pocket_gap` for orders at least 63, assuming a K₄-free host, H13 and the four tests below. All four and the general problem remain open. The [Python checks](../../preprints/erdos151-h13/checks/README.md#adjacent-leaves-and-five-triples) provide independent arithmetic and finite searches.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `GapPocketTest` | Exclude the two local cuts of §255 with the gap inequality supplied for all four triples. |
| 126–130, long | `MarkSums.SparseAfterFortyCost` | 1,519 scalar combinations in source, 1,499 with the external eight-blank exclusions. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 after earlier external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### The pocket gap

1. [RamseyPocketTriple](../MathProofs/Erdos151/RamseyPocketTriple.lean) gives minimum degree two on the twelve vertices. [RamseyPocketCost](../MathProofs/Erdos151/RamseyPocketCost.lean) charges the neighbors of two pair vertices last when they use at most two contacts together. This handles four contacts and concentrated fifth contacts.
2. In the remaining split 2,2,1, [RamseyPocketLeaves](../MathProofs/Erdos151/RamseyPocketLeaves.lean) finds adjacent leaves in a seven of cap three with at most six edges. Each leaf meets both marked pairs, so [RamseyPocketTraces](../MathProofs/Erdos151/RamseyPocketTraces.lean) puts both leaves in the same pocket. The proof needs no cycle classification.
3. [RamseyPocketGap](../MathProofs/Erdos151/RamseyPocketGap.lean) gives `Frozen.PairShape.triple_gap`. Its left side is 48 since mass counts both orientations. `GapPocketTest.reduce` supplies the inequality to both searches. Their enumeration and final rejections still require formalization.

### The long test at forty

1. [RamseySlopeNine](../MathProofs/Erdos151/RamseySlopeNine.lean) separates the order of the two deletions from the sum over omitted pairs. [RamseyTallPairs](../MathProofs/Erdos151/RamseyTallPairs.lean) allows one lost edge through 41 incidences. [RamseyTallContacts](../MathProofs/Erdos151/RamseyTallContacts.lean) retains every additional contact required by a full private group.
2. [RamseySupportCost](../MathProofs/Erdos151/RamseySupportCost.lean) counts degree-five vertices throughout the residual. With five extra units above the support size, the lower bounds on ordered weight are 61, 72 and 77. The first exceeds the upper bound of 60. The other two exclude four marks, forcing five triples.
3. [RamseyFiveTriples](../MathProofs/Erdos151/RamseyFiveTriples.lean) bounds the edge count among these triples by five. The upper bounds 68 and 76 contradict the other two lower bounds. [RamseyFortyBudget](../MathProofs/Erdos151/RamseyFortyBudget.lean) gives `MarkSums.forty_private`, namely 2t + p ≤ 32 at 126 edges and forty incidences. [RamseyFortyTest](../MathProofs/Erdos151/RamseyFortyTest.lean) applies this to the long hypothesis.

## Tranche 53 · PARTIAL · Lean UNVERIFIED

The last kernel-checked unconditional K₄-free result at H(n) = 13 starts at 65. The order-free proof and two-small-vertex extension remain written. The coordinator PDFs cover §265. The sources through §273 await both rebuilds. The [verification record](../../VERIFY-179.md#tranche-53-2026-12-27) lists the four earlier diagnostics, fresh targets and pending axiom checks.

### Four Lean hypotheses after tranche 53

[RamseyForty126](../MathProofs/Erdos151/RamseyForty126.lean) gives `Erdos151.bound_from_forty126` for orders at least 63 under the same host assumptions as `bound_from_blocks`. [External computations](../../preprints/erdos151-h13/checks/README.md#opposite-cuts-and-forty-incidences) supply no Lean hypotheses.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `SmallPocketTest` | Exclude the two local cuts of §255. Both searches remain external. |
| 126–130, long | `MarkSums.SparseAfterForty` | 1,522 scalar combinations in source, 1,502 with the external eight-blank exclusions. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 after earlier external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

### The short hypothesis

1. [RamseyPocketExchange](../MathProofs/Erdos151/RamseyPocketExchange.lean) names the five positions by the five other marks. `Frozen.Rows.exchange_thin` proves triangle freedom and cap eight via the mark inequality on an independent set of outsiders.
2. [RamseyOppositePockets](../MathProofs/Erdos151/RamseyOppositePockets.lean) uses a second mark on a row member to force two degree-seven deletions with disjoint neighborhoods. The argument needs only nonempty labels, a five-element row and domination in addition to `Frozen.Rows`.
3. [RamseyPocketBalance](../MathProofs/Erdos151/RamseyPocketBalance.lean) counts the edges of the two cuts on their common outsiders. `Frozen.one_small_cut` gives a cut through 79 edges or one at 80 with an independent seven containing every pair vertex. [RamseySmallPocketTest](../MathProofs/Erdos151/RamseySmallPocketTest.lean) uses this to reduce `PairPocketTest` to a statement about `PairShape` in a single graph. The direct gap proof in §§268–269 remains written only.

### The long hypothesis

[RamseyDoubleWalk](../MathProofs/Erdos151/RamseyDoubleWalk.lean) reuses the vertex estimate in [RamseySingleTriple](../MathProofs/Erdos151/RamseySingleTriple.lean). With all positive weights equal to one, the gain and the internal walk bound force at least eight units of deficit from degree seven on the doubles. [RamseyOutsideDoubles](../MathProofs/Erdos151/RamseyOutsideDoubles.lean) then excludes degree five and sums the deletion floors over all other vertices. With u doubles of degree sum S and internal degree sum M this gives 2M + 45u ≤ 18 + 8S. The gain bounds contradict it. `MarkSums.long40_at126` removes the four remaining long cases at 126 edges and 39 incidences. The general problem remains open.

## Tranche 52 · PARTIAL · Lean UNVERIFIED

The last kernel-checked unconditional K₄-free range at H(n) = 13 starts at 65. The argument without an order restriction remains a written proof. The coordinator later rebuilt both PDFs through §265. The [verification record](../../VERIFY-179.md#tranche-52-2026-12-27) covers the type mismatch and the three memory reports. The effect of the repairs awaits bakkie.

### Source repairs

[RamseyTightRows](../MathProofs/Erdos151/RamseyTightRows.lean) handles the two alternatives in `bound_from_remaining_cuts` separately. [RamseyCutCatalogue](../MathProofs/Erdos151/RamseyCutCatalogue.lean) proves `recordsValid_step` for an initial segment of a suffix and its remaining tail. The new `record_chunk_of_valid` restricts whole-list validity to each interval. The three generated modules now check 246 tuple intervals and 86 numbering batches, each with at most eight records. Every original numbering is retained.

### Four Lean hypotheses after tranche 52

[RamseyBlockTests](../MathProofs/Erdos151/RamseyBlockTests.lean) gives `Erdos151.bound_from_blocks` for orders at least 63. It reduces to the previous conditional theorem `bound_from_pockets`. The [Python checks](../../preprints/erdos151-h13/checks/README.md#numbering-batches-and-eight-blanks) supply no hypothesis to Lean.

| Edges | Required test | Remaining scope |
| --- | --- | --- |
| 126–130, short | `PairPocketTest` | Excluded externally. The opposite deletion and finite enumeration remain outside Lean. |
| 126–130, long | `MarkSums.SparseAfterBlocks` | 1,526 scalar combinations in the source reduction, 1,506 with the eight-blank exclusion. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed, 28 with earlier external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed. |

[RamseyPocketPairs](../MathProofs/Erdos151/RamseyPocketPairs.lean) adds `Frozen.SevenCut.pair_shape`. In a degree-seven cut the six outsiders beyond the four pockets realize the six center pairs exactly once. `PairShape.matching` supplies Hall's matching between pockets. `PairShape.triple`, `opposite` and `triple_contacts` give independence cap six on the fifteen vertices of each triple, a contact to each opposite pocket and at least four contacts in total.

The long-row implication uses the following chain.

1. [RamseyTripleNeighbors](../MathProofs/Erdos151/RamseyTripleNeighbors.lean) uses the equality degrees of §247. At each of the three limiting excesses every vertex sees a triple, and every vertex carrying at least two marks sees two triples.
2. [RamseyTripleClasses](../MathProofs/Erdos151/RamseyTripleClasses.lean) forces two complete bipartite blocks with sides of size two. [RamseyTripleExterior](../MathProofs/Erdos151/RamseyTripleExterior.lean) shows that each double lies in a side of each partition. Two sets of order at most 13 cover the 26 nontriples, forcing every blank to meet both blocks.
3. [RamseyTripleCells](../MathProofs/Erdos151/RamseyTripleCells.lean) sums the six row lengths by intersections of the two partitions. [RamseySixBlanks](../MathProofs/Erdos151/RamseySixBlanks.lean) bounds the contacts left for positive labels after paying for twenty singletons.
4. [RamseyTripleBlocks](../MathProofs/Erdos151/RamseyTripleBlocks.lean) gives `MarkSums.TripleBlocks.not_extreme` from `Frozen.Rows` alone. The contradiction in §§258–259 removes 23, four and six combinations at 126, 127 and 128 edges. The remaining counts are necessary conditions. The general problem remains open.

## Tranche 51 · PARTIAL · Lean UNVERIFIED

The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The order-free argument is written. The coordinator later rebuilt both PDFs through §255. See the [verification record](../../VERIFY-179.md#tranche-51-2026-12-27) for the three reported memory kills and the requested fresh targets. No bakkie result is claimed here.

### Exact searches and the sharp bound

[RamseyCutTo44From15](../MathProofs/Erdos151/RamseyCutTo44From15.lean), [RamseyCutTo51From15](../MathProofs/Erdos151/RamseyCutTo51From15.lean) and [RamseyCutTo52From16](../MathProofs/Erdos151/RamseyCutTo52From16.lean) now use synchronous first-mask intervals, with the tuple decision separated from each numbering check. Each of the 19 original searches retains its numberings. The generated public branch statements are unchanged.

[RamseyExact22](../MathProofs/Erdos151/RamseyExact22.lean) uses the same interval proofs for the empty family at 59 edges and a singleton at 60. [RamseyTwentyTwo](../MathProofs/Erdos151/RamseyTwentyTwo.lean) proves the floor and the layout classification in the source. [RamseyActiveExamples](../MathProofs/Erdos151/RamseyActiveExamples.lean) supplies the existing witness. The signature bound excludes five rows over that witness. The resulting statements are `Thin.cut22_at_five` and `Thin.pair_five_cut`.

### Four Lean hypotheses after tranche 51

[RamseyPocketTests](../MathProofs/Erdos151/RamseyPocketTests.lean) gives `Erdos151.bound_from_pockets` for orders at least 63 under the same host assumptions as `bound_from_floor39`. The [independent checks](../../preprints/erdos151-h13/checks/README.md#four-pockets-and-the-order-22-minimum) do not supply any of its hypotheses to Lean.

| Edges | Required test | Extent of the argument |
| --- | --- | --- |
| 126–130, short | `PocketTest` | External exclusion in §§250–255. Formal reduction to the extra necessary conditions in `ShortShape`. |
| 126–130, long | `MarkSums.SparseAfterRounding` | 1,559 scalar combinations. The written block argument leaves 1,526. |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 31 listed combinations, 28 after earlier external exclusions. |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` | Three listed combinations. |

[RamseyShortPockets](../MathProofs/Erdos151/RamseyShortPockets.lean) counts single contacts after deleting a row member. It forces minimum degree seven on that row, a sum at most 39, and a deletion with four remaining degree-seven centers and four private vertices per center. At sum 38 one such cut has at most 79 edges. The opposite orientation calculation at 39 and the finite exclusions remain outside Lean.

[RamseyRounded](../MathProofs/Erdos151/RamseyRounded.lean) reuses `TripleWalks.by_middle` to sum the rounded bounds. Its excess bound at 126 edges removes eleven combinations. [RamseyExcessDegree](../MathProofs/Erdos151/RamseyExcessDegree.lean) supplies the equality-case degree constraints for the three cases in §247. Sections 248–249 use complementary labels and blank degrees to eliminate 33 further combinations on paper. The remaining counts do not establish realizability. The general problem stays open.

## Tranche 50 · PARTIAL · Lean UNVERIFIED

The last kernel-checked unconditional K₄-free range at H(n) = 13 begins at 65. The written proof removes the order restriction. The coordinator later rebuilt both PDFs through tranche 50. The [verification record](../../VERIFY-179.md#tranche-50-2026-12-27) lists the five code-137 failures, changes and outstanding bakkie checks.

### Partitioning the outer choice

[RamseyCutSearch](../MathProofs/Erdos151/RamseyCutSearch.lean) supplies `Between.join`, `Between.empty` and `mem_chunk`. The packed, ordinary and empty exact-budget proofs share the first-mask restriction and leave all compatible later rows available. [RamseyCutCatalogue](../MathProofs/Erdos151/RamseyCutCatalogue.lean) uses `record_chunk` to separate row enumeration from target validation. [RamseyBudgetRows](../MathProofs/Erdos151/RamseyBudgetRows.lean) gives `empty_budget_chunk` for both maximal and fully charged rows. The public conclusions about completions, numberings and survivors are unchanged.

### The minimum edge and incidence counts

* [RamseyDeletionCost](../MathProofs/Erdos151/RamseyDeletionCost.lean) now shares `cut_budget` with [RamseyRestorationGain](../MathProofs/Erdos151/RamseyRestorationGain.lean). At 126 edges the sum of minimum deletion surpluses is at most 18. At 39 incidences `gain126` then gives A ≥ 7t + 5p − 127 in the notation of §238.
* [RamseySingleTriple](../MathProofs/Erdos151/RamseySingleTriple.lean) applies `TripleWalks.edge_moment` with both endpoint sets equal to the positive support. Counting the degree of the unique triple with an extra coefficient gives `single_triple_walk`.
* [RamseyFloor39](../MathProofs/Erdos151/RamseyFloor39.lean) uses the two blank bounds to obtain `floor39` and `floor39_labels`. At 126 edges and 39 incidences the blank and singleton counts obey 2t + p = 29 and all labels have size at most two.

### Four open tests after tranche 50

The conditional theorem `Erdos151.bound_from_floor39` for orders at least 63 uses `SparseAfterFloor39.reduce` to recover the previous test. Only the long-row hypothesis changes.

| Edges | Required test |
| --- | --- |
| 126–130, short rows | `OrientedShortFrom 126` |
| 126–130, long rows | `MarkSums.SparseAfterFloor39` |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` |

The [external census](../../preprints/erdos151-h13/checks/README.md#intervals-and-the-126-edge-floor) leaves 495, 434, 332, 210 and 99 triples in the long test. At 131 and 132 edges the source lists retain 31 and three, or 28 and three with the additional external exclusions. Realizability and the general problem remain open.

## Tranche 49 · PARTIAL · Lean UNVERIFIED

At H(n) = 13 the last kernel-checked unconditional K₄-free range starts at n = 65. The order-free proof and the two-small-vertex extension are written. Both updated PDFs await coordinator builds. The [verification record](../../VERIFY-179.md#tranche-49-2026-12-26) gives the predecessor failure and fresh bakkie targets. [RamseyBlankPair](../MathProofs/Erdos151/RamseyBlankPair.lean) now supplies `[Fintype V]` for both uses of `edge_bounds` in `Thin.seven_pair`.

### Degree and contact bounds

* In [RamseyFourDeficit](../MathProofs/Erdos151/RamseyFourDeficit.lean), `quad_deficit` adds lower bounds over pairwise disjoint neighborhoods of four-mark vertices. Applying it below degree eight gives `quad_pass`. [RamseyDeletionCost](../MathProofs/Erdos151/RamseyDeletionCost.lean) uses it below degree seven with the raised edge floor in the closed deletion to obtain `deletion_pass`. Both use the residual degree sum as the first argument.
* [RamseySilentTriples](../MathProofs/Erdos151/RamseySilentTriples.lean) uses the saturated blank degree sum to exclude repeated triples at five blanks and 24 singletons. The positive vertices induce a matching. [RamseyFivePrivate](../MathProofs/Erdos151/RamseyFivePrivate.lean) applies the slope-nine and slope-ten restoration bounds in turn to get `five_private` for any incidence total in a long layer.
* [RamseyTripleWalks](../MathProofs/Erdos151/RamseyTripleWalks.lean) retains the charges saved by adjacent endpoints. Its `edge_moment` implies both the prior `second_moment` and the new `triple_links`. [RamseyTripleBound](../MathProofs/Erdos151/RamseyTripleBound.lean) supplies `support_profile` to both the seven-blank and smaller cases. [RamseyTripleContacts](../MathProofs/Erdos151/RamseyTripleContacts.lean) separates the edges among doubles and proves `two_doubles`.
* [RamseyPrivate39](../MathProofs/Erdos151/RamseyPrivate39.lean) combines the walk upper bound with the contact lower bound in `private39`. At 39 incidences five blanks allow at most 22 singletons and six allow at most 19. [RamseyFiveContacts](../MathProofs/Erdos151/RamseyFiveContacts.lean) gives the common row bound and [RamseyLowLoad](../MathProofs/Erdos151/RamseyLowLoad.lean) handles a possible four-mark label.

### Four open tests after tranche 49

[RamseySparseEight](../MathProofs/Erdos151/RamseySparseEight.lean) defines `SparseWithMass`, with `SparseWith` as its specialization for constraints independent of mass. [RamseySparseDeficit](../MathProofs/Erdos151/RamseySparseDeficit.lean) gives `SparseAfterDeficit.reduce` back to `SparseAfterSeven`. The conditional theorem `Erdos151.bound_from_sparse_deficit` at orders at least 63 still requires all four tests.

| Edges | Required test |
| --- | --- |
| 126–130, short rows | `OrientedShortFrom 126` |
| 126–130, long rows | `MarkSums.SparseAfterDeficit` |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` |

The [external counts](../../preprints/erdos151-h13/checks/README.md#degree-deficits-and-triple-contacts) leave 504, 434, 332, 210 and 99 scalar triples in the long-row test. The endpoint lists still contain 31 and three candidates in source, or 28 and three with the additional external exclusions. The general problem remains open.

## Tranche 48 · PARTIAL · Lean UNVERIFIED

The last kernel-checked unconditional K₄-free range at H(n) = 13 starts at n = 65. The order-free argument and the extension to two small vertices are written. The [verification record](../../VERIFY-179.md#tranche-48-2026-12-26) covers the predecessor failure at `ea1245316151`. In [RamseyCutCatalogue](../MathProofs/Erdos151/RamseyCutCatalogue.lean), `coversCuts_of_screen` now simplifies the reflexive comparison and uses the validated record directly. A fresh build on bakkie is pending.

### Walks from triples

* [RamseyLong39](../MathProofs/Erdos151/RamseyLong39.lean) retains two units in the lower bound per degree-six triple and six per four-mark vertex. [RamseySevenCharge](../MathProofs/Erdos151/RamseySevenCharge.lean) excludes a four-mark label at the required weight and reduces the rest to doubles and triples.
* [RamseyOutsideIncidence](../MathProofs/Erdos151/RamseyOutsideIncidence.lean) gives `Thin.low_mass` at any support size u. [RamseyTripleWalks](../MathProofs/Erdos151/RamseyTripleWalks.lean) bounds length-two walks from triples to triples and to the entire positive support. [RamseyTripleBound](../MathProofs/Erdos151/RamseyTripleBound.lean) combines both bounds with the internal degree sum and expands the ordered weight.
* In [RamseySparseSeven](../MathProofs/Erdos151/RamseySparseSeven.lean) the resulting `long40_of_seven` and the previous `long40_of_eight` imply `long40_of_many`. A passing layer with six long rows and at least seven blanks has at least forty incidences. This uses no exact residual edge count.

### Singleton labels

[RamseyBlankPair](../MathProofs/Erdos151/RamseyBlankPair.lean) gives `Thin.seven_pair` for any triangle-free seven-set of independence cap three. In [RamseySevenCost](../MathProofs/Erdos151/RamseySevenCost.lean), two missed blanks force internal mass at least sixteen. The resulting `Rows.seven_private` gives p ≤ 19. The older `seven_hits` interface follows by contradiction.

[RamseyContact](../MathProofs/Erdos151/RamseyContact.lean) counts the reserved row on a chosen set of vertices. [RamseyEightPrivate](../MathProofs/Erdos151/RamseyEightPrivate.lean) counts contacts again on the degree-two blanks and proves `Rows.eight_private`, giving p ≤ 16. Both private bounds use `Rows` and `CoversBlanks` alone.

### Four open tests after tranche 48

[RamseySparseEight](../MathProofs/Erdos151/RamseySparseEight.lean) factors the earlier reduction through `SparseWith` for a condition on (t,p,s). The new `SparseAfterSeven.reduce` recovers `DeepSparse` using all three restrictions. The conditional theorem `Erdos151.bound_from_sparse_seven` for orders at least 63 has the following inputs in addition to the graph, order and H hypotheses.

| Edges | Required test |
| --- | --- |
| 126–130, short rows | `OrientedShortFrom 126` |
| 126–130, long rows | `MarkSums.SparseAfterSeven` |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` |

The [external counts](../../preprints/erdos151-h13/checks/README.md#walks-and-singleton-counts) leave 570, 482, 358, 222 and 105 scalar triples in the long-row test. At the endpoints the unverified Lean lists still have 31 and three candidates, or 28 and three with additional external exclusions. General Erdős #151 remains open.

## Tranche 47 · PARTIAL · Lean UNVERIFIED

The [verification record](../../VERIFY-179.md#tranche-47-2026-12-26) gives the failed bakkie run at `c7d2cedf6000`, the six exit-137 modules and the coordinator queue. At H(n) = 13 the last kernel-checked unconditional K₄-free range starts at n = 65. The order-free source through Main remains UNVERIFIED.

### Coverage of rooted cuts

* [RamseyFocusedRows](../MathProofs/Erdos151/RamseyFocusedRows.lean) proves `checkIntervals_sound` by taking the offset b − l above the cut floor l. Both `ordinary_of_bounds` and [split_root](../MathProofs/Erdos151/RamseyTightRows.lean) use it before opening the classical scope.
* In [RamseyCutSearch](../MathProofs/Erdos151/RamseyCutSearch.lean), `mem_screened` sends every genuine completion to the search using a subset of independent sets. [RamseyCutCatalogue](../MathProofs/Erdos151/RamseyCutCatalogue.lean) supplies `coversCuts_of_screen`. Check the projected list of rows once, then each numbering separately from the row search. The four large final branches still supply the same `coversCuts` results.
* [RamseyPackedCuts](../MathProofs/Erdos151/RamseyPackedCuts.lean) expresses `Verified` as coverage of every completion by a numbering. `Verified.cons` accepts the old single list. For large inputs `verify_chunk` filters just the first choice, `NumberedBetween.join` joins adjacent ranges and `Verified.consChunks` requires coverage from zero to the unbounded end. The unrestricted tail allows repeated masks. The four split modules retain the same family, branch and coverage statements.

### A smaller long-row test

[RamseyBlankBalance](../MathProofs/Erdos151/RamseyBlankBalance.lean) charges contacts from both orientations. `balanced_ledger` keeps the blank mass, reducing the ordered allowance from 16 to 12 at eight blanks. In [RamseyEightSides](../MathProofs/Erdos151/RamseyEightSides.lean), `Heavy.small_side` bounds each side of the positive support by four. This uses `LowPairs.common` and the weighted total forced by the new allowance.

[RamseySparseEight](../MathProofs/Erdos151/RamseySparseEight.lean) imports the endpoint result in [RamseyPairLoad](../MathProofs/Erdos151/RamseyPairLoad.lean). Its `long40_of_eight` needs neither an exact edge count nor a separate scalar inventory hypothesis. `SparseAfterEight.reduce` recovers `DeepSparse` by checking the extra condition whenever a long layer passes. The conditional theorem `Erdos151.bound_from_sparse_eight` needs the following **four open tests**.

| Edges | Required test |
| --- | --- |
| 126–130, short rows | `OrientedShortFrom 126` |
| 126–130, long rows | `MarkSums.SparseAfterEight` |
| 131 | `MarkSums.EndpointTest 131 MarkSums.pairLoad131` |
| 132 | `MarkSums.EndpointTest 132 MarkSums.deep132` |

The external long-row counts at 126 through 130 edges become 598, 504, 374, 232 and 109. The endpoints still have 31 and three candidates in Lean source, 28 and three after the additional external exclusions. See the [checks](../../preprints/erdos151-h13/checks/README.md#screened-cuts-and-eight-blanks). General Erdős #151 remains open.

## Tranche 46 · PARTIAL · Lean UNVERIFIED

The [verification record](../../VERIFY-179.md#tranche-46-2026-12-26) gives the bakkie failure at `5308a14624b6`, the source changes at all 16 reported sites, and four targets for the next build. The last kernel-checked unconditional range for K₄-free hosts at H(n) = 13 starts at 65. The written proof and Lean sources below use H(n) ≥ 13 and have no order hypothesis. The saving is fixed at thirteen.

### A common restoration lemma

* [CliqueBlocks](../MathProofs/Erdos151/CliqueBlocks.lean) supplies `BlockChoice` and `HasReduction.restore_block`. Select original edges incident to a set B. Every selected edge must stay lone even with all original edges off B present. Every original nonsingleton maximal clique touching B must contain such an edge. Adding the selected edges preserves old lone edges, since no new triangle is created.
* [CliqueLinks](../MathProofs/Erdos151/CliqueLinks.lean) proves `HasReduction.of_blocks` by minimizing the induced vertex set in a counterexample. The type V is unchanged. [CliqueSpokes](../MathProofs/Erdos151/CliqueSpokes.lean) recovers singleton restoration by `LinkChoice.block`.
* [RamseyCliqueLinks](../MathProofs/Erdos151/RamseyCliqueLinks.lean) proves `outside_pair`. In an undetermined four-clique Q, at live degree at most six, failure of the test at (x,y) forces three live outsiders at x. Just one sees y. The other two form an edge. [RamseySmallCenter](../MathProofs/Erdos151/RamseySmallCenter.lean) packages this fact as `SmallCenter.pair`, finds a member of Q missed by that contact and proves monotonicity of the live link under induced restriction.

### Two different sizes of B

[Main](../MathProofs/Erdos151/Main.lean) imports [RamseyLiveSix](../MathProofs/Erdos151/RamseyLiveSix.lean). In §§204–207 take B = Q and split Q into two pairs. [RamseyFourSplit](../MathProofs/Erdos151/RamseyFourSplit.lean) chooses an outsider at each vertex. [RamseyFourRestore](../MathProofs/Erdos151/RamseyFourRestore.lean) proves that the crossing edges and the four spokes together with original lone edges suffice. This gives `bound_of_four_split` and `bound_of_live_six`. The classification of exceptional links in §§200–203 remains a separate written proof.

The stronger [RamseyTwoCenters](../MathProofs/Erdos151/RamseyTwoCenters.lean) is a separate target. In §§208–212 take B = {x,y}. [CliqueTwo](../MathProofs/Erdos151/CliqueTwo.lean) proves `SideChoice.block` for two independent sets. [RamseyTwoLinks](../MathProofs/Erdos151/RamseyTwoLinks.lean) constructs these sets according to which vertices the common outsider misses. Only x,y need the degree bound.

```lean
theorem Erdos151.bound_of_two_live_six {V : Type*} [Fintype V] (G : SimpleGraph V)
    (low : ∀ Q : Finset V, G.IsNClique 4 Q → ¬ Erdos151.Determined G Q →
      ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ (Erdos151.liveLink G Finset.univ x).card ≤ 6 ∧
        (Erdos151.liveLink G Finset.univ y).card ≤ 6)
    (h : Erdos151.Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Erdos151.Transversal G T
```

The more general `bound_of_two_centers` also accepts an ordered pair satisfying `MissedIndependent` on any undetermined four-clique in place of the two degree bounds. The [local checks](../../preprints/erdos151-h13/checks/README.md#cut-tables-and-block-restoration) include a separating example. The [four alternative tests](#ramseypairload-and-the-four-open-tests) and general Erdős #151 remain open. Earlier entries describe the source at each checkpoint.

## Tranche 45 · PARTIAL · Lean UNVERIFIED

The [verification record](../../VERIFY-179.md#tranche-45-2026-12-26) lists the coordinator's successful build at `41dd5b048187` and the separate queue for this tranche. The last kernel-checked unconditional range for K₄-free hosts at H(n) = 13 still starts at 65. The two new roots serve different purposes.

### Main and the host theorem

[Main](../MathProofs/Erdos151/Main.lean) now imports [RamseyCliqueLinks](../MathProofs/Erdos151/RamseyCliqueLinks.lean), including the order-free `bound_h13`. The following statement uses only the lower bound H(n) ≥ 13. No layer test is required.

```lean
theorem Erdos151.bound_of_live_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    (low : ∀ Q : Finset V, G.IsNClique 4 Q →
      ∃ x ∈ Q, (Erdos151.liveLink G Finset.univ x).card ≤ 5)
    (h : Erdos151.Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Erdos151.Transversal G T
```

1. [CliqueReduction](../MathProofs/Erdos151/CliqueReduction.lean) names the local predicate `Determined` and the spanning conclusion `HasReduction`. Both edge deletion and vertex restoration now use `HasReduction.transfer` for an arbitrary target k.
2. [CliqueSpokes](../MathProofs/Erdos151/CliqueSpokes.lean) defines `LinkChoice` by testing original maximal cliques through a center x. Restricting the chosen set to neighbors of x gives an independent set meeting every maximal clique of the link. `HasReduction.restore` isolates x by an induced restriction, then uses `spokes` to restore only lone edges. `LinkChoice.of_pair` uses the neighbors of x missing y.
3. [CliqueLinks](../MathProofs/Erdos151/CliqueLinks.lean) proves `HasReduction.of_induced` by minimizing the set of vertices still in use. The vertex type never changes. Both halves of `PairOrLink` survive induced restriction, giving `PairOrLink.reduce`. The more general `bound_of_link_choices` in Main uses `transversal_of_neighborhood` whenever a degree exceeds twelve.
4. In [RamseyCliqueLinks](../MathProofs/Erdos151/RamseyCliqueLinks.lean), `partner_of_low` and `PairOrLink.of_low` apply only to undetermined four-cliques. A vertex of live degree six in a unique four-clique also works. Combine with `bound_of_pair_or_link` to mix the conditions. See [§§196–199](../../preprints/erdos151-h13/paper.md). The degree-six result for **all** four-clique vertices in §§200–203 has a written proof and finite checks only.

### RamseyPairLoad and the four open tests

* [RamseyBlankCharge](../MathProofs/Erdos151/RamseyBlankCharge.lean) separates the directed sum in `MarkSums.contact_ledger` from its old consequence `contact_bound`. [RamseyFiveContacts](../MathProofs/Erdos151/RamseyFiveContacts.lean) sums contacts by marks. For five blanks each row needs at least its private size plus two contacts.
* In [RamseyLowPairs](../MathProofs/Erdos151/RamseyLowPairs.lean), `MarkSums.LowPairs.common` applies `Thin.second_bound` with the cutoff 23. Two degree-six vertices have at most two common neighbors, and a degree-six and a degree-seven vertex have at most three. `four_cost`, `path_cost` and `three_cost` bound the ordered weight by 42 on three triples and four doubles.
* [RamseyLowLoad](../MathProofs/Erdos151/RamseyLowLoad.lean) supplies the alternative at a four-mark label and proves `MarkSums.low_load22`. [RamseyPairLoad](../MathProofs/Erdos151/RamseyPairLoad.lean) combines it with the 44 required by the new contact bound and the fifteen restorations. `no_five22`, `pair_load_size`, `listed_pair_load` and `reduce_pair_load` implement §§188–191.

The separate `Erdos151.bound_from_pair_load_tests` assumes a K₄-free host, H(n) = 13, n ≥ 63 and **all four** hypotheses below. As before the triple coordinates count blanks, private vertices and mark incidences.

| Open hypothesis | Edges | Restriction |
| --- | --- | --- |
| `OrientedShortFrom 126` | 126–130 | Oriented short rows |
| `MarkSums.DeepSparse` | 126–130 | Long rows, at least 39 incidences |
| `MarkSums.EndpointTest 131 MarkSums.pairLoad131` | 131 | 31 triples, distributed 1, 3, 6, 9, 9, 3 by blank count |
| `MarkSums.EndpointTest 132 MarkSums.deep132` | 132 | (2,24,40), (3,23,39), (3,24,39) |

The [Python checks](../../preprints/erdos151-h13/checks/README.md#two-low-degrees-and-vertex-restoration) leave 28 and three. The extra exclusions (5,21,39), (5,20,39) and (4,24,39) remain in `pairLoad131`. No survivor is asserted realizable. Earlier sections below report their original status.

## Tranche 44 · PARTIAL · Lean UNVERIFIED

See [§§180–187](../../preprints/erdos151-h13/paper.md), the [supplement](../../preprints/erdos151-h13/active-transfers.tex), [external checks](../../preprints/erdos151-h13/checks/README.md#five-blanks-and-four-cliques) and [verification queue](../../VERIFY-179.md#tranche-44-2026-12-26). New PDFs are pending. The last unconditional kernel-checked range for K₄-free hosts still starts at 65. The new argument does not resolve the general problem.

### From free sets to a larger class of hosts

The order-free entry point in [RamseyFourCliques](../MathProofs/Erdos151/RamseyFourCliques.lean) is

```lean
theorem Erdos151.bound_of_four_cliques {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : Erdos151.FourCliqueCondition G) (h : Erdos151.Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Erdos151.Transversal G T
```

1. [CliqueReduction](../MathProofs/Erdos151/CliqueReduction.lean) imports only `Core` directly. In each four-clique Q, `FourCliqueCondition` requires a pair whose common neighbors outside Q see all of Q. Equivalently every maximal clique containing the pair contains Q. `KeepsCliques G F` tests the nonsingleton maximal cliques of **G** for a triangle or lone edge in **F**. The deletion lemma `KeepsCliques.erase` uses the triangle on the other three vertices of Q for any clique affected by the deletion. `FourCliqueCondition.reduce` minimizes F under inclusion and `FourCliqueCondition.transfer` takes a generic free-set bound for K₄-free spanning subgraphs at any target k.
2. [Transfer](../MathProofs/Erdos151/Transfer.lean) exposes `free_of_core_case` under `Forces V 13`. [RamseyActive61](../MathProofs/Erdos151/RamseyActive61.lean) proves `free_from_61` by the same pair and star argument as before. [RamseyAllH13](../MathProofs/Erdos151/RamseyAllH13.lean) uses `order_of_forces13` to obtain `free_of_forces13`. The previous public statements `transversal_of_core_case`, `bound_from_61` and `bound_h13` retain their signatures. Rebuild the shared `Transfer` dependency as well as the new roots.
3. [RamseyFourCliques](../MathProofs/Erdos151/RamseyFourCliques.lean) combines the previous two steps. The free set belongs to F and its complement is a transversal of G. The saving remains thirteen when H(n) is larger. The lemma `FourCliqueCondition.of_live` suffices when each four-clique has a member with at most four live neighbors in the full graph. No layer test occurs in this route.

### Equality at 131 edges

[RamseyFullLoad](../MathProofs/Erdos151/RamseyFullLoad.lean) imports `RamseyHeavyRows` and `RamseyMarkSums`. In `MarkSums.Heavy.load_five`, total vertex weight ten and ordered product sum at least fifty force each positive vertex to see weight at least five. In `MarkSums.small_load` a label of size at least three leaves only three marks. Ignoring one mark leaves at most two full groups and `full_slots` bounds the total neighbor weight by four.

[RamseyFiveLoad](../MathProofs/Erdos151/RamseyFiveLoad.lean) adds `RamseyDeepTests`. In `no_five23`, `blank_mass` and `FiveBudget.four` bound the ordered blank contribution by four. This retains enough information to force the extremal weight, and `large_label` supplies the contradiction. The list `load131` deletes (5,23,39) from `deep131`. Theorems `load_size`, `listed_load131` and `reduce_load131` give the size, necessity and reduction to the previous test.

The alternative `Erdos151.bound_from_load_tests` still requires a K₄-free host, H(n) = 13, n ≥ 63 and **all four** of the following open hypotheses.

| Test | Edges | Scope |
| --- | --- | --- |
| `OrientedShortFrom 126` | 126–130 | Oriented short rows |
| `MarkSums.DeepSparse` | 126–130 | Long rows with at least 39 incidences |
| `EndpointTest 131 load131` | 131 | 32 triples, distributed 1, 3, 6, 9, 9, 4 by blank count |
| `EndpointTest 132 deep132` | 132 | (2,24,40), (3,23,39), (3,24,39) |

The last kernel-checked lists have 58 and eleven entries. The Python exclusions (5,22,39) and (5,21,39) would leave 30 and three. Both triples are still in `load131`.

### Repairs before the extension

The [reported failures](../../VERIFY-179.md#tranche-44-2026-12-26) at [RamseyActiveThirtyFive](../MathProofs/Erdos151/RamseyActiveThirtyFive.lean) led to explicit edge inclusion functions and an intersection count in the same order as its upper bound. The [wing pair](../MathProofs/Erdos151/RamseyWingPair.lean) now supplies the existential witness in the exclusive case. [RamseyLiveTriangle](../MathProofs/Erdos151/RamseyLiveTriangle.lean) scopes the finite type instance to the counting specializations. These source changes await a fresh build.

## Tranche 43 · PARTIAL · Lean UNVERIFIED

[RamseyAllH13](../MathProofs/Erdos151/RamseyAllH13.lean) is the new entry point. The written proof appears in [§§170–179](../../preprints/erdos151-h13/paper.md) and Section 179 of the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex). See the [checks](../../preprints/erdos151-h13/checks/README.md#order-61-and-the-60-vertex-witness) and [verification queue](../../VERIFY-179.md#tranche-43-2026-12-26). No kernel-checked claim below 65 is made.

```lean
theorem Erdos151.bound_h13 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (h : Erdos151.H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Erdos151.Transversal G T
```

The only numerical information used from H13 is its first conjunct. No claim that H(61) equals 13 is needed. The four open layer tests in tranche 42 are independent of this route, as is the unfinished formalization of R(3,10) ≤ 41.

### Two scales of the same argument

[RamseyStarCutoffs](../MathProofs/Erdos151/RamseyStarCutoffs.lean) packages the cutoffs 23+j, 29+j and 36+j for seven, eight and nine. With j = 1 the inputs come from counting. With j = 0 the proofs use [RamseySeven23](../MathProofs/Erdos151/RamseySeven23.lean) and [RamseyCompleteRows](../MathProofs/Erdos151/RamseyCompleteRows.lean). The public results at j = 1 retain their signatures.

1. [RamseyLiveTriangle](../MathProofs/Erdos151/RamseyLiveTriangle.lean) and [RamseyDoubleTransfer](../MathProofs/Erdos151/RamseyDoubleTransfer.lean) handle the two-center transfers at 33+j and 40+j. The one-center transfers start at 34+j and 41+j. `lone_pair_bound` separates the two-deletion inequality from the use of an active vertex.
2. [RamseyRetainedPair](../MathProofs/Erdos151/RamseyRetainedPair.lean) uses a second anchor in the link without an independent triple. The more general `keep_live` needs live spokes and an independent set, without membership in the core. [RamseyStarExchange](../MathProofs/Erdos151/RamseyStarExchange.lean) proves `StarCutoffs.three_active` and `StarCutoffs.star`.
3. [RamseyActive63](../MathProofs/Erdos151/RamseyActive63.lean) proves `bound_from_star_cutoffs` from 62+j. The counting specialization still has no catalogue dependency. [RamseyActive62](../MathProofs/Erdos151/RamseyActive62.lean) supplies `StarCutoffs.sharp` and `bound_from_62` without importing the order-43 cutoff.

### Distant triangles and the star at order 61

[RamseyDistantTriangle](../MathProofs/Erdos151/RamseyDistantTriangle.lean) proves `lower_live` for target h = k+4. The triangle-free case of `remote` permits a blue star. Otherwise `link_keep_three` and `remote_cut` save two nonadjacent vertices with lone degrees at most k−5. In the smaller residual, `lone_pair_bound` contradicts its size. [RamseyPair46](../MathProofs/Erdos151/RamseyPair46.lean) applies this first at 30, then 38 and 46. It transports `ramsey_ten43` from [RamseyActiveInputs](../MathProofs/Erdos151/RamseyActiveInputs.lean) to arbitrary universes by numbering the actual 43-set with `Fin 43`. The final transfers are `double39` and `double46`.

[RamseyWingPair](../MathProofs/Erdos151/RamseyWingPair.lean) provides the shared-pool and exclusive-pair alternatives. In `install_wings` every safe pair W yields a legal residual of size |R| + 3 − |active F R| containing z and W as active vertices. If a free ten is impossible for every legal residual of size at least 39, all such triples must be cliques. [RamseyLockedWings](../MathProofs/Erdos151/RamseyLockedWings.lean) shows that each pool then has a unique exclusive member and their intersection has size at most one. [RamseyStar39](../MathProofs/Erdos151/RamseyStar39.lean) counts 13 + 8 + 2 + 1 excluded vertices, then uses `extend_legal` to restore at least 37 vertices to the triple. [RamseyActive61](../MathProofs/Erdos151/RamseyActive61.lean) glues ten or eleven to the corresponding anchors in `bound_from_61`.

### Eliminating small orders

[RamseyWitness60](../MathProofs/Erdos151/RamseyWitness60.lean) defines a graph on `Fin 60` using the [authors’ matrix](https://arxiv.org/abs/2603.09172). `Witness60.Cap s k` bounds the size of any independent set avoiding the vertices whose bits occur in s. `fork_cap` proves the binary step. `pair_cap` charges one unit per edge or singleton. `Tree.sound` combines these rules. [RamseyWitness60Tree](../MathProofs/Erdos151/RamseyWitness60Tree.lean) uses 105 kernel decisions in source and 104 explicit combinations to give `Witness60.cap : Cap 0 12`. Pullback along an embedding gives `order_of_forces13`, so `bound_h13` has no remaining order assumption.

## Tranche 42 · PARTIAL · Lean UNVERIFIED

See [§§158–169](../../preprints/erdos151-h13/paper.md), the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex), [finite checks](../../preprints/erdos151-h13/checks/README.md#the-73-edge-family-and-the-126-edge-threshold) and [verification record](../../VERIFY-179.md#tranche-42-2026-12-26). The results below concern the separate conditional reduction. The two written arguments from 63 are independent of these four tests. The kernel-checked unconditional range starts at 65.

### The last six-blank case

[RamseyOutsideIncidence](../MathProofs/Erdos151/RamseyOutsideIncidence.lean) proves `Thin.outside_incidence` for any independent subset of a set U. Apply it to each neighborhood inside U and use `rowsum_total`. In `Thin.ten_low` the resulting sum bounds the mass of ten vertices of ambient degree at most seven by 40. In [RamseyTenDoubles](../MathProofs/Erdos151/RamseyTenDoubles.lean), `MarkSums.ten_doubles` identifies that mass with the ordered weighted sum at (6,18,38). The old `pair_bound` needs at least 42. Thus `no_six131` rules out six blanks at 131 and `listed_belowSix` gives a list of 41. This route avoids the restoration histograms of §157.

### A stronger bound for cuts of order 26

1. In `Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts`, [RamseyPackTwentySix](../MathProofs/Erdos151/RamseyPackTwentySix.lean) supplies four branches using the exact packed checker from tranche 41. [RamseyCut73](../MathProofs/Erdos151/RamseyCut73.lean) uses `below_six_floor` to eliminate the other three cases from the older table. The line (10,90) gives `covered26_73`. Every graph in scope has a numbering in the family of 62. This needs no proof of pairwise nonisomorphism.
2. [RamseySpokes26](../MathProofs/Erdos151/RamseySpokes26.lean) combines the individual decisions in `spokes26_73`. In [RamseyDeepFloors](../MathProofs/Erdos151/RamseyDeepFloors.lean), `Thin.cut26_at_five` uses `Layout.spoke_bound` to raise the floor to 74 **only for cuts at degree at least five**. The unrestricted floor stays 73. For a cap-eight graph of order at least 32, a cut of order 26 satisfies this degree condition. Theorems `DeepFloors.eight_floor` and `nine_floor` use sixteen lines from §162. In particular `Thin.bound126` and `Thin.bound169` apply at orders 34 and 41, with mass equal to twice the edge count.

### The fifteen inequalities and the remaining tests

The following statements live under `Erdos151.MarkSums` unless otherwise indicated.

* [RamseySlopeNine](../MathProofs/Erdos151/RamseySlopeNine.lean) orders an omitted pair by `order_pair` and identifies the restored graph in `two_deletions`. For long rows with s ≤ 39, the first deletion leaves at least 32 vertices. Thus `pair_floor` can apply the raised bound in the second cut, giving E ≥ 9n − 160. The theorem `sum_nine` adds the fifteen bounds.
* [RamseyLong39](../MathProofs/Erdos151/RamseyLong39.lean) uses the cutoff at 29 to prove `min_five`. The inequality `uniform_fee` cancels the residual degree sum against the edge estimate. The theorem `long39` has no endpoint restriction. [RamseyNineCharge](../MathProofs/Erdos151/RamseyNineCharge.lean) uses `label_limit` and a different vertex inequality to get `nine_necessary` at s ≤ 39. Both bounds use the smaller of the two blank allowances.
* [RamseyComplementTriples](../MathProofs/Erdos151/RamseyComplementTriples.lean) gives `triple_copies`, then `complement_bound`. The ordered weighted sum is at most 40. The summed inequalities require 48 at (5,24,39) with 131 edges, giving `no_full39`.
* [RamseyDeepTests](../MathProofs/Erdos151/RamseyDeepTests.lean) proves `listed_deep131` and `listed_deep132` by the slope-nine tables. The theorem `deep_sizes` counts the lists without duplicates. For the lower long rows, `DeepSparse.reduce` requires `Pass`, `ContactPass`, s ≥ 39 and `NinePass` if s ≤ 39. The theorem `Erdos151.ResidualGraph.at126` strengthens the lower bound on either test below 131.

The theorem `Erdos151.bound_from_126_tests` still assumes `OrientedShortFrom 126`, `MarkSums.DeepSparse`, `EndpointTest 131 deep131` and `EndpointTest 132 deep132`. Both lower ranges end at 130. The 33 and three endpoint counts are necessary conditions only. The last kernel-checked counts were 58 and eleven.

## Tranche 41 · PARTIAL · Lean UNVERIFIED

See the [verification record](../../VERIFY-179.md#tranche-41-2026-12-26), [external checks](../../preprints/erdos151-h13/checks/README.md#cutoff-23-and-upper-budgets) and §§148–157 of the [manuscript](../../preprints/erdos151-h13/paper.md). The direct source theorem [bound_from_63](../MathProofs/Erdos151/RamseyActive63.lean) does not import these results. The kernel-checked unconditional range starts at 65.

### A third small Ramsey cutoff

[RamseyCutSixteen](../MathProofs/Erdos151/RamseyCutSixteen.lean) extends the previous families with `known12_20` and `known16_33`. [RamseySpokeBound](../MathProofs/Erdos151/RamseySpokeBound.lean) gives `ActiveCuts.RowMasks.Layout.spoke_bound` at any cap. It enlarges the rows and maps the neighbors into the signatures, using the missed-set bound on each pair. [RamseySpokes16](../MathProofs/Erdos151/RamseySpokes16.lean) tests the 44 masks individually. In [RamseySeven23](../MathProofs/Erdos151/RamseySeven23.lean), `cut16_lower` raises the cut size to 34 at degree six, so the line (13,61) gives `floor23` and `Erdos151.ramsey_seven23`. The older example `FloorExamples.attained22` has cap six.

### Completing the active inputs

The following coverage and floor statements use the namespace `Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts`.

1. [RamseyPackedCuts](../MathProofs/Erdos151/RamseyPackedCuts.lean) links the two lists in `aligned`. The theorem `lookup` gives an actual member of the target family and a successful `matchesOrder` test for any completion. The theorem `branch` applies `realize` to that numbering. The earlier `assemble` then proves coverage. Start with [PackSmall](../MathProofs/Erdos151/RamseyPackSmall.lean). [PackFirst](../MathProofs/Erdos151/RamseyPackFirst.lean) reaches (19,37), [PackFifteen](../MathProofs/Erdos151/RamseyPackFifteen.lean) and [PackTwenty](../MathProofs/Erdos151/RamseyPackTwenty.lean) reach (20,45), [PackFourteen](../MathProofs/Erdos151/RamseyPackFourteen.lean) and [PackNineteen](../MathProofs/Erdos151/RamseyPackNineteen.lean) reach (19,38). [BudgetCatalogue](../MathProofs/Erdos151/RamseyBudgetCatalogue.lean) uses `read_layout` and the earlier coverage of 89 masks to obtain (20,44) and (21,51).
2. In the parent `CutSearch` namespace [CutComplete](../MathProofs/Erdos151/RamseyCutComplete.lean) now uses `CoversRows` for the pair and miss bounds. It still requires exact rows in the numbering theorem. [BudgetRows](../MathProofs/Erdos151/RamseyBudgetRows.lean) proves `within_of_exact` for an upper budget and `budget_survivor` for either the true rows or maximal enlargements. `Blocked.exclude` allows different passes on different graphs.
3. [BudgetFloor](../MathProofs/Erdos151/RamseyBudgetFloor.lean) selects a forced cut in `from_cuts` and proves `floor26`. [ActiveInputs](../MathProofs/Erdos151/RamseyActiveInputs.lean) supplies `floor25`, `floor27` and `floor28`. The five `RamseyBlock` modules supply ten cases via `via_budget`. The other four use `via_window`. With `NoSix.floor29` this gives `Erdos151.active_inputs` for any `V : Type` with a finite enumeration. It yields `ramsey_ten43` and `Thin.bound125`. [BudgetTests](../MathProofs/Erdos151/RamseyBudgetTests.lean) gives `MarkSums.listed131`, `listed132` and `Erdos151.bound_from_125_tests` with no floor assumptions.

### A restriction on the last six-blank triple

[PackLower](../MathProofs/Erdos151/RamseyPackLower.lean) gives the four smaller cap-six families at 17 and 18 vertices. [EarlierFloors](../MathProofs/Erdos151/RamseyEarlierFloors.lean) uses the five earlier budget modules for `sixAt17`, `sevenAt22`, `sevenAt23` and `sevenAt24`. [EarlierExamples](../MathProofs/Erdos151/RamseyEarlierExamples.lean) gives the matching examples and one at 18. Under `MarkSums`, [FourMarks](../MathProofs/Erdos151/RamseyFourMarks.lean) and [PairSurplus](../MathProofs/Erdos151/RamseyPairSurplus.lean) allow any valid surplus function. [RestoredOrders](../MathProofs/Erdos151/RamseyRestoredOrders.lean) uses the new sharp floors to prove `six_restored`. The fifteen orders sum to 390, none is below 25 and at most two equal 25. These imply the four histograms of §157. The theorem `bound_from_restored_tests` still takes `OrientedShortFrom 125`, `MarkSums.Test 125 130`, `RestoredTest` and `EndpointTest 132 at132`. The endpoint lists retain 42 and seven entries in source, with 58 and eleven in the last kernel-checked result.

## Tranche 40 · PARTIAL · Lean UNVERIFIED

See the [verification record](../../VERIFY-179.md#tranche-40-2026-12-26), [independent replay](../../preprints/erdos151-h13/checks/README.md#checking-coverage-from-the-emitted-masks) and [manuscript](../../preprints/erdos151-h13/paper.md), §§140–147. The last kernel-checked unconditional range starts at 65. All newer sources, including the [direct proof](#direct-argument) and the separate [catalogue proof](../MathProofs/Erdos151/RamseyCompleteRows.lean), await the coordinator audit. Neither proof imports the other.

### How a cut gets a numbering

Except where indicated, the names in this section are under `Erdos151.ActiveCuts.RowMasks.CutSearch`. The smaller graph has cap k. Adding a root and d neighbors gives cap k + 1. The budget t counts the edges between those neighbors and the smaller graph.

1. In the parent namespace, [RamseyRowMasks](../MathProofs/Erdos151/RamseyRowMasks.lean) keeps the original maximal rows and adds `Layout.all_sound` and `Layout.all_complete` for all independent sets. [RamseyRowCheck](../MathProofs/Erdos151/RamseyRowCheck.lean) supplies `signatureAt` and `common_bit_at` at arbitrary size, retaining `signature` at six.
2. [RamseyCutSearch](../MathProofs/Erdos151/RamseyCutSearch.lean) orders rows by size and mask. The theorem `chooseRows_complete` finds an ordering of the actual neighbors. Ties may repeat. [RamseyCutComplete](../MathProofs/Erdos151/RamseyCutComplete.lean) bounds how many neighbors may miss an independent set via `missed`. This gives `disjoint_hits` for pairs and `respects_rows` for the final test. The theorem `complete` puts the actual masks into `completions`.
3. In [RamseyCutNumbering](../MathProofs/Erdos151/RamseyCutNumbering.lean), `realize` checks a target numbering using the root, the old positions and the ordered list of neighbors. The map is injective and the cardinalities agree. The theorem `extend` handles a single target. [RamseyCutCatalogue](../MathProofs/Erdos151/RamseyCutCatalogue.lean) provides `coversCuts_sound` when each surviving list can use a different target. The check requires target membership, the right length and all ordered adjacency bits.

### The three floors and the first nine cases

* [RamseyTightDescent](../MathProofs/Erdos151/RamseyTightDescent.lean) gives `Erdos151.Thin.chain_cut` and `Thin.cut15_at25`. [RamseyTightOrders](../MathProofs/Erdos151/RamseyTightOrders.lean) supplies 23 numberings in six stages. [RamseyTightChain](../MathProofs/Erdos151/RamseyTightChain.lean) starts at the empty cut of an edge and concludes with `layout14` and `layout15`.
* [RamseyTightFloors](../MathProofs/Erdos151/RamseyTightFloors.lean) uses four empty searches in `Erdos151.tight_six_floors` for `SixFloor 19 37 ∧ SixFloor 20 44 ∧ SixFloor 21 51`. The earlier [examples](../MathProofs/Erdos151/RamseyFloorExamples.lean) attain those counts. The three `FloorCascade` bounds now have no floor parameters. [RamseyTightTests](../MathProofs/Erdos151/RamseyTightTests.lean) gives `Thin.bound121` at cap eight on 34 vertices and `bound_from_121_tests`. The latter still needs the four layer tests.
* [RamseyTightImages](../MathProofs/Erdos151/RamseyTightImages.lean) includes the 144 numberings over (14,20) at 44 edges. With four further empty searches, [RamseyTightRows](../MathProofs/Erdos151/RamseyTightRows.lean) supplies `RowMasks.tight_ordinary` and leaves the choice between `FiveCases` and `FourCases`. The next step takes the first option.

### Completing the focused route

* [RamseyCutFamily](../MathProofs/Erdos151/RamseyCutFamily.lean) defines `Known` for a whole family and `Branch` for a particular deletion. The theorem `branch_of_checks` uses one decision per smaller graph. The theorem `assemble` selects a deletion below a supporting line. [RamseyCutSmall](../MathProofs/Erdos151/RamseyCutSmall.lean) and [RamseyCutFive](../MathProofs/Erdos151/RamseyCutFive.lean) implement §145, culminating in `known15_26`, `known16_32` and the isolated-edge branch `branch14_22_12_21`.
* The final inputs are [44 from 15](../MathProofs/Erdos151/RamseyCutTo44From15.lean), [51 from 15](../MathProofs/Erdos151/RamseyCutTo51From15.lean), [52 from 15](../MathProofs/Erdos151/RamseyCutTo52From15.lean), [52 from 16](../MathProofs/Erdos151/RamseyCutTo52From16.lean) and [52 from 14](../MathProofs/Erdos151/RamseyCutTo52From14.lean). Together they contain 1,351 numberings. [RamseyCompleteRows](../MathProofs/Erdos151/RamseyCompleteRows.lean) uses `Erdos151.IsolatedPair.cut` to enter the last family, using all 140 completions without requiring a unique degree-six vertex.
* In `Erdos151.ActiveCuts.RowMasks`, follow `five_cases`, `focused_coverage`, `root_coverage`, `catalogue_covers`, `window_tests` and `no_six`. The final three results under `Erdos151` are `ramsey_eight29`, `ramsey_nine36` and `bound_from_catalogue63`. They have no extra finite hypotheses in source. This supplies the inputs to the earlier two-floor proof. The stronger `ActiveCuts.Inputs` and the endpoint tests remain separate.

## Tranche 39 · PARTIAL · Lean UNVERIFIED

See the [audit plan](../../VERIFY-179.md#tranche-39-2026-12-26) and [external checks](../../preprints/erdos151-h13/checks/README.md#sixteen-vertices-and-focused-coverage). The direct theorem [bound_from_63](../MathProofs/Erdos151/RamseyActive63.lean) and the repair of `ActiveCuts.budget` remain unverified. Neither depends on the reductions here. The kernel-checked unconditional range still starts at 65.

### A sharp floor at sixteen

The statements below are in `Erdos151`. The lower bound has no extra finite hypotheses. The independence cap is five and `mass` counts both orientations.

1. [RamseySixteenLocal](../MathProofs/Erdos151/RamseySixteenLocal.lean) assumes a putative 31-edge example in `Tight16`. Theorems `minimum`, `separate` and `partner` give neighbors of degrees 3, 4, 4 at a degree-three vertex. Its cut has twelve vertices and twenty edges. By `Thin.high12` a vertex of degree three in that cut sees at most one of degree four there.
2. [RamseySixteenRows](../MathProofs/Erdos151/RamseySixteenRows.lean) proves `Thin.pair_contacts` at cap three. Applied to the partner's row, `Tight16.mate_counts` forces four distant vertices and one contact per row member. Theorem `Tight16.simple` bounds every label by one. Using the opposite root, `Tight16.maximum` excludes degree five.
3. [RamseySixteen](../MathProofs/Erdos151/RamseySixteen.lean) applies `Thin.into_maximum` to a row of three. The four distant vertices require at least five edges to that row and can receive at most three. This gives `Thin.sixteen`. [RamseyActiveExamples](../MathProofs/Erdos151/RamseyActiveExamples.lean) generalizes the earlier witness proof to arbitrary cap as `FloorExamples.witness_of_checks`, retains `witness_seven` and supplies `attained16` with separate calculations for edges, triangles and the cap.

### Two remaining coverage options

* [RamseyRowCuts](../MathProofs/Erdos151/RamseyRowCuts.lean) uses `cutMinimum` at 16 and a new line at 51 edges. Under `Erdos151.ActiveCuts.RowMasks`, `RootCoverage` now requires the thirteen cases of §138. Its conclusion is still a layout of the full graph.
* [RamseyIsolatedCut](../MathProofs/Erdos151/RamseyIsolatedCut.lean) proves `Erdos151.Cut52.Narrow.isolated`. Neighbor-sum bounds at degrees three through six imply two adjacent fours and a unique six. Its deletion leaves the fours as an isolated edge.
* [RamseyFocusedRows](../MathProofs/Erdos151/RamseyFocusedRows.lean) gives `ordinaryCuts` and `ordinary_of_bounds` in the row namespace. `FocusedCoverage.last` handles 52 edges using the isolated pair and `FocusedCoverage.root` gives the other route's hypothesis. The theorem `Erdos151.bound_from_focused_rows` assumes only this coverage in addition to the graph, order and H hypotheses. Its thirteen ordinary cases and one special case use sixteen smaller graphs externally. Neither coverage assumption has a Lean proof.

## Tranche 38 · PARTIAL · Lean UNVERIFIED

The [bakkie audit](../../VERIFY-179.md#tranche-38-2026-12-26) must resume at the reported failure on `98983856e1ab`. In [RamseyActiveBasic](../MathProofs/Erdos151/RamseyActiveBasic.lean), `ActiveCuts.mem_active` states the filter membership equivalence before a `Fintype` instance is in scope. This keeps the existential decision procedure in the definition. The 21 uses of the equivalence include the failing step of `ActiveCuts.budget` and membership arguments in both order-63 routes. The first target is still [Erdos151.bound_from_63](../MathProofs/Erdos151/RamseyActive63.lean) in the [direct argument](#direct-argument). The kernel-checked unconditional range starts at 65.

### Row tests and rooted coverage

All declarations below except the final bound are under `Erdos151.ActiveCuts.RowMasks`. They are separate from the direct proof. See §§128–129 and the [external checks](../../preprints/erdos151-h13/checks/README.md#row-masks-rooted-cuts-and-endpoint-lists).

1. In [RamseyRowMasks](../MathProofs/Erdos151/RamseyRowMasks.lean), `Layout` matches the first `g.length` indices bijectively to the vertices of Q and identifies the adjacency bits. `State` tracks the selected set, its size and its closed neighborhood. `Layout.sound` gives an independent set of the advertised size for every output of `rows`. `Layout.complete` supplies an output for every maximal row by following its choices. Extra independent outputs would be harmless.
2. In [RamseyRowCheck](../MathProofs/Erdos151/RamseyRowCheck.lean), `common_bit` extracts a disjoint output of size six. `Layout.common` decodes it. `peel` selects the earliest member of a finite set of signatures in a list, giving `excludes_sound` by induction on the target size. `Layout.tests` derives both fields of `MaxRowTests`. In a failing family the map to signatures would be injective since each signature is nonzero and any two have zero intersection.
3. [RamseyRowBatch00](../MathProofs/Erdos151/RamseyRowBatch00.lean) through [RamseyRowBatch08](../MathProofs/Erdos151/RamseyRowBatch08.lean) request one kernel decision per adjacency list. [RamseyRowCatalogue](../MathProofs/Erdos151/RamseyRowCatalogue.lean) combines them in `catalogue_ok`. To apply `catalogue_windows` one must prove `Covers V catalogue`.
4. [RamseyRowCuts](../MathProofs/Erdos151/RamseyRowCuts.lean) originally narrowed this to `RootCoverage V`. At that head a cap-five deletion of order q and size c with `edgeFloor 5 q ≤ c < stopAt n e q` requires a layout of the full graph. If a graph has no layout, `RootCoverage.covers` uses `Thin.raise_floor` in each window to contradict its edge count. This gives `RootCoverage.noSix` and `Erdos151.bound_from_rooted_rows` conditional on the fifteen rooted cases. The search for those completions is external.

### The 131 and 132 edge lists

Under `Erdos151.MarkSums`, the Lean weights count both orientations. The manuscript uses unordered edges.

1. [RamseyHeavyRows](../MathProofs/Erdos151/RamseyHeavyRows.lean) supplies `Heavy.common` at total weight nine or ten and ordered edge weight at least 38 or 48 respectively. Splitting at a neighborhood of maximum weight forces a complete vertex in each direction. An independent set of at least three positive vertices cannot meet both sides.
2. [RamseyFourMarks](../MathProofs/Erdos151/RamseyFourMarks.lean) retains twice the floor surplus in `sum_lines_surplus`. [RamseyMarkSums](../MathProofs/Erdos151/RamseyMarkSums.lean) adds rate nine for the degree range in `vertex_bound_flex`. Both keep the previous inequalities. [RamseyPairSurplus](../MathProofs/Erdos151/RamseyPairSurplus.lean) combines these with the directed blank cost in `pair_bound`. Given `ActiveCuts.Inputs World` and long rows, `exclude_tight131` rules out (5,23,38) and (6,19,38) at 131 edges by finding two distinct omitted pairs with positive surplus.
3. [RamseyEndpointLists](../MathProofs/Erdos151/RamseyEndpointLists.lean) gives `at131`, `at132`, `list_sizes`, `complete131` and `complete132`. The latter two compare list membership with `Fits` throughout the scalar box. The theorem `endpoint` places any passing long layer in its list under the floor assumptions. `Erdos151.bound_from_endpoint_lists` still requires `ActiveCuts.Inputs` on both `Fin 34` and `World`, `OrientedShortFrom 125`, `MarkSums.Test 125 130` and the two `EndpointTest` obligations. The lists have 42 and seven triples. The last kernel-checked counts are 58 and eleven.

## Tranche 37 · PARTIAL · Lean UNVERIFIED

The kernel-checked range still begins at 65. Tranches 35–37 await the [coordinator audit](../../VERIFY-179.md#tranche-37-2026-12-26). Import [RamseyActive63](../MathProofs/Erdos151/RamseyActive63.lean) separately for `Erdos151.bound_from_63`. Its assumptions are `[Fintype V]`, `G.CliqueFree 4`, `63 ≤ Fintype.card V` and `H13 V`. It concludes that some transversal has size at most `Fintype.card V - 13`. Sections 118–125 of the [manuscript](../../preprints/erdos151-h13/paper.md) and Proposition 2 of the [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) give the written argument. Neither PDF has been rebuilt.

### Direct argument

1. [Star](../MathProofs/Erdos151/Star.lean) retains the star center, leaves, saved neighbor and origin of each surviving leaf edge in `DetailedPlan`. The contradiction hypothesis of `Tight` and the conclusion of `cut_pair_of_pool` now use this stronger plan. [Transfer](../MathProofs/Erdos151/Transfer.lean) exposes `detailed_plan` and recovers the existing `cut_plan` via `DetailedPlan.forget`. Both modules are upstream of `Main`.
2. [RamseyQuiet](../MathProofs/Erdos151/RamseyQuiet.lean) extends a coloring while keeping a set of centers free of red edges. [RamseyTwoStars](../MathProofs/Erdos151/RamseyTwoStars.lean) starts with two possibly overlapping triangle-free sets. [RamseyLiveTriangle](../MathProofs/Erdos151/RamseyLiveTriangle.lean) switches one edge when the opposite augmented degrees sum to ten. The resulting bound of eleven in `opposite_eleven` excludes exceptional triangles at 41.
3. [RamseyDoubleTransfer](../MathProofs/Erdos151/RamseyDoubleTransfer.lean) combines the two starts and `Thin.second_bound` for `double34` and `double41`. These use the cutoffs 24, 30 and 37. The separate `single41` has a cutoff-36 hypothesis and is unused by the direct proof.
4. [RamseyRetainedPair](../MathProofs/Erdos151/RamseyRetainedPair.lean) keeps the full nonneighborhood. At the second anchor, `cross_choice` finds a pair within the new link or across the two links. This gives `pair48`. [RamseyWingPair](../MathProofs/Erdos151/RamseyWingPair.lean) uses core minimality to find two exterior vertices safe at both leaves. [RamseyStarExchange](../MathProofs/Erdos151/RamseyStarExchange.lean) proves `three_active`, then `replace_wings` and `star41`. The final gluing is in RamseyActive63.

### Separate conditional arguments

* [RamseyMaximalRows](../MathProofs/Erdos151/RamseyMaximalRows.lean) proves the reduction `ActiveCuts.WindowTests.noSix` in the written source. The remaining tests are `MaxRowTests.single` and `MaxRowTests.six` at the six order and edge-count pairs of `SixWindow`. The singleton condition handles repeated maximal enlargements. The catalogue evidence is external.
* [RamseyBlankCharge](../MathProofs/Erdos151/RamseyBlankCharge.lean) uses `Frozen.covers_blanks` to replace the blank term t² by 4t in a second necessary inequality. `MarkSums.contact131` excludes (6,20,38) given `ActiveCuts.Inputs MarkSums.World`. Applying both inequalities leaves 44 and seven candidate triples at 131 and 132 edges. The checked lists still have 58 and eleven. These hypotheses and the catalogue are absent from the direct statement.

## Tranche 36 · PARTIAL · Lean UNVERIFIED

Both tranches 35 and 36 await coordinator verification. The kernel-checked unconditional range still starts at 65. All new modules are separate imports outside `Main`. The [verification record](../../VERIFY-179.md#tranche-36-2026-12-26) lists the build order and remaining hypotheses. The [TeX supplement](../../preprints/erdos151-h13/active-transfers.tex) details the first route.

### Two written proofs at order 64

* [RamseyActiveBasic](../MathProofs/Erdos151/RamseyActiveBasic.lean) factors out the local degree, link and counting facts from the earlier active-vertex argument. [RamseyActiveSmall](../MathProofs/Erdos151/RamseyActiveSmall.lean) trims a set preserving an active vertex and takes one anchor. [RamseyActivePair](../MathProofs/Erdos151/RamseyActivePair.lean) uses the second retained active vertex when the first has too few surviving neighbors. Its `ActiveCuts.Steps.finish` needs only ten free vertices on r and nine on r − 7, in each case with an active vertex, to conclude from n ≥ r + 22.
* [RamseyQuiet](../MathProofs/Erdos151/RamseyQuiet.lean) colors the neighborhood of a prescribed center first and inserts the other vertices. [RamseyQuietCuts](../MathProofs/Erdos151/RamseyQuietCuts.lean) shows that a counterexample with a good coloring would force five incidences in each augmented color. The vertices with at least eight live neighbors can only be joined by lone edges. Prescribing a center then contradicts the degree floor. [RamseyQuiet63](../MathProofs/Erdos151/RamseyQuiet63.lean) uses r = 42 and the earlier cutoffs 30 and 37 in `bound_from_quiet64`.
* A second route starts with `free23` and `free29` in RamseyActiveSmall. [RamseyActiveLinks](../MathProofs/Erdos151/RamseyActiveLinks.lean) forces exact core degrees and codegrees after two failed anchors. [RamseyActiveThirtyFive](../MathProofs/Erdos151/RamseyActiveThirtyFive.lean) adds the link to one augmented color after deleting its center. [RamseyActiveFortyTwo](../MathProofs/Erdos151/RamseyActiveFortyTwo.lean) counts ordered triangles to force at least twelve active vertices, incompatible with 175 edges per augmented color. [RamseyActive64](../MathProofs/Erdos151/RamseyActive64.lean) gives `bound_from_64`. Neither order-64 statement has a finite input beyond the original assumptions.

### The tranche 36 argument at 63 remains conditional

With r = 41, `bound_from_quiet63` takes cutoffs 29 and 36. [RamseyTwoFloors](../MathProofs/Erdos151/RamseyTwoFloors.lean) gives `bound_from_two_floors` for cap-seven floors of 81 and 102 at orders 27 and 29. The earlier `Inputs V` implies these in `bound_from_active63`. [RamseyQuietWindows](../MathProofs/Erdos151/RamseyQuietWindows.lean) derives both from `ActiveCuts.NoSix V` in `bound_from_six_rows`. This condition quantifies over cap-six triangle-free graphs of orders q = 19–21 with at most 8q − 116 edges. Among any six independent rows, two must jointly miss an independent six-set. The [Python checks](../../preprints/erdos151-h13/checks/README.md#prescribed-stars-and-six-rows) support this claim on all 89 enumerated cores. Proving it in Lean remains open.

## Tranche 35 · PARTIAL · Lean UNVERIFIED

The unconditional kernel-checked target remains n ≥ 65. The new source is outside `Main`. No build, kernel replay or axiom audit ran for these eight modules. [Tranche 35 evidence and pending verification](../../VERIFY-179.md#tranche-35-2026-12-26)

* [RamseyActiveFloors](../MathProofs/Erdos151/RamseyActiveFloors.lean) defines `ActiveCuts.Inputs V`. The six external claims are R(3,7) ≤ 23 and minimum edge counts of at least 65, 73, 83, 93 and 102 for triangle-free graphs of independence cap seven at orders 25–29. [RamseyActiveExamples](../MathProofs/Erdos151/RamseyActiveExamples.lean) supplies the three positive controls.
* [RamseyActiveResidual](../MathProofs/Erdos151/RamseyActiveResidual.lean) counts active vertices in both augmented colors at orders 35 and 42. [RamseyActiveTransfer](../MathProofs/Erdos151/RamseyActiveTransfer.lean) uses an anchor at 41 and 49 to obtain `bound_from_active` at n ≥ 64 conditional on the six inputs.
* [RamseyActiveTests](../MathProofs/Erdos151/RamseyActiveTests.lean) gives `bound_from_125`, `critical125`, `census125` and `remaining_from_active`. The conditional lower endpoints on 32, 33 and 34 vertices are 101, 113 and 125.
* [RamseyMarkWeights](../MathProofs/Erdos151/RamseyMarkWeights.lean) gives a weighted triangle-free bound. [RamseyFourMarks](../MathProofs/Erdos151/RamseyFourMarks.lean) sums the fifteen restored graphs. [RamseyMarkSums](../MathProofs/Erdos151/RamseyMarkSums.lean) combines the bounds in `MarkSums.necessary` and applies `MarkSums.Pass` to each long-row field of `bound_from_mark_sums`. The conditional lists at 131 and 132 edges have 45 and seven triples. The oriented short test and three long-row tests remain open at order 63.

## Kernel-checked results through tranche 34

Import `MathProofs.Erdos151.Main`. The namespace is `Erdos151`. For n ≥ 65, `bound_from_65` proves the target without any extra hypotheses. For n ≥ 63, `bound_from_41` assumes the 41-vertex Ramsey property, and `bound_of_cases` reduces that input to three finite extension tests. The theorem `bound_from_remaining` uses the [narrower obligations](../../VERIFY-179.md#smaller-sufficient-obligations) after applying nonextension certificates. The shorter route `bound_from_frozen` needs [one 34-vertex test](../../VERIFY-179.md#one-order-of-residual-graph). The refinement `bound_from_outside` needs only residuals without the certified base at 118–132 edges. The strongest reduction here, `bound_from_partners`, needs four oriented short-row patterns at 120–130 edges. The long-row tests start at 119 edges, where every degree is seven and every first deletion admits at least fourteen tight second deletions. At 132 edges there are twelve remaining triples of counts. Lean excludes the triple (6, 20, 36): `Frozen.silent_six` proves that no labeling passes the frozen test at 264 ordered edges with these counts, and `bound_from_silent` reduces the target to the oriented short patterns at 120–130 edges, long rows at 119–130 and at 131 edges, and the test at 132 edges apart from this triple. [RamseyBase131](../MathProofs/Erdos151/RamseyBase131.lean), outside `Main`, excludes the triples (8, 16, 36), (8, 17, 36) and (7, 19, 36) with at most 131 edges, and `bound_from_base` reduces the target to the same four fields, with the long rows at 119–130 and at 131 edges tested apart from these triples. [RamseySevenComplete](../MathProofs/Erdos151/RamseySevenComplete.lean) excludes (7, 19, 37) over the same range. Its theorem `bound_from_four_triples` drops all four triples from both long-row fields. A sufficient alternative, `bound_from_critical`, needs just the unproved spanning-subgraph claim `CriticalCover132`. Given two unproved edge floors at 19 to 21 vertices, `bound_from_floors` starts both the short test and the sparse long-row test at 121 edges. Orders 63 and 64 remain **conditional**.

At 119 edges, `Frozen.incidence119` now requires at least 40 long-row incidences. The three cap-six floors reduce to four rooted extensions of cores on fourteen and fifteen vertices. Lean certifies graphs attaining 37, 44 and 51 edges, and propagates the corresponding lower bounds conditionally. The lower-bound search is verified separately in Python. [Tranche 34 evidence](../../VERIFY-179.md#tranche-34-2026-12-25)

## Statement and conventions

[Graph](../MathProofs/Erdos151/Graph.lean) defines `H13 V` as `Forces V 13 ∧ ¬ Forces V 14`. The first conjunct says that every triangle-free graph on the finite vertex type V has an independent set of at least 13 vertices. Only this conjunct is used. The host G is K₄-free, and the order counts isolates. A transversal meets every inclusion-maximal clique with at least two vertices. A free set contains neither a triangle nor a lone edge of G. Lone status is measured before any deletion.

The target conclusion is an explicit finite transversal T with `T.card ≤ Fintype.card V - 13`. The [remaining hypotheses](../../VERIFY-179.md#remaining-hypotheses) concern triangle-free graphs. No core construction or link exclusion assumes either of the original Ramsey bounds.

## Proof map

1. [Graph](../MathProofs/Erdos151/Graph.lean) proves that a free set has a transversal complement and that an open neighborhood is free. Theorem `glue` explicitly checks both lone edges and triangles touching an anchor.
2. [Colors](../MathProofs/Erdos151/Colors.lean) adds the original lone edges to each color. An independent set of either augmented color is free in G. The two augmented degrees at a vertex sum to its residual degree plus its original lone degree in the residual. Theorem `protected_residual` generalizes the two minimum-degree arguments.
3. [Reduction](../MathProofs/Erdos151/Reduction.lean) keeps the earlier `conditional_bound` and its original `Inputs` for comparison. It defines the minimal core, the seven routes, oriented marks and the interface to [Mixed](../MathProofs/Erdos151/Mixed.lean). The order-independent construction [`CutPlan`](../MathProofs/Erdos151/Star.lean) records the two cases actually needed, a pair costing at most 15 with two nonadjacent retained core neighbors at one end, or a star costing at most 22 with a retained core neighbor of its center.
4. [Links](../MathProofs/Erdos151/Links.lean) constructs a compatible split of a triangle-free link on at most seven vertices by enlarging the neighborhood of a maximum-degree vertex. [Core](../MathProofs/Erdos151/Core.lean) turns a split into a coloring of the missing star. Edge deletion also supplies two distinct common neighbors, one from each color. Thus the active degree is at least eight, the core codegree at least two and the original lone degree at most four for a host of degree cap twelve.
5. [Mean](../MathProofs/Erdos151/Mean.lean) applies Seymour’s sign argument to a rational linear map of edge weights to triangle sums. Its kernel is trivial by minimality. Double counting gives `Core.mean` and hence an edge of codegree at least three.
6. [Anchors](../MathProofs/Erdos151/Anchors.lean) proves that the pool outside the opposite neighborhood of each endpoint of any core edge contains an independent pair. Otherwise the same star extension works regardless of the omitted star’s coloring. Keeping both pairs saves four vertices, and the common neighbors count in both deletion blocks.
7. [Residual](../MathProofs/Erdos151/Residual.lean) proves the transfers for 34, 35 and 41. [Uncolored](../MathProofs/Erdos151/Uncolored.lean) handles uncolorable 48-sets, active 49-sets and the uncolorable branch at 56 and above. Applying the protected-vertex test with a larger residual avoids the earlier density estimates at 35 and 49.
8. [Later](../MathProofs/Erdos151/Later.lean) proves `pair_later`. The two anchors leave at least 48 vertices when n ≥ 65. A retained core neighbor loses the anchor and at least two common neighbors. It can be kept when trimming to size 48. This construction requires no Ramsey input. Its free-set conclusion uses the transfers.
9. [Small](../MathProofs/Erdos151/Small.lean) bounds ambient codegrees in the absence of a short plan. If every F-edge has at most three common F-neighbors then equality holds everywhere by the mean.
10. [Wheel](../MathProofs/Erdos151/Wheel.lean) finds an induced even cycle in a cubic link. [WheelCut](../MathProofs/Erdos151/WheelCut.lean) proves that deleting one vertex from such a link cannot separate its neighbors. [WheelMatch](../MathProofs/Erdos151/WheelMatch.lean) assigns distinct unused incidences to the spokes meeting a family of open triangles. Hall’s theorem then matches each open triangle to a different nonspoke edge. [WheelPaint](../MathProofs/Erdos151/WheelPaint.lean) propagates alternating spoke colors using this matching. Minimality supplies the remaining colors, excluding a cubic core. Thus `Core.high` supplies an edge of F-codegree at least four. The two anchors now work from order 64.
11. Assume that neither deletion budget can be met. [Star](../MathProofs/Erdos151/Star.lean) bounds the deletion cost for a center, two leaves and the overlap of their deletion blocks. [Zone](../MathProofs/Erdos151/Zone.lean) bounds each high mark’s pool and proves that two middle marks among the four common vertices cannot meet again across the high edge.
12. [Incidence](../MathProofs/Erdos151/Incidence.lean) counts edges from the four common vertices into the pool. [HighMarks](../MathProofs/Erdos151/HighMarks.lean) treats adjacent and nonadjacent pairs of high marks. [Balance](../MathProofs/Erdos151/Balance.lean) proves strict receiver capacity and the pairing rule at balance. [Mixed](../MathProofs/Erdos151/Mixed.lean) sums the directed charging matrix in both orders. The mean and local inequalities imply balance. The pairing rule then rules out a high edge. This proves that one of the two budgets can be met at any order. At 63 the resulting plan leaves at least 48 vertices for a pair or 41 for a triple.
13. [Transfer](../MathProofs/Erdos151/Transfer.lean) applies the two-anchor construction within noncolorable residuals. At 41, degree cap nine and three common neighbors leave at least 30 for eight. At 48 or more, degree cap ten and four common neighbors leave at least 36 for nine. This uses `ramsey_eight_counting` and bypasses the 28-vertex input. From order 67 on, a pair leaves at least 52 for the protected-vertex test, and a star leaves at least 45 for the direct test. Both use `ramsey_ten_counting`.
14. [Ramsey43](../MathProofs/Erdos151/Ramsey43.lean) counts empty and singleton labels before saturation. At order 43 the edge table and the lost incidences at empty labels force minimum degree seven in a triangle-free graph without an independent ten. [ColorSwitch](../MathProofs/Erdos151/ColorSwitch.lean) changes the colors of spokes at one vertex while keeping a second nonadjacent vertex protected. The tight case uses a split of five neighbors.
15. [ProtectedCut](../MathProofs/Erdos151/ProtectedCut.lean) uses these results at order 65. On the star side it obtains a free ten among at least 43 vertices. On the pair side it obtains a free eleven among at least 50. The same proof accepts a degree bound at order 41 to cover the last two orders.
16. [Main](../MathProofs/Erdos151/Main.lean) combines the order-independent deletion bound with the new transfers and preserves `plan_sixtythree` and `plan_sixtyfour`. The previous two-field interface `reduced_bound` still works. Its proof now projects just `RamseyData.at41`. The finite alternative `bound_of_cases` uses `Cases41 30`.

## Ramsey arguments

* [RamseyRoot](../MathProofs/Erdos151/RamseyRoot.lean) extends a triangle-free counterexample to a maximal one. For a root v, the vertices outside its closed neighborhood form Q. Each x in Q carries the label L(x) of common neighbors with v. If an independent set I in Q uses only marks in T, then |I| + deg(v) ≤ k + |T|, where k bounds the independence number.
* [RamseyCount](../MathProofs/Erdos151/RamseyCount.lean) bounds singleton labels using the preceding inequality. [RamseyLayers](../MathProofs/Erdos151/RamseyLayers.lean) splits the degree sum, proves parity and selects a root whose neighbors see at most half the total deficit from k.
* [RamseySix](../MathProofs/Erdos151/RamseySix.lean) proves the 9- and 18-vertex bounds. Its disjoint rows argument follows [Kejriwal, §4](https://arxiv.org/pdf/2612.04412#page=6). [RamseyEdges](../MathProofs/Erdos151/RamseyEdges.lean) proves the 20-edge bound at 14 vertices for independence number at most five and checks the supporting lines in the edge-count table by kernel reduction. The proofs of R(3,t) ≤ 24, 30, 37, 44 for t = 7, 8, 9, 10 are unconditional.
* [RamseySearch](../MathProofs/Erdos151/RamseySearch.lean) defines `layerTest` on finite neighborhood lists and labels, and proves that a rooted counterexample induces an accepted input. [RamseyCases](../MathProofs/Erdos151/RamseyCases.lean) specifies the remaining universal exclusions. Neither group of exclusions is proved. Checking the coefficients of the counting recurrence does not verify the graph searches.
* [RamseyLabels](../MathProofs/Erdos151/RamseyLabels.lean) extracts necessary mark constraints under an arbitrary relabeling of Q. [RamseyCertificate](../MathProofs/Erdos151/RamseyCertificate.lean) proves that a successful sequence of forced-pair and independent-eight-set checks precludes an extension. The concrete data for [34](../MathProofs/Erdos151/Ramsey34.lean), [33](../MathProofs/Erdos151/Ramsey33.lean) and [32](../MathProofs/Erdos151/Ramsey32.lean) are checked by kernel reduction.
* [RamseyCover](../MathProofs/Erdos151/RamseyCover.lean) rules out every 34-vertex residual in range containing a spanning copy of the 129-edge base. [RamseyCritical](../MathProofs/Erdos151/RamseyCritical.lean) characterizes minimality by nine-vertex sets inducing exactly one edge. [RamseyRemaining](../MathProofs/Erdos151/RamseyRemaining.lean) passes to an inclusion-minimal subgraph at 34 and removes listed graphs at 33 and 32. It also derives a conflict graph coloring requirement, with equality constraints at degree eight.
* [RamseyPriority](../MathProofs/Erdos151/RamseyPriority.lean) tries the minimum degree first and accounts for changes of root when the residual is too dense. Its theorem `ramsey_41_reduced` uses the six explicit fields of `Remaining41`. The 34-vertex census and five tests on unlisted graphs are open. A switch from degree six requires full degree sum 362 and a row of size five. A switch from degree seven requires sum 356–364 and a row of size six.
* [RamseyDensity](../MathProofs/Erdos151/RamseyDensity.lean) proves the 117-edge exclusion at order 34, the 107-edge exclusion at 33 and the 96–97 edge exclusion at 32. The [older sparse route](../../VERIFY-179.md#smaller-targets-for-orders-65-and-66) to order 65 would also need to exclude 119–122 edges at order 34. The protected cuts avoid that assumption.
* [RamseyFrozen](../MathProofs/Erdos151/RamseyFrozen.lean) fixes the root at degree six, completes the graph away from it and proves that every other vertex has degree at least six. The original 34-vertex test uses 118–134 edges. All 14 previous certificates at this order work with empty labels allowed. The remaining test, `Frozen34`, suffices for the transversal bound via `bound_from_frozen`. This route leaves the numerical Ramsey bound at 41 open.
* [RamseyPrivate](../MathProofs/Erdos151/RamseyPrivate.lean) excludes 134 edges by counting incidences between empty and singleton labels.
* [RamseyRebuild](../MathProofs/Erdos151/RamseyRebuild.lean) restores a graph on 41 vertices from a successful labeling. [RamseyShift](../MathProofs/Erdos151/RamseyShift.lean) reduces any row of length five to the small saturated test at 118–130 edges.
* [RamseyProfile](../MathProofs/Erdos151/RamseyProfile.lean) forces the label sizes at 133 edges when every row has at least six members. [RamseyLinks](../MathProofs/Erdos151/RamseyLinks.lean), [RamseyPairs](../MathProofs/Erdos151/RamseyPairs.lean) and [RamseyDouble](../MathProofs/Erdos151/RamseyDouble.lean) rule out this profile even at 132 edges. Neighbors of a double are independent, so removing them from the blank set loses twice their internal degree sum. Theorem `Frozen.Profile.loss_bound` bounds how many incidences with doubles can come from isolated blanks.
* [RamseyAdditions](../MathProofs/Erdos151/RamseyAdditions.lean) and [RamseyPartialBasis](../MathProofs/Erdos151/RamseyPartialBasis.lean) check 23 more inputs with empty labels allowed. The latter uses a permutation to name just five marks before searching.
* [RamseyLong](../MathProofs/Erdos151/RamseyLong.lean) combines these results. The four open fields of `ReducedFrozen34` are the small saturated test and three tests for long rows at 118–130, 131 and 132 edges. The two small fields exclude the certified base family. The two higher fields exclude the additional certified inputs and their renumberings. A proof of `Census34` would supply both small fields.

### Coverage through 132 edges

* [RamseyCapacity](../MathProofs/Erdos151/RamseyCapacity.lean) records placements, exclusions and remaining capacity. A row may be permuted with another unused row only when both its positive and negative masks are empty. [RamseyBranch](../MathProofs/Erdos151/RamseyBranch.lean) proves the refutation rule for a common mark, an individual placement, a missed independent eight-set and a missed closed neighborhood.
* Four representatives at 131 edges are in [RamseyTwoExtra](../MathProofs/Erdos151/RamseyTwoExtra.lean). The other 26 proofs at 132 edges are in [RamseyThreeExtra](../MathProofs/Erdos151/RamseyThreeExtra.lean), [RamseyHeavy](../MathProofs/Erdos151/RamseyHeavy.lean), [RamseyDeep](../MathProofs/Erdos151/RamseyDeep.lean) and [RamseyLast](../MathProofs/Erdos151/RamseyLast.lean). The last assembles 15 checks using the [postfix decoder](../MathProofs/Erdos151/RamseyPackets.lean). Every decoded tree goes through the same checker. Packets with more than 1000 codes are checked one subtree at a time and joined with `split34`.
* [RamseyOpenings](../MathProofs/Erdos151/RamseyOpenings.lean) recovers the extra edges from any copy of the base. [RamseyOrbit](../MathProofs/Erdos151/RamseyOrbit.lean) transports the checks by base automorphisms. [RamseyCatalog](../MathProofs/Erdos151/RamseyCatalog.lean) checks all sublists of length two and three.
* [RamseyShort](../MathProofs/Erdos151/RamseyShort.lean) bounds the six row lengths and private groups in the short saturated case. [RamseyOutside](../MathProofs/Erdos151/RamseyOutside.lean) proves `reject_base132`. It reduces the remaining assumptions to `ShortTest34` and `Outside34` at 118–130, 131 and 132 edges. Each assumes absence of the base. The alternative `CriticalCover132` would imply all four by descending to an inclusion-minimal residual. Neither the four tests nor this classification is proved.

### The remaining label patterns

* [RamseyShortDual](../MathProofs/Erdos151/RamseyShortDual.lean) counts vertices with a unique neighbor in the short row. The row has degree sum at least 38 in Q. A triple there would give eight independent vertices seeing only four marks.
* [RamseyNames](../MathProofs/Erdos151/RamseyNames.lean) proves injectivity of the nonsingleton labels. [RamseyOmissions](../MathProofs/Erdos151/RamseyOmissions.lean) locates missing pairs among the five long marks, using both the row lengths and the independence cap within a triple. [RamseyFour](../MathProofs/Erdos151/RamseyFour.lean) proves `Frozen.Short.four`. The four patterns are necessary conditions. The [separate enumeration](../../preprints/erdos151-h13/checks/short_rows.py) counts 65 inventories per named short mark.
* [RamseyBlanks](../MathProofs/Erdos151/RamseyBlanks.lean) proves that five empty labels and 24 singleton labels preclude every double. This implies at most 131 edges. With at least six empty labels the number of empty and singleton labels combined is at most 28.
* [RamseyInventory](../MathProofs/Erdos151/RamseyInventory.lean) gives the intermediate input `InventoryTests34` to `bound_from_inventory`. The fields are `FourTest34` at 118–130 and `InventoryTest34` at 118–130, 131 and 132 edges. The latter three require long rows and use the 162-edge lower bound after restoring the root and marks. At 132 edges, four empty labels require at least 37 mark incidences. All four fields remain open.

## Eliminating 118 edges

* [RamseyDescent](../MathProofs/Erdos151/RamseyDescent.lean) refines the degree-sum recurrence to count vertices whose closed-neighborhood deletion attains a particular edge minimum. At 118 edges there would be at least 22 choices leading to 26 vertices with 69 edges. Each would have at least six choices leading to twenty vertices with 42 edges.
* [RamseyMinimum](../MathProofs/Erdos151/RamseyMinimum.lean) proves the degree range at order fifteen. [RamseyTwenty](../MathProofs/Erdos151/RamseyTwenty.lean) gives the corresponding range at order twenty. In [RamseyMatching](../MathProofs/Erdos151/RamseyMatching.lean), each of the four high vertices has a cluster of low neighbors. Clusters of nonadjacent high vertices are joined by a perfect matching.
* [RamseyTopPairs](../MathProofs/Erdos151/RamseyTopPairs.lean) proves regularity on the high vertices. [RamseyThreeGroups](../MathProofs/Erdos151/RamseyThreeGroups.lean) constructs an independent six in three groups of four with perfect matchings. [RamseySquare](../MathProofs/Erdos151/RamseySquare.lean) applies this to exclude two disjoint edges, leaving a square.
* [RamseyRim](../MathProofs/Erdos151/RamseyRim.lean) separates the four vertices outside the high vertices and their clusters. [RamseyForce](../MathProofs/Erdos151/RamseyForce.lean) and [RamseyMiddle](../MathProofs/Erdos151/RamseyMiddle.lean) show how any nonadjacent pair of these four must meet both ends of a matching edge on each side. [RamseyMarked](../MathProofs/Erdos151/RamseyMarked.lean) forces the second square and the matched pairs it meets.
* [RamseyBridge](../MathProofs/Erdos151/RamseyBridge.lean) and [RamseyExit](../MathProofs/Erdos151/RamseyExit.lean) count the remaining edges. [RamseyFortyThreeEdges](../MathProofs/Erdos151/RamseyFortyThreeEdges.lean) proves `Floor20.impossible` and `Thin.fortythree_edges`. Applying the deletion counts gives `Thin.seventy_edges` on 26 vertices and `Thin.no118` on 34 vertices.
* [RamseyRegular119](../MathProofs/Erdos151/RamseyRegular119.lean) gives the 78-edge bound at order 27. A second supporting line forces degree seven throughout a 119-edge residual. Even the largest possible degree sum on a short row would then be just 35.

## Contact counts and the four open tests

* [RamseyContact](../MathProofs/Erdos151/RamseyContact.lean) counts one complete row together with the other five private groups. [RamseyReserve](../MathProofs/Erdos151/RamseyReserve.lean) and [RamseyHits](../MathProofs/Erdos151/RamseyHits.lean) give private counts at most 21, 20 and 18 for six, seven and eight empty labels. With eight empty and eighteen private labels there are at most 129 edges.
* [RamseyFiveCost](../MathProofs/Erdos151/RamseyFiveCost.lean) forces at least 37 incidences with five empty and 23 private labels on long rows. At 132 edges the restrictions for five and six empty labels remove two more count triples.
* [RamseyContactTests](../MathProofs/Erdos151/RamseyContactTests.lean) proves `ContactTests34.inventory` and `bound_from_contacts`. The next refinement supplies all four fields of `ContactTests34` from the narrower inputs below.

## Two deletions and the upper endpoint

* [RamseySecondCut](../MathProofs/Erdos151/RamseySecondCut.lean) proves `Thin.second119`. Each of the 34 first deletions leaves 26 vertices with 70 edges and minimum degree at least three. At least fourteen choices for the next deletion leave 19 vertices with 36 edges or 20 with 43. The theorem `Thin.eliminate119` would exclude this endpoint given a one-edge improvement at both small orders. It assumes both improvements.
* [RamseyOpposite](../MathProofs/Erdos151/RamseyOpposite.lean) recovers full saturation from the positive labels and computes the neighbor degree sum at the second endpoint. [RamseyOriented](../MathProofs/Erdos151/RamseyOriented.lean) uses the endpoint with larger sum. If a reversal is needed, the new residual has fewer edges. At 120 edges the orientation is compulsory.
* [RamseySilent](../MathProofs/Erdos151/RamseySilent.lean) studies doubles with no neighbor among the blank vertices. Such a double forces independence cap four on the blanks together with both private groups. [RamseyPartner](../MathProofs/Erdos151/RamseyPartner.lean) bounds the edges between these groups when their union with the blanks has twelve elements. [RamseyFivePairs](../MathProofs/Erdos151/RamseyFivePairs.lean) uses the three private vertices at the smaller mark to pay for distinct silent partners. Five blanks and 23 private vertices allow at most three doubles.
* [RamseySixCost](../MathProofs/Erdos151/RamseySixCost.lean) reserves a third row for six blanks and 21 private vertices. [RamseySixRows](../MathProofs/Erdos151/RamseySixRows.lean) counts the nonsingletons in the three full rows to force at least 37 incidences. [RamseySevenCost](../MathProofs/Erdos151/RamseySevenCost.lean) deletes two blanks missed by a group of three. With seven blanks and twenty private vertices at most two labels are doubles and there are at most 130 edges.
* [RamseyBoundary](../MathProofs/Erdos151/RamseyBoundary.lean) proves `BoundaryTests34.contacts` and `bound_from_boundary`. The inputs at that step are `OrientedShort34` at 120–130 edges and `BoundaryTest34` at 119–130, 131 and 132 edges, all outside the certified base family. See the [exact restrictions](../../VERIFY-179.md#one-order-of-residual-graph). The alternative `critical_from119` still needs a spanning copy in every critical residual with 119–132 edges.

### Two smaller groups

* [RamseyOffBudget](../MathProofs/Erdos151/RamseyOffBudget.lean) and [RamseyTwinRows](../MathProofs/Erdos151/RamseyTwinRows.lean) treat six blanks, twenty singletons and 36 incidences. A group of size two would force a second such group, with all four remaining entries in its row silent. The two rows would cost too much. The only remaining sizes are 4, 4, 3, 3, 3, 3.
* [RamseyFullPartners](../MathProofs/Erdos151/RamseyFullPartners.lean) charges a double to a full group after removing its neighbors among the blanks. [RamseyFiveTwins](../MathProofs/Erdos151/RamseyFiveTwins.lean) sums this charge over distinct partners. With five blanks and at most 37 incidences, 22 singletons force four full groups and two groups of three.
* [RamseyTwoSmall](../MathProofs/Erdos151/RamseyTwoSmall.lean) reserves a row when counting degrees at a smaller group. [RamseySharedPair](../MathProofs/Erdos151/RamseySharedPair.lean) shows that two copies of the pair of smaller marks cost at least three blank contacts. At 36 incidences [RamseyFiveSilent](../MathProofs/Erdos151/RamseyFiveSilent.lean) rules out a silent double involving any full group. [RamseyFiveEnd](../MathProofs/Erdos151/RamseyFiveEnd.lean) forces the only remaining pair to occur exactly once and derives a degree sum of at least 25 on three vertices of degree at most eight.
* [RamseyPartnerTests](../MathProofs/Erdos151/RamseyPartnerTests.lean) proves `Frozen.Rows.five_min` and `PartnerTests34.boundary`. The theorem `bound_from_partners` requires `OrientedShort34` and three instances of `PartnerTest34` with the refined counts. All four inputs are open.
* [RamseyFloorLift](../MathProofs/Erdos151/RamseyFloorLift.lean) assumes `SevenFloors`, either e(3,7,19) ≥ 37 with e(3,7,20) ≥ 44 or e(3,7,20) ≥ 44 with e(3,7,21) ≥ 51. Explicit averaging lines then give 71, 80 and 87 edges at 26, 27 and 28 vertices and `Thin.floor121` at 34. `bound_from_floors` takes `FloorTests34`, which replaces 120 by 121 in the short test and 119 by 121 in the sparse test. The floors are open.

### The last count triple

* [RamseyClasses](../MathProofs/Erdos151/RamseyClasses.lean) defines the class of a label and expresses the degree sums over classes by the numbers `links` of edges between two classes. A double raises the number of edges between its two private groups, and the blanks have at most t(t − 1) ordered edges among themselves. [RamseyInside](../MathProofs/Erdos151/RamseyInside.lean) restores the marks to the vertices with labels inside a set of marks and computes their degree sum.
* [RamseyFarkas](../MathProofs/Erdos151/RamseyFarkas.lean) proves the refutation rule for a system of rows `coeff · val ≥ bound` in nonnegative unknowns. [RamseyClassRows](../MathProofs/Erdos151/RamseyClassRows.lean) defines configurations, the kinds of rows, trees of cases and the piecewise check of a leaf. A configuration lists its labels, the size of each class and the ordered edge total as data; `Config.count` is the number of vertices in the class of a label. The configuration of a module is checked there as well: its labels are the blank, the six singletons and its double labels, each once, and every size is positive.
* [gen_trees.py](../../preprints/erdos151-h13/checks/gen_trees.py) converts the 21 trees of the [independent check](../../preprints/erdos151-h13/checks/silent_classes.json) into [RamseySilentTree00d](../MathProofs/Erdos151/RamseySilentTree00d.lean) to [RamseySilentTree20](../MathProofs/Erdos151/RamseySilentTree20.lean). The `d` module of a configuration holds its data, the `p` modules the kernel checks of its leaves in groups, and the last module its tree. [RamseySilentTrees](../MathProofs/Erdos151/RamseySilentTrees.lean) collects the 21 checked trees. The trees have 127 leaves.
* [RamseyClassSound](../MathProofs/Erdos151/RamseyClassSound.lean) proves that every kind of row follows from the frozen layer conditions and `Tree.sound`: a well-formed tree with checked leaves refutes its configuration. The conditions are the layer test, `Rows`, the blank coverage and the row neighbors of a labeling whose classes have the sizes of the configuration and whose ordered edge total is that of the configuration. The contact rows cover private groups of two, three and four vertices. Two further kinds of rows give the edge floor of the labeled vertices inside a set of marks without the marks, or note that they reach the cutoff; `thin_inside` proves their condition.
* [RamseyRename](../MathProofs/Erdos151/RamseyRename.lean) proves that a permutation of the marks preserves the frozen test, `Rows`, the blank coverage and the row neighbors, and moves any two distinct marks to 0 and 1.
* [RamseyDoubleGraphs](../MathProofs/Erdos151/RamseyDoubleGraphs.lean) enumerates the multigraphs with degrees 2, 2, 3, 3, 3 and 3 and proves the enumeration complete. [double_graphs.py](../../preprints/erdos151-h13/checks/double_graphs.py) writes [RamseyDoublePieceA](../MathProofs/Erdos151/RamseyDoublePieceA.lean) to [RamseyDoublePieceG](../MathProofs/Erdos151/RamseyDoublePieceG.lean) and [RamseyDoubleCover](../MathProofs/Erdos151/RamseyDoubleCover.lean): the kernel checks the 21 pieces against the independent check and a permutation and a representative for each of the 352 multigraphs. `Multi.covered_all` joins them.
* [RamseyClassMatch](../MathProofs/Erdos151/RamseyClassMatch.lean) defines a representative: a configuration with one leaf whose certificate the kernel has checked. `Config.plainE`, the condition on the configuration of a representative, does not ask for the six singletons: the singleton of an empty private group is not listed, as for 834 of the 4497 representatives at 131 edges, and `Config.count` gives its class the size zero. `ClassMatch.ctx` proves that a labeling whose classes have the sizes of the representative's labels gives a context for its configuration, and `Rep.refutes` proves that the representative's leaf refutes the labeling.
* [RamseySilentClasses](../MathProofs/Erdos151/RamseySilentClasses.lean) proves `Frozen.silent_six` and states `SilentTests34` and `bound_from_silent`. The second renaming is matched to a representative through `ClassMatch`. The other eleven triples at 132 edges remain open.
* [RamseyProfiles](../MathProofs/Erdos151/RamseyProfiles.lean) enumerates the profiles of the labels of two or three marks, by bit masks, with windows on the degrees at the marks (`Prof.enum`), and proves the enumeration complete (`Prof.mem_enum`). `Prof.imageMask_mask` computes the mask of the image of a set of marks under a renaming, and `Vec.mem_sorted` proves the enumeration of the sorted vectors of private-group sizes complete. The match below uses its bit masks and sorted vectors, and enumerates with fixed degrees through `RamseyCountEnum`.
* [RamseyPacked](../MathProofs/Erdos151/RamseyPacked.lean) defines the digit `Cnt.dig` of a natural number in a base and `Cnt.packL`, which packs a list of keys and values into one number. It proves how a digit behaves under an addition that carries nothing into it, that a packed number has its values at its keys and zeros elsewhere, and that `Nat.testBit` reads the digits in base two.
* [RamseyClassFast](../MathProofs/Erdos151/RamseyClassFast.lean) evaluates the coefficient of a row at a pair of positions from the positions themselves (`Kind.coeffN`, `pairCoeffN`) and from bit masks of the lists of positions of its kind (`Kind.masksN`, `Kind.coeffM`), with the theorems that identify these with `Kind.coeff`. `Leaf.check_ofN` and `Leaf.check_ofM` check a leaf in parts: the rows are plain with positive entries (`Leaf.okPart`), the combined coefficients are nonpositive on the unknowns in chunks (`Leaf.unkPartN`, `Leaf.unkPartM`), and the multipliers are nonnegative with a positive combined bound (`Leaf.restPart`).
* [gen_leaves.py](../../preprints/erdos151-h13/checks/gen_leaves.py) converts the 4497 certificates of the [exact check](../../preprints/erdos151-h13/checks/base_refutations.json) into [RamseyBase131T0M000](../MathProofs/Erdos151/RamseyBase131T0M000.lean) to [RamseyBase131T2M036](../MathProofs/Erdos151/RamseyBase131T2M036.lean): 226 modules of at most twenty representatives, 932 of (8, 16, 36), 2834 of (8, 17, 36) and 731 of (7, 19, 36), in the order of the certificate file, byte for byte as committed. A module defines each representative's configuration, the unknowns of its configuration, the rows and multipliers of its leaf, the bit masks of its lists of positions, and the kernel's check of the leaf in parts. Representative 35 of (8, 16, 36) has a tree with one alternative and two leaves. No leaf uses the lower bound on the edge total. The configuration lists exactly the classes of the check, so the unknowns are those of its system of rows. The leaves have 75,231 rows and up to 185 unknowns each. `Main` does not import these modules, because their objects take 1.7 GB together; the audit covers them in chunks.
* [RamseyCountPack](../MathProofs/Erdos151/RamseyCountPack.lean) packs the sizes of the classes of a labeling and of a configuration by the masks of their labels (`Cnt.packCls`, `Cnt.packCfg`) and the multiplicities of the pairs of marks (`Cnt.packPairs`); `Cnt.permute` is the image of a packed profile under a renaming of the marks, `Cnt.dig_permute` its digit at a label, and `Cnt.classSizes_of_pack` reads the sizes of the classes from an equality of packed profiles.
* [RamseyCountEnum](../MathProofs/Erdos151/RamseyCountEnum.lean) enumerates the multiplicities of the fifteen pairs of marks with given degrees at the marks, with windows on the remaining degrees, as a test of membership in a list of packed profiles; `Cnt.enum_spec` proves the enumeration complete. It is the counterpart of `Prof.enum` and `Multi.mem_enum` for the sizes of the classes at the pairs of marks.
* [RamseyCountLabels](../MathProofs/Erdos151/RamseyCountLabels.lean) proves what the passage from a labeling to a representative needs on the labels: the vertices of at least two marks and the partition of the 34 vertices into blanks, singletons and the rest; at 36 incidences no label has more than three marks and the vertices of three marks number `36 − once − 2 (34 − blank − once)`, when that excess is at most one (`Frozen.label_sizes`); every row has six vertices when every row has at least six (`Frozen.rows_six`); a row is its private group, its pairs and its triples (`Frozen.card_row_split`); and, when no private group has more than four vertices, `Frozen.sorted_groups` renames the marks so that the sizes of the private groups do not increase and form one of the sorted lists of `Vec.sorted`.
* [RamseyCountMatch](../MathProofs/Erdos151/RamseyCountMatch.lean) proves the passage from a labeling to a representative. `Leaf.check_at` moves a checked leaf without the lower total to every smaller edge total. `Cnt.Refuted m K` says that no labeling whose classes have the sizes packed in `K` passes the frozen test with at most `m` ordered edges; `Rep.dead` and `Rep.dead_tree` prove it for a representative, and `Cnt.Dead.image` for its image under a renaming of the marks. `Cnt.matchAll` checks one representative and one renaming for each profile of an enumeration, `Cnt.enum_split` joins an enumeration from pieces, and `Cnt.Covered.no_labeling` concludes for a count triple with 36 incidences.
* [gen_cover.py](../../preprints/erdos151-h13/checks/gen_cover.py) writes [RamseyCover131T0V00](../MathProofs/Erdos151/RamseyCover131T0V00.lean) to [RamseyCover131T2V05](../MathProofs/Erdos151/RamseyCover131T2V05.lean): 29 modules, one for each triple and each sorted vector of private groups. In each the kernel repeats the enumeration for every label of three marks and checks the matches, 45,905 profiles in all.
* [RamseyBase131](../MathProofs/Erdos151/RamseyBase131.lean) joins the 29 modules in `Frozen.base_triples` and states `PartnerTestBase`, `BaseTests34` and `bound_from_base`. `Main` does not import it, since it needs the objects of the 226 leaf modules.
* [RamseySevenMatch](../MathProofs/Erdos151/RamseySevenMatch.lean) reduces (7,19,37) to coverage. Import [RamseySevenCover](../MathProofs/Erdos151/RamseySevenCover.lean) for `Cnt.Remaining37.covered`. It removes the first 6,924 ordered groups of §83. This covers every quadruple and every repeated triple at all six vectors. At the five vectors other than 433333 it also covers every pair containing mask 7 in either position. [RamseySevenMoves](../MathProofs/Erdos151/RamseySevenMoves.lean) adds all pairs containing a triple equivalent to 7 under permutations preserving private sizes and completes the two vectors starting with 4444. [RamseySevenOrder](../MathProofs/Erdos151/RamseySevenOrder.lean) proves `Cnt.OrderedRemaining37.remaining` by invariance under permutation of the large labels. `Cnt.four_equal_group` verifies exhaustion at 444421 and 444430. [RamseySevenThree](../MathProofs/Erdos151/RamseySevenThree.lean) covers another 600 increasing groups. [RamseySevenTail](../MathProofs/Erdos151/RamseySevenTail.lean) proves `Cnt.tail_group` at 444331. [RamseySevenTwos](../MathProofs/Erdos151/RamseySevenTwos.lean) and [RamseySevenMiddle](../MathProofs/Erdos151/RamseySevenMiddle.lean) finish 444322 and 443332. [RamseySevenFinal](../MathProofs/Erdos151/RamseySevenFinal.lean) matches the last 600 increasing groups at 433333 assuming the 105 contact cases.
* [RamseySevenContact](../MathProofs/Erdos151/RamseySevenContact.lean) proves the deletion bound and its supporting lines. [RamseyContactCertificate](../MathProofs/Erdos151/RamseyContactCertificate.lean) checks the lines, integer splits and Farkas leaves. [RamseyContactProofs](../MathProofs/Erdos151/RamseyContactProofs.lean) supplies all 105 cases. Import [RamseySevenComplete](../MathProofs/Erdos151/RamseySevenComplete.lean) for `Cnt.covered_seven`, `Frozen.seven_triple` and `bound_from_four_triples`. The remaining inputs are `OrientedShort34`, `PartnerTestSeven 119 130`, `PartnerTestSeven 131 131` and `PartnerTestOpen 132 132`.


## Tight deletions and the single remaining floor

Import [RamseyCutTests](../MathProofs/Erdos151/RamseyCutTests.lean) for this extension of the four-triple result.

* [RamseyFifty](../MathProofs/Erdos151/RamseyFifty.lean) proves `Thin.fifty_edges` at 21 vertices with independence cap six. Equality at 49 would give seven degree-four vertices inducing a two-regular graph. The high neighbors of two adjacent low vertices force an independent seven.
* [RamseyDualCuts](../MathProofs/Erdos151/RamseyDualCuts.lean) lifts that floor at caps seven and eight. The lines in `Thin.count_cuts` credit only the deletions that attain a specified minimum. [RamseyCutFloors](../MathProofs/Erdos151/RamseyCutFloors.lean) proves `Thin.double_cut` and `no_108` at order 33.
* `unlisted109` reduces the ordinary seven-mark test of Remaining41 to 109–121 edges. `bound_from_twenty` uses the open hypothesis `SixFloor 20 44` to start both lower ranges at 121 while retaining the four exclusions through 131. Under the same hypothesis `critical121` and `census121` start the respective critical tests at 121. The 42- and 43-vertex floors at cap nine are 175 and 189.
