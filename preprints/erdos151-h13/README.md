# Erdős #151 at H = 13

[Manuscript, 540 pages](paper.md) · [TeX supplement](active-transfers.tex) · [Main PDF](paper.pdf) · [Supplement PDF](active-transfers.pdf) · [Proof map](../../lean/docs/erdos151-h13.md) · [Verification](../../VERIFY-179.md#tranche-115-2027-01-01)

**Tranche 98 · Order-free theorem verified in Lean.** If G is K₄-free and H(n) = 13, a set of at most n − 13 vertices meets every inclusion-maximal clique of size at least two. [The proof](../../lean/MathProofs/Erdos151/RamseyAllH13.lean) has no order assumption. Lean also checked [the extension to two small vertices](../../lean/MathProofs/Erdos151/RamseyTwoCenters.lean) in each undetermined four-clique. Both PDFs reach §1066. The TeX supplement has 297 pages.

The [standalone replay](checks/README.md#replaying-the-order-free-proof) replaces the two long interval modules with price proofs of all four block statements. The [log](checks/tranche98-lean.log) gives fresh build results and the axiom audit over all 415 modules. The ordinary whole-project build and the old interval chains remain unverified.

## Tranche 115 · Checking pocket joins and row packs

**PARTIAL.** [Sections 1055–1066](paper.md) reduce the four tests of §169 to three [local coverage statements](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-115). The [joint proof](checks/apply115.py) uses the three floors and the prices from tranche 114. Its [serial build and axiom audit](checks/tranche115-lean.log) cover 231 modules and 4,775 constants.

* For the 59,601 matrices supplied by the pocket search, Lean checks 59,583 independent eights and 18 permutations onto two priced graphs.
* For cuts on 25 vertices with 67 or 68 edges, Lean checks 101 row packs. At 69 edges it checks 35,324 rejections using missed independent sets and 57 numberings onto the thirty graphs of §1053.
* At 131 edges the cut floors at degrees seven and eight imply minimum degree six. With b sixes there are at least 12 − 3b qualifying roots adjacent to two sevens. At 132 the corresponding count is at least four adjacent to one seven in the remaining layer case. Outside the copy case the lower catalogue forces every edge internal to these cuts to be critical in the full graph.

[Replay](checks/README.md#replaying-tranche-115) · [External counts](checks/tranche115-external.log) · [Verification](../../VERIFY-179.md#tranche-115-2027-01-01). Coverage of the pocket joins and lower packs and the upper bounds on unaccounted critical roots remain open. The full generated copy, bridge, contact and endpoint chains remain **UNVERIFIED**. General Erdős #151 is open.

## Tranche 114 · The three floors and all pocket prices

**PARTIAL.** [Sections 1043–1054](paper.md) prove the edge bounds 37, 44 and 51 for triangle-free graphs of independence number at most six and orders 19, 20 and 21. Two integer lists suffice for the four possible tight extensions. A binary tree argument checks all 33 pocket price lists and a shared list for the two 132-edge exceptions. The [fresh serial Lean build and audit](checks/tranche114-lean.log) cover 183 modules and 4,273 constants.

The [joint proof](checks/apply114.py) now has a route through three [forward coverage statements](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-114). One concerns the pockets, one concerns maximal restorations at 25/67 and 25/68, and one asks for enough roots reaching the thirty graphs at 25/69. Here 25/69 means 25 vertices and 69 edges after deleting a vertex and its neighbors. At 131 edges at least twelve such roots are forced under the cut floors. At 132 at least four are forced in the remaining layer case. The [reverse calculation](checks/tranche114-external.log) starts from known copies and supplies no example at 131.

[Replay](checks/README.md#replaying-tranche-114) · [Verification and remaining work](../../VERIFY-179.md#tranche-114-2027-01-01). All four tests remain conditional. The full generated copy proof and original bridge, contact and endpoint chains remain **UNVERIFIED**. General Erdős #151 is open.

## Tranche 113 · Two marked tests and five completed searches

**PARTIAL.** [Sections 1023–1042](paper.md) show how one family of maximal graphs can supply the copy step at 129, 130 and 131 edges. The [fresh isolated Lean build](checks/tranche113-lean.log) verifies a joint implication for the four tests. The audit covers 115 modules and 3,355 constants. Numbering and finite comparisons remain inputs.

* **132 edges.** The bound already assumed at a six removes 26/75 from the endpoint. For 25/66 and 26/76 count the degrees of four independent marks with exactly two blanks. The [25/66 scan](checks/marks25_113.log) found no such marks among 56,589,545 independent quadruples. Lean checks the [fifteen 26/76 records](../../lean/MathProofs/Erdos151/RamseyTrace113.lean). All have degree sum at least 26 against 24 for a placement. Both list coverage proofs remain open.
* **131 edges.** All [five remaining runs](checks/tranche113-external.log) finished on the supplied core streams. Of 19,964,736 exact lists, 3,808,565 retained the designated minimum. None completed the outer pair test. Only the earlier 401 records remain across the cases in §1016. Lean checks the cut witnesses on their 45 representatives and on the single-edge deletions from six enlarged graphs at 26/76. These checks need coverage and the three cap-six floors.
* **Other tests.** The [39 enclosed graphs and two exceptions](../../lean/MathProofs/Erdos151/RamseyCatalog113.lean) suffice for the sparse test given forward coverage. The [33 price lists](checks/pocket113.log) for short contacts pass the external checks. Lean checks their total bounds and still needs numbering, mask membership and row comparisons.

[Proof map and remaining inputs](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-113) · [Verification](../../VERIFY-179.md#tranche-113-2027-01-01) · [Replay](checks/README.md#replaying-tranche-113). The full generated copy proof and original bridge, contact and endpoint chains remain **UNVERIFIED**. All four formal tests and general Erdős #151 remain open. Earlier entries report the state at each checkpoint.

## Tranche 112 · Three marked deletions at 132 edges

**PARTIAL.** Sections 1011–1022 give a conditional proof of the 132-edge endpoint. The [fresh isolated Lean build](checks/tranche112-lean.log) covers both endpoint reductions, the common pocket implication and the single-blank price. The axiom audit covers 94 modules and 2,621 constants. The full chains remain **UNVERIFIED**.

* **132 edges.** The linked cut now comes from the given layer. Counting the two row sums gives at most 108 for the nine prices against a required 109. It suffices to rule out [three placements](../../lean/MathProofs/Erdos151/RamseyPlaced112.lean) after a single vertex deletion in a triangle-free graph of order 33 and independence number at most eight. The remaining orders and edge counts are 25/66, 26/75 and 26/76.
* **131 edges.** At minimum 94 choose a seven if possible. Otherwise at least four sixes minimize. With the earlier coverage assumptions and external checks, this leaves **18/33, 19/39, 19/40, 19/41 and 20/46**. The [sample](checks/tranche112-external.log) covers 136 of 8,652 cores at 18/33. The stronger bound of five sixes in §§1017–1018 is written only.
* **Short contacts.** The proof that a common cover through 80 implies the contact test now passes Lean. That cover remains an input. The separate price of 86 also needs the degree-four exclusion.

The [four formal tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-112) and general Erdős #151 remain open. See the [verification record](../../VERIFY-179.md#tranche-112-2027-01-01) and [replay instructions](checks/README.md#replaying-tranche-112). Earlier entries describe the state at each checkpoint.

## Tranche 111 · Two roots at 131 edges

**PARTIAL. New Lean is UNVERIFIED.** Sections 993–1010 give an alternative to placing the six marks at 131. Under §§955–956 there are at least two degree-seven vertices whose own load and neighbors’ loads all equal two. Deleting either closed neighborhood leaves 26 vertices with 77 edges. The seven rows to restore are five sevens and two sixes. Each must meet exactly one of the seven low columns.

The [eight external searches](checks/tranche111-external.log) retain 730,998 minimizing lists on the supplied cores. Just 401 extensions restore the column degrees and all fail the row condition. A second enumeration agrees on the two branches supplying them. A degree count lets us replace an 18/33 minimum by a tie. Assuming coverage, the five remaining order/edge pairs are **19/39, 19/40, 19/41, 20/46 and 20/47**. This route still needs the initial deletion and copy inputs. The earlier four marked profiles remain open.

* **One blank at order 27.** The degree-four exclusion and the earlier cover through 80 give the price 86 without §966. Alternatively, under §966 a check on 100 local records and 13 numerical cases avoids the cover. Both require the marked structure of §993.
* **132 edges.** Counting the complementary double in the separation argument gives the upper bound 108 against 109 without bounds on outsider degrees. The marked prices and the linked restoration still require proof.

[Replay instructions](checks/README.md#replaying-tranche-111) · [Static inspection](checks/tranche111-static.log) · [Four open hypotheses](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-111). No new build or axiom audit ran. General Erdős #151 remains open.

## Tranche 110 · A common pocket cover and a corrected count

**PARTIAL. New Lean is UNVERIFIED.** The load sum in §967 omitted the edges from deleted low vertices to deleted high vertices. Both texts now give the corrected identity. Sections 979–985 recover **42 of 189** inventories at 131 edges by a different argument. At 42 incidences every six-entry row must use a spare. The proof needs the marked prices, including 86 at order 27 for a single blank with four full private groups and six distinct pairs. All four profiles remain open.

* **Short contacts.** Integer prices on independent sevens exclude seven rows on the two 79-edge layouts. The [full 80-edge join](checks/blank110.py) gives 281 outputs on 31 additional layouts. On the combined set of 33, every row misses a seven and no compatible six exists. This gives an external test for both the short contact and the single blank. Proving the cover in Lean remains necessary.
* **132 edges.** Sections 986–988 extract a linked good pair on the six marks. The five surviving doubles have degree sum at least 24. The nine prices must total at least 109 but have room for at most 108. The reduction still needs the marked floors 67 and 77 and the linked restoration with its contact bounds.
* **130 and 131 edges.** A separate [catalogue on 25 vertices](checks/sparse110.py) gives 92 compatible lists. Thirty fail a subset test, 58 force a reference copy and four exceed budget 55. These tables come from deleting vertices of known graphs. Forward coverage remains open, as does the tied 25/67 stage. The budget-56 counterexamples stand.

[Replay instructions](checks/README.md#replaying-tranche-110) · [External calculations](checks/tranche110-external.log) · [Source inspection](checks/tranche110-static.log) · [Four open tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-110) · [Verification](../../VERIFY-179.md#tranche-110-2027-01-01)

## Tranche 109 · A minimum at 27 and two pocket layouts

**PARTIAL. New Lean is UNVERIFIED.** Under the earlier cap-six covers and starting floors, §§963–966 raise the minimum edge count for a triangle-free graph on 27 vertices with independence cap seven to 85. The [explicit example](checks/cores109.py) attains it. All 21,492 inputs at 84 give zero exact extensions. The calculation at 85 treats eight selected deletion cases only.

At 131 edges §§967–968, with the correction in tranche 110, leave **42 of 189** inventories up to mark permutation, down from 51. The four profiles still have 7, 23, 5 and 7 survivors in the order listed in tranche 108. At 132 edges §§969–976 avoid the 25/67 placement test. With the new floor the five remaining doubles must be independent and need at least 14 contacts where at most 13 are available. A second proof keeps the earlier floor of 84. Both require the indicated marked prices and coverage.

In §§977–978 the eighteen ordinary pocket outputs reduce to two explicit graphs. Each permits at most five compatible rows, and the special 80-edge join is empty. The [contact reduction](../../lean/MathProofs/Erdos151/RamseyContact109.lean) asks for the two-layout cover, the special exclusion and two Boolean checks. All four formal tests and general Erdős #151 remain open.

[Replay instructions](checks/README.md#replaying-tranche-109) · [External checks](checks/tranche109-external.log) · [Source inspection](checks/tranche109-static.log) · [Four open tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-109)

## Tranche 108 · A deletion at seven and a row of length six

**PARTIAL. New Lean is UNVERIFIED.** At 131 edges §§951–960 reduce the seven remaining external profiles to four under the stated numbering, cut and copy assumptions. The full 26/76 enumeration forces a seven to leave at least 77 edges when every eight leaves at least 69. A distance-two count then rules out degree six. One row of length six suffices for the five smaller profiles with only singleton and double nonempty labels.

The remaining profiles are (0,24,44), (1,23,43), (1,24,42) and (2,22,42), in the order (blanks, private vertices, incidences). In §961 the separate **marked** price 77 applies only through a row of length six with at most two blanks. The joint expense test leaves 51 of 189 arrangements up to mark permutations. None of the four profiles is settled by this test.

Sections 943–944 use the nine full placements at order 25 to give a second argument at 132 edges. Sections 945–950 weaken the assumptions on the two-blank comparison at 41 incidences and independently exclude (2,24,42) with the earlier degree-six floor. The four formal tests and general Erdős #151 remain open.

[Replay instructions](checks/README.md#replaying-tranche-108) · [External checks](checks/tranche108-external.log) · [Source inspection](checks/tranche108-static.log) · [Four open tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-108)

## Tranche 107 · Counting losses outside three neighborhoods

**PARTIAL. New Lean is UNVERIFIED.** At 131 edges the degree-seven and degree-eight deletion floors alone force at most two vertices of degree six. For three such vertices, the load on the vertices missed by all three would exceed its upper bound by at least two. Sections 931–932 give the [direct argument](../../lean/MathProofs/Erdos151/RamseyFew107.lean).

Sections 933–940 use the additional degree-six floor and the stated numbered covers. The stronger restoration bounds at orders 24, 25 and 26 exclude (2,23,41) and (2,24,41) externally. Each of the twelve final cases has three targets requiring common neighbors and one unit of excess. [Seven profiles](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-107) remain externally. All four formal tests and general Erdős #151 remain open.

[Replay instructions](checks/README.md#replaying-tranche-107) · [External checks](checks/tranche107-external.log) · [Static inspection](checks/tranche107-static.log) · [Verification](../../VERIFY-179.md#tranche-107-2027-01-01)

## Tranche 106 · A local proof at 132 edges

**PARTIAL. The new Lean sources are UNVERIFIED.** Sections 917–930 give a two-floor reduction for the census through 130 edges. At 131 they replace the 84-edge input to the forty-incidence comparison by a count on the vertices below eight, and recover the aggregate gain directly from the individual restoration floors. Nine profiles remain externally.

At 132 edges the unrestricted budget-56 assumption in the previous alternative is false. [Two explicit graphs](checks/critical106.py) show why. The replacement argument needs a 68-edge floor only for order-25 restorations through a good six. Among the numbered tables there are nine placements to test. [None extends](checks/few106.py) to seven compatible rows. That floor forces two good rows to have more contacts than the eight doubles can support. The argument depends on the stated table coverage and endpoint hypotheses.

[Replay instructions](checks/README.md#replaying-tranche-106) · [External checks](checks/tranche106-external.log) · [Static source scan](checks/tranche106-static.log) · [Four open tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-106)

The full copy, bridge, contact and endpoint chains remain **UNVERIFIED**. General Erdős #151 is open.

## Tranche 105 · Two starting floors and a weighted deletion count

**PARTIAL.** Sections 907–916 reduce the 129-edge uniqueness argument and the low end of the short contact test to floors at degrees seven and eight. At 131 edges the upper comparison follows from the graph constraints and the lower one follows from a single aggregate gain bound. Under the 132-edge endpoint hypotheses the uniform alternative is impossible. At least two of eighteen specified deletions leave 68 or 69 edges.

The [Lean audit](checks/tranche105-lean.log) covers 202 modules and 5,672 constants. The [alternative copy stream](checks/tranche105-stream.log) reduces the number of packed maps from 2,746,530 to 1,435,241. The [external search](checks/tranche105-linked.log) excludes both three-blank profiles left in §903 under the preceding assumptions. Nine profiles remain externally at 131. All [four formal tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-105) remain open. The full copy, bridge, contact and endpoint chains are **UNVERIFIED**. General Erdős #151 remains open. [Replay instructions](checks/README.md#replaying-tranche-105)

## Tranche 104 · A partial colouring and tight deletions

**PARTIAL.** Sections 896–906 give certificates for [one ordinary 25/67 table](checks/paint104.py) and [the full last cut page](checks/page104.py) and sharpen the [four open tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-104). A graph satisfying the short contact hypotheses has at most 135 edges. The sparse reduction needs two finite stages. The 131-edge parity argument drops two starting floors, and the 132-edge reduction separates a case with all 26 degree-eight deletions leaving 70 edges.

The [kernel record](checks/tranche104-lean.log) covers 211 modules and 5,844 constants. The [external placement test](checks/tranche104-linked.log) removes 327 further inventories, leaving 308 and 175. Both profiles survive. The full copy stage and the original bridge, contact and endpoint chains remain **UNVERIFIED**. General Erdős #151 is open. [Replay instructions](checks/README.md#replaying-tranche-104)

## Tranche 103 · Local bounds and conditional reductions

**PARTIAL.** Sections 887–895 give a direct mass bound, the parity argument at 131 edges and integer contradictions at 132. The [kernel log](checks/tranche103-lean.log) covers the last 30 modules of the 189-module framework replay, the list-based spoke check, all five positive layouts and a short Seed100 replay. The independent domination number of every triangle-free spanning extension of the reference is exactly seven.

The [isolated replay](checks/README.md#replaying-tranche-103) checks the copy proof with ten branch inputs and reductions for [all four open tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-103). The full copy stage and the original bridge, contact and endpoint import chains are **UNVERIFIED**. The [external replay](checks/tranche103-external.log) removes 257 of 1,067 inventories at 131 edges. Both profiles survive. General Erdős #151 is open.

## Tranche 102 · A colour-bounded spoke certificate

**PARTIAL. Soundness and implication verified; the kernel cost of the new certificate UNVERIFIED.** Sections 884–886 replace the tail filter of `excludes` in the spoke test by a greedy colouring of the candidate signatures and a branch that ends when the remaining colour classes are too few for a clique. [RamseyColor102](../../lean/MathProofs/Erdos151/RamseyColor102.lean) passes [the pinned Lean at trust level 0 with warnings as errors](checks/README.md#the-colour-bounded-spoke-search) in 2.7 seconds; its 103 constants depend on the standard axioms only. `spokeCheck_of_color` turns a certificate of the new check into `spokeCheck k d g = true`, so the cut pages could use it and `Guard100.copy` would consume them unchanged.

No decision of the new check on a real table ran in the kernel, the generator is unchanged, and no cut or interval page was built. An [external count](checks/tranche102-nodes.log) on 75 tables gives about 345 times fewer elementary steps for the search part of a certificate. The tranche 101 framework closure was rebuilt on the tranche host as far as 159 of 189 modules, beside a kernel micro-benchmark that the coordinator stopped after 7.5 hours; that build adds nothing to the tranche 101 verification.

Formal copy coverage, [all four separate tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-102) and general Erdős #151 remain open.

## Tranche 101 · Kernel checks of the copy framework

**PARTIAL. Framework verified, finite certificates of the 25/67 stage UNVERIFIED.** The slope-two 14/23 cover and the 172,534 numbered tables of the 19/40 family are verified. The hand-written sources of tranches 99 and 100 pass [the pinned Lean at trust level 0 with warnings as errors](checks/README.md#kernel-checks-of-the-copy-framework) on nibbles under the 12 GiB lane limit with `-M24576`. The [build log and axiom audit](checks/tranche101-lean.log) cover 380 built modules and 7,683 constants, the 206-module framework closure among them; only propositional extensionality, classical choice and quotient soundness occur. Six older modules needed lint repairs and were rebuilt.

[Guard100.copy](../../lean/MathProofs/Erdos151/RamseyGuard100.lean) turns the stages at 25/67 into `Erdos151.MarkSums.Copy67`, and [Seed100.of_images](../../lean/MathProofs/Erdos151/RamseySeed100Bridge.lean) turns the 19/40 images into a known family. Both implications, [the 1,588 tables of the slope-two 14/23 cover](../../lean/MathProofs/Erdos151/RamseySeed100.lean) and the 173 [generated table modules](checks/stream100.py) of the 19/40 family are kernel-checked with the standard axioms only.

One generated interval page passed after 24 minutes at 10.8 GiB, 1.2 GiB below the lane limit. The other 943 pages at 19/40 are **UNVERIFIED**.

The first cut page of the 25/67 stage reached 8 GiB after 16 minutes and was stopped. The 25,554 cut pages, 925 raw map modules, 10,445 interval modules and the root `RamseyCopy100` are **UNVERIFIED** and need a coordinator decision on a longer run or a cheaper certificate. See [the log](checks/tranche101-lean.log).

Formal copy coverage, [all four separate tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-101) and general Erdős #151 remain open. The earlier order-free theorem and its extension use none of these modules.

## Tranche 100 · Second copy check and eleven profiles at 131

**PARTIAL. New Lean UNVERIFIED.** Sections 864–879 give a second external check that a degree-eight deletion leaving 67 edges forces a spanning copy of the reference. The [decoder](checks/decode100.cpp) reads the generated numberings and matches the forward counts in all nineteen branches. On the 613,285 final tables, reserving a row that meets every independent seven leaves just 449 negative tables needing a smaller witness. [One independent six per table](checks/guards100.txt) rejects all 5,932 remaining lists on them. The five positive layouts retain the eight supported lists.

In every triangle-free spanning extension of the reference, the smallest independent dominating set has size seven. The five centers of the short test therefore preclude a copy. At 131 edges the [gain comparison](checks/endpoint100.py) and [private row matching](checks/triples100.py) exclude five of the sixteen profiles remaining after tranche 99. [Two further profiles](checks/linked100.py) require one or two rows of length six, with an intersection if there are two.

The [replay](checks/README.md#numberings-and-reserved-rows) streams the proposed copy proof without creating a large source tree. The 12 GiB lane limit precluded the required 24 GiB Lean run. There is no new build or axiom audit. Formal copy coverage, [all four separate tests](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-100) and general Erdős #151 remain open. The earlier theorem and its extension use none of the new searches.

## Tranche 99 · External census through 130 edges · New Lean UNVERIFIED

Sections 844–863 give [the unrestricted replay](checks/README.md#unrestricted-copy-test-and-high-branches). On all 613,285 numbered 25/67 tables, eight enlarged lists pass. They give the five known layouts and force spanning copies without using a 129-edge floor. The [new conditional proofs](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-99) have no fresh Lean build or axiom audit. See the [external log](checks/tranche99-external.log).

The external searches now cover all twelve unmarked branches at 130 edges. They exclude all 1,097,404 assigned tables at 19/39 and all 279,649 at 18/34. The [124 witnesses](checks/nines99.txt) certify the individual rejections on the fifteen 18/34 tables reaching the budgeted test. With the earlier branches, §§858–859 give **four isomorphism classes** of triangle-free graphs on 34 vertices with 130 edges and independence number at most eight. They arise by adding one edge to the 129-edge reference.

At 131 edges the same searches cover 55 entries on a 68-edge cut. A graph without a spanning copy must have at least twelve degree-eight deletions leaving 69 edges. [The parity count](checks/endpoint99.py) rules out (3,24,41) in addition to the five earlier external exclusions. Sixteen profiles remain.

## The price and layout proofs

Sections 828–831 cover 1,854 budget decisions. The method checks all independent rows by integer arithmetic. For the thirteen exceptional tables the prices change as rows are discarded. The [six inputs](../../lean/MathProofs/Erdos151/RamseyActiveInputs.lean) now include the 65-edge floor at order 25 without a minimum degree assumption. The 60-vertex witness then removes the order restriction in §179.

Sections 834–837 give [all five positive 25/67 layouts](../../lean/MathProofs/Erdos151/RamseyCover98.lean) and [one test for the three outside budgets](../../lean/MathProofs/Erdos151/RamseyOutside98.lean). All eight spanning maps are accounted for. The [negative sample](checks/README.md#the-five-layouts-and-a-negative-sample) includes a Lean proof on one table. Formal coverage still needs numbering and the outside exclusions.

## Separate tests · PARTIAL

The [four original Lean hypotheses](../../lean/docs/erdos151-h13.md#four-lean-hypotheses-after-tranche-99), formal coverage for the copy tests and general Erdős #151 remain open. The verified order-free theorem uses none of these hypotheses.

The census bypasses the short-layer obstruction and excludes the long layers without a copy through 130 edges externally. The stronger standalone short test and the 132-edge endpoint have earlier external exclusions. The [count in §§840–841](../../lean/MathProofs/Erdos151/RamseyEndpoint98.lean) identifies the required deletion roots under the linked-six hypotheses.

Earlier stages follow. The order-free replay above supersedes their verification limits.

## Two external exclusions at 130

[Sections 814–815 and 818–825](paper.md) treat [18/33](checks/README.md#completing-the-1833-stream) and [19/40](checks/README.md#all-minimum-roots-at-1940). None of the 5,222,623 assigned tables admits an actual list. A reverse check on 19/40 recovers all 44 range outputs from 2,043 minimizing roots. Lean checks the [parity](../../lean/MathProofs/Erdos151/RamseyParity97.lean) and [overlap](../../lean/MathProofs/Erdos151/RamseyOverlap97.lean) bounds. It also [restricts the short test](../../lean/MathProofs/Erdos151/RamseyContact97.lean) at eighteen contacts.

## The previous split at score 76

[Sections 796–799](paper.md) test 18/32 and 19/38 on [4,930,300 distinct numbered tables](checks/README.md#the-two-branches-at-score-76). All five lists at 130 edges contain the reference graph. The reverse search agrees at 130, 131 and 132 in these two branches.

[Sections 800–805](active-transfers.tex) give the [exact score balance](../../lean/MathProofs/Erdos151/RamseyHigh96.lean) and [tie rule](../../lean/MathProofs/Erdos151/RamseyPriority96.lean). At 130, a graph with such a high-score cut [cannot contain the reference](../../lean/MathProofs/Erdos151/RamseyNoHigh96.lean). Thus the copy claim on these four branches is [equivalent to their exclusion](../../lean/MathProofs/Erdos151/RamseyPartition96.lean). These implications passed Lean. The [samples](checks/README.md#the-four-higher-score-samples) had no surviving list. The full exclusions at 18/33 and 19/40 were completed externally in §§818–825.

[Sections 792–795](paper.md) revisit [the two large row exclusions](checks/README.md#first-row-intervals-at-1938-and-2045) where the earlier build exited 137. Fresh checks cover the interval lemmas, the first part of each chain and selected cases. The two full chains and the [conditional bridge](../../lean/MathProofs/Erdos151/RamseyHigh96Bridge.lean) remain unverified.

## Five sixes and four branches at 130

[Sections 782–785](paper.md) rule out five vertices of degree six when each degree-eight cut leaves at least 68 edges. [Deleting the two sevens](../../lean/MathProofs/Erdos151/RamseyDouble96.lean) forces 24 contacts in 22 places. At saturation this removes (3,24,43), (4,23,42) and (5,22,41). The [independent check](checks/five96.py) regenerates the six layouts used in the proof.

[Sections 786–791](active-transfers.tex) test 18/30, 18/31, 19/37 and 20/44 on 413,889 distinct numbered tables. All fifteen 130-edge lists admit a spanning copy. The [rooted comparison](checks/reverse96.py) also finds two graphs at 132 edges with no such copy. The [alternative reduction](../../lean/MathProofs/Erdos151/RamseyWindow96.lean) concerns 130 only. Sections 796–799 treat two of the six inputs left at §791. See the [verification record](../../VERIFY-179.md#tranche-96-2026-12-30).

## Five blanks at 130 and four at 131

[Sections 760–765](paper.md) revisit the three seven-row lists with just 44 forced entries. [A missed triple in each](../../lean/MathProofs/Erdos151/RamseyRecheck95.lean) raises the floor after deletion at degree seven on 33 vertices with 117 edges. At 130 edges, excluding smaller cuts forces [at least six degree-eight deletions leaving 68](../../lean/MathProofs/Erdos151/RamseyCuts130.lean). The [minimum-score search](checks/window95.py) removes the empty 17/24 branch. The [separate eight-row replay](checks/branch17.py) excludes the other two branches on 17 vertices externally at 130. This left the ten outer branches considered in tranche 96.

[Sections 766–773](active-transfers.tex) use [the single spare degree](../../lean/MathProofs/Erdos151/RamseyPrice95Contacts.lean) and [the net gain on fifteen pairs](../../lean/MathProofs/Erdos151/RamseyNet95.lean) to eliminate (5,p,40) for p from 18 through 22 at 130 under §758. [Sections 774–781](paper.md) exclude (4,p,40) for p from 20 through 22 at 131 by [testing placements](checks/endpoint95profiles.py) on the restored cuts. See the [replays](checks/README.md#seven-rows-at-equality) and [verification record](../../VERIFY-179.md#tranche-95-2026-12-28).

## Forty incidences and the graph at 129 edges

[Sections 742–747](paper.md) count pairs of a six and a seven meeting once. The higher floor on each such pair rules out 39 incidences. At 131 edges, four blanks and 40 incidences, [the placement and private-row tests](checks/endpoint94.py) rule out 23 and 24 private vertices externally.

[Sections 748–755](active-transfers.tex) force [at least four cuts at 67](../../lean/MathProofs/Erdos151/RamseyCuts129.lean) at 129 edges away from a spanning copy of the reference graph. At excess six [the two sevens](../../lean/MathProofs/Erdos151/RamseyShared94.lean) share at least two eights. [The contact count](checks/excess94.py) leaves one of the seven profiles, (4,24,42), with 174 candidate assignments. The separate 25-vertex search uses [three minimum-score reductions](../../lean/MathProofs/Erdos151/RamseyWindow94.lean).

[Sections 756–759](paper.md) then exclude **every 129-edge entry** externally. Across 613,285 tables, all seventeen restorations on five tables contain a spanning copy of the reference graph. This gives uniqueness at 129 edges up to isomorphism for triangle-free graphs on 34 vertices with independence number at most eight. The [alternative reduction](../../lean/MathProofs/Erdos151/RamseySparse130.lean) assumes this [unmarked copy test](../../lean/MathProofs/Erdos151/RamseyCopy67Bridge.lean) to isolate 130. See the [conditional theorem](../../lean/MathProofs/Erdos151/RamseySparse94.lean), [replays](checks/README.md#forty-incidences-and-six-sparse-exclusions) and [verification record](../../VERIFY-179.md#tranche-94-2026-12-28).

## The last profile at 132 edges

[Sections 718–727](paper.md) test one fewer row on both families used to raise the order-34 floor. On 33 vertices a triangle-free graph of independence number at most eight needs 117 edges. Deleting a mark on a six gives [one charge per blank](../../lean/MathProofs/Erdos151/RamseyBlank117.lean). At 129 edges and six units of excess [the triples are exactly the sixes](../../lean/MathProofs/Erdos151/RamseyExcess93Sevens.lean).

[Sections 728–741](active-transfers.tex) use the [actual gains on each six](../../lean/MathProofs/Erdos151/RamseySixPair93.lean) at 132, leaving 2,968,755 labelled graphs on the eight doubles. External tests of four remaining marks and the nine pairs touching two linked sixes leave sixteen graphs on two representative label sets. [Integer certificates](checks/contacts132.py) and [a test on seventeen vertices](checks/triangle93.cpp) exclude all sixteen. See the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyFloor117Limits.lean), [replays](checks/README.md#the-last-profile-at-132-edges) and [verification record](../../VERIFY-179.md#tranche-93-2026-12-28).

## Eight rows at 66 edges

[Sections 698–707](paper.md) force [six degree-eight deletions](../../lean/MathProofs/Erdos151/RamseyCuts128.lean) at 128 edges. Across the 21,493 numbered tables left by a deletion, the [nine-position union bound](../../lean/MathProofs/Erdos151/RamseyUnion66.lean) eliminates the 64 cases where a maximal row meets every independent seven. One other table allows eight rows. Its 55 forced entries require at least 129 edges, independently of the marks. They also give a [spanning copy](../../lean/MathProofs/Erdos151/RamseyCopy66.lean) of the graph excluded in the three long tests. In those tests every deletion at degree eight leaves at least 67 edges.

[Sections 708–717](active-transfers.tex) use the new floor to [limit blank sets](../../lean/MathProofs/Erdos151/RamseyLoss129.lean) and [private counts](../../lean/MathProofs/Erdos151/RamseyLoss129Six.lean) at 129 edges. At 132, [every good six](../../lean/MathProofs/Erdos151/RamseyGoodSixEdges.lean) needs two contacts among the doubles. Two independent counts exclude 2,331,765 of 19,271,400 labelled graphs on those doubles. These counts impose no extension to the private vertices and blanks. See the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyFloor129Limits.lean), [replays](checks/README.md#eight-rows-at-66-edges) and [verification record](../../VERIFY-179.md#tranche-92-2026-12-28).

## Seven rows at 75 edges

[Sections 678–685](paper.md) show that 127 edges would require [at least twelve sevens](../../lean/MathProofs/Erdos151/RamseyCuts127.lean) whose deletions each leave 75 edges on 26 vertices. Across eight branches, 297,378 restorations lead to 23,409 numbered tables. None supports seven compatible neighbor rows. The conclusion holds independently of the marks.

[Sections 686–697](active-transfers.tex) bound the weighted sum by 24 in both remaining cases at 39 incidences. [Two blank deletions](../../lean/MathProofs/Erdos151/RamseyBlankCuts.lean) then require at least 130 edges. [Private contacts at 132](../../lean/MathProofs/Erdos151/RamseyEnd132Prices.lean) exclude the deficient group, while a triple at degree six excludes the full groups. The [short test](../../lean/MathProofs/Erdos151/RamseyPocket91Test.lean) requires eighteen contacts in the special cut. See the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyFloor128Limits.lean), [replays](checks/README.md#seven-rows-at-75-edges) and [verification record](../../VERIFY-179.md#tranche-91-2026-12-28).

## Three sixes at 127 edges

[Sections 654–677](paper.md) use [one family of 10,447 numbered tables](../../lean/MathProofs/Erdos151/RamseyCover65.lean) to obtain two [improved floors](../../lean/MathProofs/Erdos151/RamseyFloor84.lean). A triangle-free graph on 27 vertices with independence number at most seven needs 84 edges. A 25-vertex cut in a triangle-free graph of cap eight needs 66 edges when the deleted vertex has degree at least seven. At 127 edges in the 34-set, every degree is at least six and [at most three vertices have degree six](../../lean/MathProofs/Erdos151/RamseyThree127.lean).

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyJointLimits.lean) restricts the first three pocket gaps, charges the restored pairs and requires [at most three blanks at 39 incidences](../../lean/MathProofs/Erdos151/RamseyEndpointGainTests.lean). The [external search](checks/endpoint_gain_three.py) leaves no compatible private rows at 39 incidences. At 132 edges the remaining external case has two blanks, 24 singletons and 40 incidences. See the [replays](checks/README.md#two-uses-of-the-19-vertex-family) and the [verification record](../../VERIFY-179.md#tranche-90-2026-12-28).

## A floor of 127 without marks

[Sections 642–653](paper.md) remove all 313 remaining combinations at 126 edges. In a triangle-free graph of order 34 with independence number at most eight, that edge count would require [two sevens leaving 74 edges](../../lean/MathProofs/Erdos151/RamseyTwoCuts74.lean). The [two deletion searches](../../lean/MathProofs/Erdos151/RamseyCover74.lean) cover 10,119 tables at order 20 and 1,625 at order 26. None of the latter allows six compatible neighbor rows. This gives the [new floor in source](../../lean/MathProofs/Erdos151/RamseyFloor127.lean).

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyFloor127Limits.lean) also narrows the short test to cuts with 75–79 edges or a special cut with 80. In that case the six pair vertices send at least seventeen edges to the fifteen outsiders beyond an independent seven. At 132 edges the mark counts determine all degree counts. See the [replays](checks/README.md#six-rows-at-74-edges) and [verification record](../../VERIFY-179.md#tranche-89-2026-12-28).

## Excess at most four at 126 edges

[Sections 632–641](paper.md) remove all fifteen remaining combinations at excess five. Three independent vertices of degree six have [at least fifteen distinct neighbors](../../lean/MathProofs/Erdos151/RamseyLeafFifteen.lean). Counting the neighbors of degree seven rules out two paths of orders three and two. A path of order four and an isolated triple would force [seven independent vertices using just three marks](../../lean/MathProofs/Erdos151/RamseyLeafSevenMarks.lean), contradicting §35.

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyLeafFiveLimits.lean) retains the bound on neighborhoods throughout the sparse long test and imposes s + 2t + p ≤ 72 at 126 edges. The [independent replay](checks/README.md#fifteen-neighbors-for-three-sixes) checks 37,224 multisets and the exact difference from §631. See the [verification record](../../VERIFY-179.md#tranche-88-2026-12-28) for evidence and pending checks on bakkie.

## Two trees on five triples at 126 edges

[Sections 618–631](paper.md) exclude six more combinations at excess five. The triples form [two trees](../../lean/MathProofs/Erdos151/RamseyOppositeShape.lean). In the split of orders three and two, [restoring four marks](../../lean/MathProofs/Erdos151/RamseyOppositeTransfer.lean) at six or more blanks bounds the number of doubles by five. With an isolated triple, [two crossing doubles](../../lean/MathProofs/Erdos151/RamseyOppositeContacts.lean) control the other contacts at 42 or more incidences.

At excess five, six or more blanks require s ≤ 43, and seven or more require s + t ≤ 49. The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyOppositeLimits.lean) retains the four tests. The [replay](checks/README.md#two-trees-on-five-triples) checks the six differences and leaves fifteen combinations at this excess. See the [verification record](../../VERIFY-179.md#tranche-87-2026-12-28) for checks and the pending bakkie audit.

## Five or six triples at 126 edges

[Sections 602–617](paper.md) remove 64 entries at 126 edges. Counting walks of length two by the degree at their last vertex [restricts the degree counts](../../lean/MathProofs/Erdos151/RamseyWalkFive.lean). At excess six all triples must use [one partition](../../lean/MathProofs/Erdos151/RamseyWalkPartition.lean) of the six marks. This excludes all 37 remaining cases. With five triples the [incidence bound](../../lean/MathProofs/Erdos151/RamseyWalkFortyFour.lean) excludes 27 more cases with at least 45 incidences.

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyWalkLimits.lean) retains the walk restriction at each tight deletion. The [Python replay](checks/README.md#weighted-walks-at-126-edges) checks the two degree distributions, enumerates the small induced graphs and compares the parameter sets.

## Excess at most six throughout the sparse long test

[Sections 590–601](paper.md) remove the last eighteen combinations at excess seven. The [finite calculation](checks/README.md#forced-entries-at-83-edges) revisits the 417 graphs of order 19 with 38 edges. Enlarging seven rows to maximal independent sets leaves 74 possible lists. Each forces at least forty entries in the original rows. Only 38 are available.

This improves the [degree bound at 83 edges](../../lean/MathProofs/Erdos151/RamseyTight83.lean). After a degree-six deletion leaving 83 edges, every remaining degree is at least five and at most one is five. The resulting [restriction on walks of length two](../../lean/MathProofs/Erdos151/RamseyRare83.lean) excludes the configurations on seven triples. The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyRareLimits.lean) retains the four tests with the new restriction s + 2t + p ≤ 74. See the [verification record](../../VERIFY-179.md#tranche-85-2026-12-28) for replay evidence and the pending bakkie audit.

## At most one double at excess seven

[Sections 574–589](paper.md) remove nine combinations at 127 edges and four at 128. The key [degree bound](../../lean/MathProofs/Erdos151/RamseyOrder83.lean) concerns a triangle-free graph on 27 vertices with 83 edges and independence number at most seven. If it has a vertex of degree four, every vertex outside that closed neighborhood has degree at least six. Applying the bound to the graph left by deleting a triple restricts which other triples can share neighbors with it.

In the long test, excess seven means s + 2t + p = 75. From 127 edges on, [the new reduction](../../lean/MathProofs/Erdos151/RamseyCutLimits.lean) forces t + p ≥ 26. The [Python checks](checks/README.md#deletions-at-83-edges) cover 565 cores, the local configurations and the change from the previous lists. See the [verification record](../../VERIFY-179.md#tranche-84-2026-12-28) for the pending bakkie audit.

## The last four-double case at 127 edges

[Sections 564–573](paper.md) exclude (t,p,s) = (6,17,46). Deleting two leaves and their neighbors leaves a graph on 22 vertices. The missed double would have degree four there. Among four independent neighbor sets at most one could contain it. The [finite calculation](checks/README.md#four-rows-on-22-vertices) requires at least two, for every possible position of that vertex.

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyLeafExclusion.lean) uses the same four tests with the smaller sparse list. It also requires the [degree restriction](../../lean/MathProofs/Erdos151/RamseyLeafBound.lean) for every qualifying pair in that test. At 128 edges and excess seven with two doubles, the [two leaves](../../lean/MathProofs/Erdos151/RamseyTwinFork.lean) require at least nine edges between their exclusive neighbor sets. The [verification record](../../VERIFY-179.md#tranche-83-2026-12-28) separates the Python checks from the pending Lean audit.

## Tight excess six at 126 edges

[Sections 554–563](paper.md) exclude (t,p,s) = (7,13,47) and (8,12,46). Together with §551 this removes every long-row combination at 126 edges with s + t = 54 and s + 2t + p = 74. The [restoration bound](../../lean/MathProofs/Erdos151/RamseySixShared.lean) shows that two rows sharing five entries must both be full, with 47 incidences overall. When two complementary blocks cover the triples, [at most nine doubles fit](../../lean/MathProofs/Erdos151/RamseySixOverlap.lean) counting a double twice if it fits both partitions. Equality forces a [row of length seven](../../lean/MathProofs/Erdos151/RamseySixFullCells.lean) after removing one double. This rules out the [block of five](../../lean/MathProofs/Erdos151/RamseySixLone.lean).

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseySixTightLimits.lean) combines the [block cases](../../lean/MathProofs/Erdos151/RamseySixTight.lean). The [independent enumeration](checks/README.md#the-last-two-tight-cases-at-126-edges) tried 105 choices of triple edges at 47 incidences and 37,372 at 46 after checking row lengths. Only eight passed the neighbor tests. All eight failed restoration. See the [verification record](../../VERIFY-179.md#tranche-82-2026-12-28) for the replays and pending Lean audit.

## Six triples at 126 edges

[Sections 540–553](paper.md) exclude (t,p,s) = (6,14,48). A [degree count](../../lean/MathProofs/Erdos151/RamseyHighSixProfile.lean) fixes six triples and eight doubles. If every complementary block has at most three triples, [the matching](../../lean/MathProofs/Erdos151/RamseyHighSixMatching.lean) needs [39 entries in 38 places](../../lean/MathProofs/Erdos151/RamseyHighSixSlots.lean). The only remaining block size is four. The two outside triples would require [nine doubles](../../lean/MathProofs/Erdos151/RamseyHighSixIsolated.lean) if nonadjacent. An [edge](../../lean/MathProofs/Erdos151/RamseyHighSixEdge.lean) between them forces a double to have at most three neighbors among the doubles when it needs four.

The [tranche 81 theorem](../../lean/MathProofs/Erdos151/RamseyHighSixLimits.lean) retains the profile in the two cases (7,13,47) and (8,12,46). The [independent enumeration](checks/README.md#six-triples-at-126-edges) found no surviving edge sets for (6,14,48) among 390,425 choices after the label checks. See the [verification record](../../VERIFY-179.md#tranche-81-2026-12-28) for the distinction between the Python results and pending Lean verification.

## Seven blanks at 128 edges

[Sections 530–539](paper.md) exclude (t,p,s) = (7,18,43) at 128 edges. The two marks on a double meeting the path leaves need at least seven private vertices by [restoration](../../lean/MathProofs/Erdos151/RamseySevenRoomUnion.lean). A [count at the blanks](../../lean/MathProofs/Erdos151/RamseySevenRoomDouble.lean) allows at most six. The [independent replay](checks/README.md#seven-blanks-at-128-edges) checks three label arrangements and 84 lists of degrees, group sizes and contact counts.

The [new sparse test](../../lean/MathProofs/Erdos151/RamseySevenRoomLimits.lean) retains [exact deletion counts](../../lean/MathProofs/Erdos151/RamseySevenCuts.lean) in all 32 remaining combinations with seven excess marks. Every triple has degree six. Deleting an end of an isolated edge among the triples and its neighbors leaves 83 edges on 27 vertices. The [verification record](../../VERIFY-179.md#tranche-80-2026-12-28) separates the Python checks from the pending Lean audit.

## Five blanks in the sparse long test

At 126–130 edges, [§§520–529](paper.md) bound the private count by 22 whenever five vertices are blank. This excludes (5,23,41) at 129 and 130 edges and (5,23,40) at 130 edges. A triple missing the blanks on three full private groups would give [a graph of order seventeen](../../lean/MathProofs/Erdos151/RamseyFullSideObstruction.lean) with independence number at most five. Its 2,376 possible contact patterns all fail.

Reserving [the row with three private vertices](../../lean/MathProofs/Erdos151/RamseyFullSideBudget.lean) then forces all but one positive label to share a mark. This leaves too little edge weight for the restoration inequalities. See the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyFullSideLimits.lean), [two independent checks](checks/README.md#three-full-groups-at-five-blanks) and [verification record](../../VERIFY-179.md#tranche-79-2026-12-28).

## Five blanks through 129 edges

At 129 edges, [§§508–515](paper.md) exclude five blanks, 23 private vertices and forty incidences. The [matching](../../lean/MathProofs/Erdos151/RamseyFiveDoubleContacts.lean) and [distance argument](../../lean/MathProofs/Erdos151/RamseyFive129Pair.lean) force the double to meet a vertex of degree five. The resulting [upper bound of 24](../../lean/MathProofs/Erdos151/RamseyFive129Weight.lean) on ordered weight contradicts the required 26.

With five blanks and 23 private vertices, [§§516–519](active-transfers.tex) leave three combinations. At 129 edges and 41 incidences a vertex of degree five must be the unique triple with at least two triple neighbors. At 130 edges every blank and private vertex has degree eight. The six positive vertices form three disjoint edges at 41 incidences. At forty incidences they consist of five triples and a double. See the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyFive129Limits.lean), [replay](checks/README.md#five-blanks-at-129-and-130-edges) and [verification record](../../VERIFY-179.md#tranche-78-2026-12-28).

## Five blanks through 128 edges

In the long test, five blanks with at most 128 edges and at most 41 incidences now allow at most 22 private vertices. [Sections 496–499](paper.md) use two gain inequalities and disjoint neighborhoods at 127 edges. [Sections 502–505](active-transfers.tex) show that at 128 edges the last possible matching shortens every row enough for all fifteen restorations. Both exclude (5,23,41).

With four blanks, 24 private vertices and 39 incidences, [the distance argument](../../lean/MathProofs/Erdos151/RamseyQuadReach.lean) excludes a four-mark vertex. Only three triples and three doubles remain. This restriction enters the sparse test and the 131-edge test without removing a scalar combination. See the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyFive41Limits.lean), [finite checks](checks/README.md#five-blanks-through-128-edges) and [verification record](../../VERIFY-179.md#tranche-77-2026-12-28).

## Two exclusions and the three-double fork

[Sections 480–489](paper.md) exclude (5,21,39) at 131 edges by equality in the degree budget and (4,23,39) at 127 edges by opposing bounds of 34 and 32 on the same weight. The [first exclusion](../../lean/MathProofs/Erdos151/RamseyReachEndpoint.lean) replaces an external calculation. The [second](../../lean/MathProofs/Erdos151/RamseyLowLimits.lean) leaves four inventories at 127 edges and 39 incidences.

[Sections 490–495](active-transfers.tex) treat seven triples and at least three doubles at 127 edges. At 47 incidences the triples form a path on three vertices and two isolated edges. The doubles use two disjoint pairs, one inside the center label and one crossing it. The [conditional bound](../../lean/MathProofs/Erdos151/RamseyForkPairLimits.lean) incorporates this restriction. See the [finite checks](checks/README.md#two-exclusions-and-the-three-double-fork) and [verification record](../../VERIFY-179.md#tranche-76-2026-12-28).

## Five blanks at 39 incidences

The last two cases of (5,21,39) have 129 and 130 edges. [Sections 468–479](paper.md) exclude both. At each vertex of degree five at least two vertices lie beyond distance two. In this profile all such vertices must be among the two triples and six doubles. The [TeX proof](active-transfers.tex) counts their contacts and the pairs of marks available on each side.

For a passing long layer with 126–130 edges, at least five blanks and 39 incidences, [`five39_shapes`](../../lean/MathProofs/Erdos151/RamseyReachLimits.lean) leaves only 129 and 130 edges and exactly five blanks. There are either 19 private vertices and ten doubles, or 20 private vertices, eight doubles and one triple. These are necessary conditions. See the [replays](checks/README.md#five-blanks-at-39-incidences) and the [verification record](../../VERIFY-179.md#tranche-75-2026-12-28).

## Contacts at five and six blanks

At 128 edges a passing long layer with five or more blanks needs at least forty incidences. At six blanks the private count is at most twenty throughout the 126–130 edge range. [Sections 450–460](paper.md) exclude the last case of one triple and eight doubles at 128 edges and rule out any double with six blanks and 21 private vertices.

At five blanks, 21 private vertices and 39 incidences the tranche 74 lists still allowed 129 and 130 edges. [Sections 461–467](active-transfers.tex) require degree eight on all 26 blanks and private vertices, and leave less than four units above the lower bound on ordered weight. The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyContactLimits.lean) retains these restrictions. The [replays](checks/README.md#contacts-at-five-and-six-blanks) remove two combinations at 128 edges and one at 129. See the [verification record](../../VERIFY-179.md#tranche-74-2026-12-28).

## Five and six blanks at 127 edges

At 127 edges a passing long layer with five or more blanks requires at least forty incidences. With six blanks at most twenty private vertices are possible, regardless of the incidence count. At 128 edges five blanks at 39 incidences require exactly twenty private vertices.

[Sections 438–443](paper.md) count walks between the neighbors of a triple and use the deficit outside the positive support. [Sections 444–449](active-transfers.tex) show why two degree-six vertices cannot supply the required contacts at six blanks. The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyBlankLimits.lean) retains the preceding tests. The [replays](checks/README.md#five-and-six-blanks-at-127-edges) remove three combinations at 127 edges and one at 128. See the [verification record](../../VERIFY-179.md#tranche-73-2026-12-28).

## Three exclusions at forty incidences

[Sections 426–433](paper.md) show that at 126 edges there are at most six blanks, with at most eighteen private vertices at six. The first bound counts marks seen from blanks. Two further counts force at least nine doubles of degree seven in the last seven-blank case, then require too many edges on those doubles.

At 128 edges with five blanks, [§§434–436](active-transfers.tex) leave at most twenty-two private vertices. With 23, a matching on five triples would limit every row to seven entries. This permits all fifteen restorations without losing an edge, forcing ordered weight at least 30 against a maximum of 28.

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyFortyLimits.lean) keeps the earlier tests. The [replays](checks/README.md#three-exclusions-at-forty-incidences) remove (6,19,40) and (7,14,40) at 126 edges and (5,23,40) at 128 edges. The lists give necessary conditions only. See the [verification record](../../VERIFY-179.md#tranche-72-2026-12-28).

## Seven blanks at forty incidences

[Sections 420–425](paper.md) show that at 126 edges and forty incidences there are at most seven blanks. Seven force exactly fourteen private vertices. In particular eight blanks now require at least 41 incidences. The proof counts the degree deficits, marks and blanks in each neighborhood. Comparing the two ends of each edge leaves a single correction for edges between triples, bounded by triangle freedom.

The tranche 71 [conditional theorem](../../lean/MathProofs/Erdos151/RamseyPriceTests.lean) retains the earlier tests and adds the triple mass inequality through 41 incidences at 126 edges. The [replay](checks/README.md#seven-blanks-at-forty-incidences) removes seven combinations from the source list. One overlaps §§263–264. Section 433 now excludes the remaining (7,14,40). See the [supplement](active-transfers.tex) and [verification record](../../VERIFY-179.md#tranche-71-2026-12-28).

## Free places at six blanks

[Sections 412–419](paper.md) exclude (t,p,s) = (6,21,41) at 127 edges and (6,21,42) at 128 and 129 edges. With six blanks and 21 private vertices, at most two blanks have room for a neighbor carrying multiple marks. If two have room they are adjacent. This forces distinct doubles and a matching on the triples for every incidence count. At 127 edges and 41 incidences equality would leave all rows short enough to restore every omitted pair without losing an edge. That raises the minimum ordered weight to 38 against a maximum of 36.

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyPlaceTests.lean) retains the previous restrictions. At (6,21) the inventory still allows 42 incidences at 127 edges and 41 at 128 or 129 edges. These are necessary conditions only. See the [independent replay](checks/README.md#free-places-at-six-blanks) and [verification record](../../VERIFY-179.md#tranche-70-2026-12-28).

## A matching at six blanks

[Sections 404–411](paper.md) show that six blanks and forty incidences allow at most twenty private vertices. At 21 private vertices the blanks have at most four contacts with vertices carrying two or more marks. This forces a matching on the triples. The weight and deletion bounds leave five triples and two doubles. A shared triple forces too many copies of one label. With disjoint neighborhoods the two matching edges require two contacts from blanks, where only one is available.

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyMatchingTests.lean) keeps the previous restrictions and adds contact and matching bounds for other incidence counts at six blanks and 21 private vertices. The [independent replay](checks/README.md#a-matching-at-six-blanks) checks the three removals as sets. See the [supplement](active-transfers.tex) and [verification record](../../VERIFY-179.md#tranche-69-2026-12-27).

## Four spare degrees at 127 edges

[Sections 396–403](paper.md) bound the incidence count by 47 when there are seven excess marks and at least two doubles. A double missing all seven triples gives at most 46. A triple missing them leaves all other labels covered by two partitions in the cases needed to exclude 48. If every positive vertex meets a triple, counting the double labels on the path and two isolated edges gives the same bound of 47.

This excludes (t,p,s) = (2,23,48) and (3,21,48). At 47 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseySpareTests.lean) requires the path and two isolated edges or a triple with no triple neighbor. The remaining combinations satisfy necessary conditions only. See the [supplement](active-transfers.tex), [independent replay](checks/README.md#four-spare-degrees-at-127-edges) and [verification record](../../VERIFY-179.md#tranche-68-2026-12-27).

## Isolated edges and repeated contacts

[Sections 388–389](paper.md) show that each isolated edge on the triples accounts for all the spare degrees. If there is a double, some mark on the leaves has at most three private vertices. This excludes (t,p,s) = (2,24,47) at 128 edges.

At (5,22,39) the positive vertices are three triples and four doubles. Sections 390–394 show that the triples must span one edge. A double shared with the third triple would then force a degree above the available bound. This excludes the combination at both 129 and 130 edges.

At tranche 67 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyRepeatTests.lean) retained 1,415 long-row combinations in source, or 1,408 with the separate external exclusions. The counts give necessary conditions only. See the [supplement](active-transfers.tex), [independent replay](checks/README.md#isolated-edges-and-repeated-contacts) and [verification record](../../VERIFY-179.md#tranche-67-2026-12-27).

## A repeated pair and a four-cycle

[Sections 380–387](paper.md) treat seven excess marks and four doubles at 127 edges. Three doubles have the same pair of marks. The union of their two rows contains a four-cycle. Each vertex outside the cycle sees at most one vertex on it. The [restoration bound](active-transfers.tex) now forces nine edges on eleven vertices. Only (t,p,s) = (6,17,46) survives in this branch.

At tranche 66 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyMissedTests.lean) retained **1,418** long-row combinations in source, or **1,411** with the separate external exclusions at eight blanks. The conditions are necessary only. The private group sizes in §386 now have a [source proof](../../lean/MathProofs/Erdos151/RamseyMissedGroups.lean) in tranche 83. See the [independent replay](checks/README.md#a-repeated-pair-and-a-four-cycle) and [verification record](../../VERIFY-179.md#tranche-66-2026-12-27).

## Seven triples and four restored marks

[Sections 368–379](paper.md) show that a union of two rows and the neighborhood of a common triple would need one more unit of degree deficit than is available. This rules out a cover by two occupied partitions. With seven excess marks, the triples at 128 or 129 edges must form a path on three vertices and two isolated edges. At 127 edges and four doubles, an isolated edge is impossible. The [supplement](active-transfers.tex) gives the two arguments.

At tranche 65 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyForkTests.lean) retained **1,420** combinations in source, or **1,413** with the separate external exclusions at eight blanks. Of these, 18 require the path and two isolated edges. Three require a double missing all the triples. These counts are necessary conditions only. See the [independent replay](checks/README.md#seven-triples-and-four-restored-marks) and [verification record](../../VERIFY-179.md#tranche-65-2026-12-27).

## Edges between triples at 40 and 41 incidences

[Sections 358–367](paper.md) show that **2t + p ≤ 32** at both 126 edges with 41 incidences and 127 edges with 40 incidences. This excludes five blanks with 23 private vertices and six blanks with 21 private vertices in each case. Along any edge between triples their degrees among the triples sum to at most three. Equality requires at least three contacts from blanks to triples. The [supplement](active-transfers.tex) shows why the remaining edges cannot supply enough weight.

At tranche 64 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyFortyOneTests.lean) retained **1,423** long-row combinations in source, or **1,416** with the seven external exclusions at eight blanks. The counts give necessary conditions only. See the [independent replay](checks/README.md#edges-between-triples-at-40-and-41-incidences) and [verification record](../../VERIFY-179.md#tranche-64-2026-12-27).

## Seven blanks and nineteen private vertices

[Sections 350–357](paper.md) exclude nine long-row combinations. Nineteen private vertices would force an isolated edge and a five-cycle among the blanks. At least four of the five smaller private groups would need a repeated contact from one of two nonadjacent blanks. Those two blanks can supply at most three repeats. The [supplement](active-transfers.tex) gives the degree counts and the proof.

At tranche 63 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseySevenBlankTests.lean) retained **1,427** combinations in source, or **1,420** with the seven external exclusions at eight blanks. The [independent replay](checks/README.md#seven-blanks-and-nineteen-private-vertices) checks the contact patterns and the two remaining sets. The counts are necessary conditions only. See the [verification record](../../VERIFY-179.md#tranche-63-2026-12-27).

## Row unions and full private groups

[Sections 342–346](paper.md) rule out the last four cases at 126 edges and excess seven. Two rows share a triple with at most one triple neighbor. Deleting their union and restoring the four remaining marks forces every shared triple to have at least two such neighbors. [Sections 347–348](active-transfers.tex) exclude four blanks and 24 private vertices at 39 incidences through 128 edges. Equality in the row count would leave too little gain for the deficient neighbors of the blanks.

At tranche 62 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyRowUnionTests.lean) retained **1,436** long-row combinations in source, or **1,429** with the seven external exclusions at eight blanks. These counts give necessary conditions only. See the [independent replay](checks/README.md#row-unions-and-full-private-groups) and [verification record](../../VERIFY-179.md#tranche-62-2026-12-27).

## Private groups at seven and eight blanks

[Sections 330–331](paper.md) leave four combinations at 126 edges and excess seven. Each has 44 incidences and five to eight blanks. [Sections 332–340](active-transfers.tex) give a direct proof that eight blanks permit at most fifteen private vertices. Sixteen would force all doubles onto the same two marks. An independent triple then allows only two doubles, while the incidence bound requires at least three.

At tranche 61 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyBlankPartitionTests.lean) retained **1,441** long-row combinations in source, or **1,434** with the seven remaining external exclusions at fifteen private vertices. These counts give necessary conditions only. See the [independent replay](checks/README.md#private-groups-at-seven-and-eight-blanks) and [verification record](../../VERIFY-179.md#tranche-61-2026-12-27). Earlier checkpoints follow.

## Two partitions of the six marks

[Sections 316–329](paper.md) count the contacts required between blanks and triples. At 127 edges, eight units of excess require more contacts than the blanks can supply. At 126 edges, seven units force the seven triples to span at least six edges. They therefore use at most two complementary partitions. Just six combinations survive at that excess.

At tranche 60 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyPartitionTests.lean) left **1,453** long-row combinations in source, or **1,436** with the external eight-blank exclusions. These counts give necessary conditions only. See the [independent replay](checks/README.md#two-partitions-of-the-six-marks) and [verification record](../../VERIFY-179.md#tranche-60-2026-12-27). Earlier checkpoints follow.

## Degree deficits at 39 incidences

[Sections 306–315](paper.md) show that at most two vertices have degree five through 129 edges. Through 128 edges every blank has a neighbor of degree below eight. Charging these contacts rules out three combinations. In two others the positive labels are ten pairs. The degree sum forces any repeated pair to use all the positive contacts from blanks, which leaves too few contacts for one of its rows. Distinct pairs give too few edges.

At tranche 59 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseyDeficientBlanks.lean) removed three combinations at 127 edges and two at 128. This left **1,497** long-row combinations in source, or **1,478** with the external eight-blank exclusions. These are necessary conditions only. See the [independent replay](checks/README.md#degree-deficits-at-39-incidences) and [verification record](../../VERIFY-179.md#tranche-59-2026-12-27). Earlier checkpoints follow.

## Six blanks force forty incidences

[Sections 298–305](paper.md) exclude both remaining cases at six blanks and 39 incidences. With eleven doubles or nine doubles and one triple, the ordered weight must reach 44. Distinct double labels give too few edges, since two disjoint pairs determine the label of any common double neighbor. Repeating a label raises the required weight. Keeping the actual degrees in the outside count rules out this higher weight.

At tranche 58 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseySixFloor.lean) removed two combinations at each of 127–130 edges. Section 272 already covers 126 edges. The long test retained **1,502** scalar combinations in source, or **1,483** with the earlier external eight-blank exclusions. These are necessary conditions only. The [independent replay](checks/README.md#six-blanks-force-forty-incidences) also counts possible edges using the fifteen perfect matchings of the six marks. See the [verification record](../../VERIFY-179.md#tranche-58-2026-12-27) for the pending Lean audit. Earlier checkpoints follow.

## Two triples and seven doubles

[Sections 290–297](paper.md) exclude nineteen singleton labels at six blanks and 39 incidences. The weight bound first rules out four marks on one vertex. The remaining two triples cannot be nonadjacent. If they are adjacent their labels partition the six marks. Either a double label repeats, costing four more units of ordered weight, or distinct labels leave too few edges among the doubles.

At tranche 57 the [conditional theorem](../../lean/MathProofs/Erdos151/RamseySixBlanks39.lean) removed one combination at each of 127–130 edges. The long test retained **1,510** combinations in source, or **1,491** with the earlier external eight-blank exclusions. The [independent replay](checks/README.md#two-triples-and-seven-doubles) checks the scalar comparisons and enumerates candidate graphs on the doubles. See the [verification record](../../VERIFY-179.md#tranche-57-2026-12-27) for the pending Lean audit. Earlier checkpoints follow.

## Four triples and the marks opposite a vertex

[Sections 282–289](paper.md) rule out all five pairs on the boundary 2t + p = 32. A four-mark vertex forces too many contacts on its own four rows. With only doubles and triples left, the marks opposite a triple give a bound for four or five blanks. For six through eight blanks, keeping the actual degrees on edges entering the positive support makes the walk counts incompatible with the required weight.

At tranche 56 the long test retained **1,514** scalar combinations across 126–130 edges, or **1,495** with the external eight-blank exclusions. One of those exclusions overlaps the new result. The [checks](checks/README.md#four-units-and-opposite-marks) distinguish the first three cases from the full boundary. The [verification record](../../VERIFY-179.md#tranche-56-2026-12-27) covers both replays and the earlier Block20E44 partition.

## Counting leaves and bounding the weight at forty incidences

[Sections 274–277](paper.md) prove the gap inequality for each triple of pockets. When the five contacts split as 2,2,1, a violation forces adjacent leaves among the seven unmarked vertices. Both leaves must belong to the same independent pocket. [The new conditional theorem](../../lean/MathProofs/Erdos151/RamseyPocketGapTest.lean) supplies the gap to the two short-row searches of §255. Both searches remain external.

[Sections 278–281](paper.md) allow for one lost edge in the fifteen restorations through 41 incidences. At 126 edges and forty incidences, the [support and walk bounds](../../lean/MathProofs/Erdos151/RamseyFortyBudget.lean) exclude the blank and singleton counts (5,23), (6,21) and (7,19). The long test retains 1,519 scalar combinations, or 1,499 with the external eight-blank exclusions. These counts give necessary conditions only.

See the [independent checks](checks/README.md#adjacent-leaves-and-five-triples) and the [verification record](../../VERIFY-179.md#tranche-54-2026-12-27) for the new results. The following sections describe earlier stages.

## Opposite cuts and forty incidences

In [§§266–267](paper.md) exchange the five positions of the short row for the other five marks. The two graphs agree on the 29 outsiders. Counting the degree sum on fifteen of them forces a cut with at most 79 edges or a special cut with 80. The [short hypothesis](../../lean/MathProofs/Erdos151/RamseySmallPocketTest.lean) now concerns just these cuts. Sections 268–269 give a direct written proof of the three-pocket inequality. The two searches of §255 remain external.

For the long test at 126 edges, [§§270–272](paper.md) exclude all four remaining cases with 39 incidences. The walk count forces a deficit of at least eight on the doubles. The deletion budget then excludes degree five everywhere, so the neighbors outside the doubles give a second, incompatible bound. The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyForty126.lean) leaves 1,522 scalar combinations, or 1,502 with the [external eight-blank check](checks/README.md#numbering-batches-and-eight-blanks).

The [new checks](checks/README.md#opposite-cuts-and-forty-incidences) and [verification record](../../VERIFY-179.md#tranche-53-2026-12-27) separate the replays from the pending bakkie build. The sections below give earlier stages of the argument.

## Complementary blocks and eight blanks

The [conditional theorem](../../lean/MathProofs/Erdos151/RamseyBlockTests.lean) makes the short-row pair vertices and their matching properties available to the test. The opposite deletion and external enumeration in §§252–255 still need Lean proofs.

For the long rows, [§§258–259](paper.md) sum the row lengths over four intersections of complementary triples. The resulting bound of 44 forces six blanks to send twelve contacts to triples, although only ten are available. The [Lean source](../../lean/MathProofs/Erdos151/RamseyTripleBlocks.lean) now excludes all three extreme excesses. This reduces the scalar count from 1,559 to 1,526.

At eight blanks, [a separate enumeration](checks/README.md#numbering-batches-and-eight-blanks) rules out sixteen private vertices and requires at least 42 incidences at fifteen. After accounting for one overlap, 1,506 combinations remain across 126–130 edges. These counts do not imply realizability. The long rows and both endpoints remain open.

The [verification record](../../VERIFY-179.md#tranche-52-2026-12-27) covers the reported type mismatch and the three memory kills. A fresh bakkie run is pending. The sections below describe earlier checkpoints.

## Short rows and the order-22 minimum

In [§§250–255](paper.md) deleting a degree-seven member of a short row forces four centers with four private vertices each and one vertex on each pair. Two such cuts settle the degree sum of 38. For 39 the two orientations force one more small case. The [external search](checks/README.md#four-pockets-and-the-order-22-minimum) rejects all 18 records through 79 edges by the seven-row test and all 47,431 remaining cases at 80 edges by independence. The 80-edge search requires the six pair vertices to lie in one independent seven.

The [tranche 51 theorem](../../lean/MathProofs/Erdos151/RamseyPocketTests.lean) uses this geometry through §251 and the rounded bound of §246. At 126 edges the latter removes eleven long-row combinations. The count falls from 1,570 to 1,559 in the source reduction and to 1,526 with the written complementary-triple argument of §§247–249. These are necessary counts.

In §§243–245 the [order-22 classification](../../lean/MathProofs/Erdos151/RamseyTwentyTwo.lean) identifies the 60-edge example of §95 as the unique minimum at independence cap six. Two nonadjacent degree-five vertices in the order-34 residual leave at least 61 edges after deleting both closed neighborhoods.

The [verification record](../../VERIFY-179.md#tranche-51-2026-12-27) covers the three code-137 reports. Tranche 51 split 19 searches into 93 intervals. The effect on memory awaits bakkie. The following sections describe earlier checkpoints.

## At 126 edges and 39 incidences

In [§§237–241](paper.md) every label in a passing long layer has at most two marks at these counts. The deletion budget leaves room for at most one triple. Counting walks on all positive vertices rules out that triple. Of thirteen pairs of blank and singleton counts, only (3,23), (4,21), (5,19) and (6,17) remain.

[RamseyFloor39](../../lean/MathProofs/Erdos151/RamseyFloor39.lean) applies the restriction to the long-row test. The [external census](checks/README.md#intervals-and-the-126-edge-floor) leaves 1,570 combinations across 126–130 edges. The endpoint lists are unchanged.

## Verification of the extension searches

The [bakkie verification record](../../VERIFY-179.md#tranche-50-2026-12-27) identifies five modules that exited with code 137. Section 236 explains the smaller decisions used there and in the related tight-row exclusions. Independent replay checked 1,864 intervals across 51 searches. Kernel acceptance and the effect on peak memory still require a fresh run.

## Degree deficits and private groups

In [§§228–229](paper.md) the five neighbors of each four-mark vertex have at most two marks apiece. No two four-mark vertices share a neighbor. Summing the missing degrees over these disjoint sets and retaining the surplus from vertex deletion gives two tests on the residual counts.

In §§230–235 five blanks allow at most 23 singleton labels in any passing long layer. At 39 incidences a sharper count of walks between triples lowers that limit to 22 and gives at most 19 singletons at six blanks.

[RamseySparseDeficit](../../lean/MathProofs/Erdos151/RamseySparseDeficit.lean) combines these restrictions with the previous long-row test. The [external check](checks/README.md#degree-deficits-and-triple-contacts) removes 158 more combinations, leaving 504, 434, 332, 210 and 99 at 126 through 130 edges. The endpoint lists are unchanged.

The [verification record](../../VERIFY-179.md#tranche-49-2026-12-26) covers both missing instances in RamseyBlankPair, the source repair and the pending bakkie checks. The sections below describe earlier checkpoints.

## Seven and eight blanks

In [§§220–223](paper.md), counting walks from triples to two different endpoint sets excludes seven blanks at 39 incidences. Thus every passing long layer with seven or eight blanks needs at least forty incidences. Independently of the row lengths and incidence total, §§224–226 allow at most nineteen singleton labels at seven blanks and sixteen at eight.

[RamseySparseSeven](../../lean/MathProofs/Erdos151/RamseySparseSeven.lean) gives the resulting conditional reduction. The [external check](checks/README.md#walks-and-singleton-counts) removes 80 combinations of edge count and count triple. The long-row counts at 126 through 130 edges were 570, 482, 358, 222 and 105. The endpoint lists are unchanged.

The [verification record](../../VERIFY-179.md#tranche-48-2026-12-26) covers the reported failure in RamseyCutCatalogue, the source repair and the next bakkie targets. The earlier decision and six exit-137 modules built in the predecessor run.

## Eight blanks require forty incidences

In [§§216–219](paper.md) the long-row case with eight blanks and 39 incidences needs a weighted edge count of at least 40. Its positive support has at least nine vertices, but the common-neighbor bound permits at most four vertices on each side of a partition. The [new Lean target](../../lean/MathProofs/Erdos151/RamseySparseEight.lean) applies this exclusion to the 126–130 edge test. The [external checks](checks/README.md#screened-cuts-and-eight-blanks) remove 19 combinations of edge count and count triple. The endpoint lists are unchanged.

Sections 214–215 describe the smaller certificate checks. The [verification record](../../VERIFY-179.md#tranche-47-2026-12-26) identifies the failed decision and six processes killed on bakkie, the changes to the search and the next build targets. The new source still needs a fresh build and axiom audit.

## Two vertices suffice in tranche 46

For H(n) ≥ 13 the written proof gives τ(G) ≤ n − 13 if each undetermined four-clique has two vertices each incident to at most six edges in triangles. The other two vertices can have arbitrary degrees.

In [§§204–213](paper.md) first try a determining pair or the ordered pair test of §197. When both tests fail, a vertex x of live degree at most six has exactly three live neighbors outside the four-clique. Each partner of x sees just one of them. This makes it possible to isolate several vertices, reduce the rest of the graph and then restore edges that remain lone.

* [Main](../../lean/MathProofs/Erdos151/Main.lean) includes the balanced split in §§206–207. When all four vertices have small live degree, keep the four edges between two pairs, one chosen outside edge at each vertex and the original lone edges.
* [RamseyTwoCenters](../../lean/MathProofs/Erdos151/RamseyTwoCenters.lean) is a separate target for §§208–212. Leave two vertices in place. The common outside neighbor of the other two determines which spokes to keep. The example in §212 has live degrees 6, 6, 7, 7 on a four-clique that fails both pair tests.

The [independent checks](checks/README.md#cut-tables-and-block-restoration) cover all 36 cut tables and both constructions. The [verification record](../../VERIFY-179.md#tranche-46-2026-12-26) lists the 16 diagnostics from the failed tranche 45 build, the source repairs and the pending build and axiom checks. Earlier entries below describe the results at their respective checkpoints.

## Vertex restoration and two endpoint counts in tranche 45

* **The host argument in §§196–199.** Isolate x and reduce the remaining graph. Restore only the edges from x to an independent set meeting every maximal clique of its link, including isolates. Those edges are lone. The [local test](../../lean/MathProofs/Erdos151/RamseyCliqueLinks.lean) allows different choices in each four-clique. A determining pair as in §184 suffices, as does a vertex of live degree at most five, or at most six if it belongs to no other four-clique. [Main](../../lean/MathProofs/Erdos151/Main.lean) imports this argument and handles any vertex of degree at least thirteen directly.
* **The written extension in §§200–203.** If every vertex on a four-clique has live degree at most six, only two exceptional links can remain after restoration is applied wherever possible. The residual four-cliques occur in pairs sharing a triangle or in copies of the line graph of K₅. The proof of this extension is outside Lean.
* **The separate tests in §§188–195.** [RamseyPairLoad](../../lean/MathProofs/Erdos151/RamseyPairLoad.lean) excludes (5,22,39) without a search, leaving **31** candidates at 131 edges and **three** at 132. The [external checks](checks/README.md#two-low-degrees-and-vertex-restoration) additionally exclude (5,21,39), (5,20,39) and (4,24,39), leaving **28 and three**. The four layer tests remain open.

## Two advances in tranche 44

* **The host graph.** In [§§184–187](paper.md) delete edges while preserving a triangle or lone edge inside every original nonsingleton maximal clique. The [spanning reduction](../../lean/MathProofs/Erdos151/CliqueReduction.lean) gives a K₄-free graph. [RamseyAllH13](../../lean/MathProofs/Erdos151/RamseyAllH13.lean) supplies a free set of size at least thirteen there. Its complement is a transversal of the original host. The new [bound_of_four_cliques](../../lean/MathProofs/Erdos151/RamseyFourCliques.lean) also applies if each four-clique has a vertex incident to at most four edges in triangles. The saving is fixed at thirteen.
* **The separate layer tests.** Sections 180–181 exclude (5,23,39) at 131 edges. One vertex would need neighbor weight at least five, but two full private groups allow at most four in total. [RamseyFiveLoad](../../lean/MathProofs/Erdos151/RamseyFiveLoad.lean) leaves **32** triples at 131 and **three** at 132. Sections 182–183 exclude (5,22,39) and (5,21,39) by [external enumeration](checks/README.md#five-blanks-and-four-cliques) only, leaving 30 and three. The last kernel-checked counts are 58 and eleven. All four tests remain open.

## Removing the order restriction in tranche 43

* Sections 170–171 use the cutoffs 23, 29 and 36 together. Two nonadjacent active vertices suffice at 33 for nine and at 40 for ten. This gives [the result from order 62](../../lean/MathProofs/Erdos151/RamseyActive62.lean) independently of the cutoff for ten.
* Sections 172–175 start with a vertex with at least eight live neighbors. Either we can prescribe its color, or a triangle of other such vertices lies outside its closed neighborhood. Anchoring at one triangle vertex preserves a second one and the original vertex. This gives [the transfers at 39 and 46](../../lean/MathProofs/Erdos151/RamseyPair46.lean).
* Sections 176–178 handle a [star leaving only 39](../../lean/MathProofs/Erdos151/RamseyStar39.lean). If every safe replacement forms a triangle, the union of the three closed neighborhoods has at most 24 vertices. Restoring its complement gives 40 vertices with three active ones. This finishes [order 61](../../lean/MathProofs/Erdos151/RamseyActive61.lean).
* Section 179 uses the [Nagda–Raghavan–Thakurta graph](https://arxiv.org/abs/2603.09172). The [matrix and checker](../../lean/MathProofs/Erdos151/RamseyWitness60.lean) and [certificate](../../lean/MathProofs/Erdos151/RamseyWitness60Tree.lean) give a separate proof in source that H(n) = 13 requires n ≥ 61. They do not determine H(61).

The [finite checks](checks/README.md#order-61-and-the-60-vertex-witness) include an independent search for thirteen and a replay of all 6,351 leaf covers. See the [proof map](../../lean/docs/erdos151-h13.md#tranche-43--partial--lean-unverified) and Section 179 of the [TeX supplement](active-transfers.tex). The four tests of §169 remain open on a separate route.

## Direct argument from 63

Sections 118–125 give the [direct proof from 63](../../lean/MathProofs/Erdos151/RamseyActive63.lean). At orders 34 and 41 two nonadjacent active vertices suffice. A single-edge switch eliminates triangles among vertices where the coloring would be hard to extend. Prescribing both stars then gives the two low degrees needed for a contradiction. In the pair cut, choosing the partner with the second anchor in mind preserves such a pair. In the star cut, if fewer than three active vertices survive we replace at most one of them with two vertices compatible with both leaves.

The [TeX supplement](active-transfers.tex) includes this argument in Proposition 2. The [tranche 37 checks](checks/README.md#two-centers-and-blank-contacts) exercise the constructions and arithmetic only.

## The 126-edge threshold in tranche 42

Sections 158–169 narrow the separate [layer reduction](../../lean/MathProofs/Erdos151/RamseyDeepTests.lean). At 34 vertices, every triangle-free graph with independence number at most eight needs **126 edges** in the written argument. The key step concerns the 62 graphs used to cover the 73-edge minimum on 26 vertices at cap seven. None can remain after deleting a vertex and its neighbors at cap eight if that vertex has degree at least five. [RamseyDeepFloors](../../lean/MathProofs/Erdos151/RamseyDeepFloors.lean) applies this extra edge only where the degree condition holds.

Deleting two marks in the right order gives a second use of the bound. Summing over the fifteen pairs and using minimum residual degree five forces [at least 39 incidences](../../lean/MathProofs/Erdos151/RamseyLong39.lean) for the six long rows. The last six-blank case at 131 also fails an [independent degree count](../../lean/MathProofs/Erdos151/RamseyTenDoubles.lean). A [count of complementary triples](../../lean/MathProofs/Erdos151/RamseyComplementTriples.lean) removes (5,24,39).

Four tests remain open. The short and long tests cover 126–130 edges. At 131 edges the list has **33 triples** and at 132 it has **three**, namely (2,24,40), (3,23,39) and (3,24,39). These are necessary conditions. The last kernel-checked counts are 58 and eleven. The [four Python checks](checks/README.md#the-73-edge-family-and-the-126-edge-threshold) include a replay of 778 numberings across 444 searches. See the [proof map](../../lean/docs/erdos151-h13.md#tranche-42--partial--lean-unverified) for the unverified Lean statements. Erdős #151 remains open.

## The six numerical inputs in tranche 41

Sections 148–157 and the [TeX supplement](active-transfers.tex) give the written argument. [RamseySeven23](../../lean/MathProofs/Erdos151/RamseySeven23.lean) uses 44 graphs on sixteen vertices to reach the cutoff 23. [RamseyActiveInputs](../../lean/MathProofs/Erdos151/RamseyActiveInputs.lean) supplies all six fields of `ActiveCuts.Inputs` for finite vertex types in `Type`. These include the cap-seven edge bounds of 65, 73, 83, 93 and 102 on 25 through 29 vertices. The source also gives R(3,10) ≤ 43. The alternative route via 41 remains open.

The [reduction](../../lean/MathProofs/Erdos151/RamseyBudgetTests.lean) now starts at **125 edges** and supplies the lists of 42 and seven triples at 131 and 132 without separate floor hypotheses. [Three smaller bounds](../../lean/MathProofs/Erdos151/RamseyEarlierFloors.lean) give 42, 49 and 56 edges on 22, 23 and 24 vertices. [RamseyRestoredOrders](../../lean/MathProofs/Erdos151/RamseyRestoredOrders.lean) uses them to restrict the only six-blank triple at 131 to four possible distributions of the fifteen restored orders. No additional triple is excluded. The short test, the long test at 125–130 and both endpoints remain open.

The [external checks](checks/README.md#cutoff-23-and-upper-budgets) replayed 56,486 numberings, checked 1,951 final searches and tested every forbidden subset size on eight example graphs. These are separate from Lean verification. The last kernel-checked endpoint counts are 58 and eleven. See the [proof map](../../lean/docs/erdos151-h13.md#tranche-41--partial--lean-unverified) for the order of dependencies.

## Coverage of the six windows in tranche 40

Sections 140–147 give a second argument from 63. The new [catalogue route](../../lean/MathProofs/Erdos151/RamseyCompleteRows.lean) supplies the six-row condition used in §111. Its Lean statements include both Ramsey cutoffs, 29 for eight and 36 for nine, and `bound_from_catalogue63` with just the original assumptions. All of these results await kernel verification. The [direct argument](../../lean/MathProofs/Erdos151/RamseyActive63.lean) remains independent.

The [tight descent](../../lean/MathProofs/Erdos151/RamseyTightDescent.lean) reduces the four exclusions of §91 to extensions of two graphs. The [three edge floors](../../lean/MathProofs/Erdos151/RamseyTightFloors.lean) are 37, 44 and 51 on 19, 20 and 21 vertices with independence number at most six. The earlier examples attain them. This supplies the lower bound of 121 in the [34-vertex tests](../../lean/MathProofs/Erdos151/RamseyTightTests.lean) in source. The layer tests remain open.

The [external replay](checks/README.md#checking-coverage-from-the-emitted-masks) checked every surviving list in 73 searches against 2,031 explicit numberings. It reached all 89 catalogue entries. The [proof map](../../lean/docs/erdos151-h13.md#tranche-40--partial--lean-unverified) distinguishes the coverage argument from the two maximal-row tests.

## A sharp small floor and fewer graphs in tranche 39

Sections 134–137 give a written proof that a triangle-free graph on sixteen vertices with independence number at most five needs **32 edges**. The [lower bound](../../lean/MathProofs/Erdos151/RamseySixteen.lean) uses a pair of degree-three vertices and a twelve-vertex cut. A [four-regular example](../../lean/MathProofs/Erdos151/RamseyActiveExamples.lean) attains it. The [external checks](checks/README.md#sixteen-vertices-and-focused-coverage) also test every six-set of that example.

Sections 138–139 give two alternatives for the catalogue proof. [RootCoverage](../../lean/MathProofs/Erdos151/RamseyRowCuts.lean) now has 13 cases, down from 15. [FocusedCoverage](../../lean/MathProofs/Erdos151/RamseyFocusedRows.lean) replaces the largest of these by two cases. It needs 13 ordinary cases and one with an isolated edge, but only **16 smaller graphs** in the external search, down from 110. All 89 catalogue entries were recovered. Either coverage proof would suffice for the older row argument. Tranche 40 supplies both in unverified source. Neither enters the direct proof from 63.

## Separate finite tests in tranche 38

* Sections 128–129 give a [checker for both maximal-row tests](../../lean/MathProofs/Erdos151/RamseyRowCheck.lean) and [89 inputs](../../lean/MathProofs/Erdos151/RamseyRowCatalogue.lean). The external search passed on all 22,944 rows. The Lean calculations await replay. The original 15 cases of §129 are the starting point for §§138–139.
* Sections 130–133 use a common neighbor near the weighted triangle-free maximum to improve two of the fifteen four-mark bounds. Given the earlier inputs, this excludes (5,23,38) and (6,19,38) at 131 edges. The [conditional lists](../../lean/MathProofs/Erdos151/RamseyEndpointLists.lean) contain 42 triples at 131 edges and seven at 132. The last kernel-checked counts are 58 and eleven. The remaining layer tests are open.

The [three checks](checks/README.md#row-masks-rooted-cuts-and-endpoint-lists) are external computations. Both routes are separate from the direct argument.

## Earlier route in tranche 36

Sections 106–109 and 114–117 give two written proofs from order 64 without extra finite hypotheses. At 63 the first method uses R(3,8) ≤ 29 and R(3,9) ≤ 36. Sections 110–113 reduce them to a test on independent sets in triangle-free graphs of orders 19–21. Two catalogue generators agreed on the same 89 graphs. Section 126 separates the maximal-row test into a condition on one row and another on six distinct rows in six exact windows. Tranche 40 supplies `ActiveCuts.WindowTests` in unverified source. See the [tranche 36 verification record](../../VERIFY-179.md#tranche-36-2026-12-26) and [reproduction instructions](checks/README.md#prescribed-stars-and-six-rows).

## Earlier route in tranche 35

Sections 94–101 use six computational inputs for order 64. The tranche 36 order-63 reduction uses two of those floors, one weakened. Sections 102–105 sum the fifteen choices of four marks. With the earlier inputs the 34-vertex tests start at 125 edges, and the count lists at 131 and 132 edges shrink to 45 and seven triples. Section 127 uses the same assumptions to exclude (6,20,38) at 131, leaving 44 and seven. The last kernel-checked counts are still 58 and eleven. These tests remain open. See the [tranche 35 record](../../VERIFY-179.md#tranche-35-2026-12-26).

## Results through tranche 34

**Conditional reduction.** For a K₄-free graph of order n ≥ 63 with H(n) = 13 the target is a clique transversal of size at most n − 13. Lean proves the target for n ≥ 65. Pages 14–15 give the degree count and recoloring proof. Orders 63 and 64 remain conditional. Pages 16–37 reduce those two orders to [tests on 34 vertices at 119–132 edges](../../VERIFY-179.md#one-order-of-residual-graph). The alternative route via R(3,10) ≤ 41 is also open. Page 13 describes the 58 certified residual inputs, including every possible one-edge enlargement of the 34-vertex base. The [additional frozen checks](../../VERIFY-179.md#additional-frozen-certificates) cover every residual with a spanning copy of that base through 132 edges. The open cases all lack this copy. Page 20 gives the four possible label patterns when the saturated test has a short row. Pages 22–24 prove that a triangle-free graph on twenty vertices with independence number at most six needs at least 43 edges. This excludes every 118-edge residual. Pages 25–26 force 7-regularity at 119, raise the short-row minimum to 120 and reduce the 132-edge count combinations to fifteen. Page 27 proves a second deletion count at 119 edges and orders the two ends of the short edge. Pages 28–33 count edges between private groups and reserve entire rows. The resulting list at 132 edges contains twelve triples. With five blanks and 22 private vertices at least 37 incidences are necessary throughout the long-row tests. Page 34 shows that two unproved edge floors at 19 to 21 vertices would start both remaining ranges at 121 edges. Pages 35–37 exclude the triple (6, 20, 36) at 132 edges in Lean. The eight doubles of such a labeling form one of 352 multigraphs on the marks, each is a renaming of one of 21 configurations, and the kernel checks a tree of cases for every configuration. The last long-row test at 132 edges therefore needs only the other eleven triples (`bound_from_silent`). Pages 38–40 scope the test at 131 edges, where 62 count triples satisfy the scalar restrictions. Lean excludes the three with the most blanks, (8, 16, 36), (8, 17, 36) and (7, 19, 36), at every edge count up to 131 (`Frozen.base_triples`): the kernel checks the certificates of 4497 representatives and matches each of the 45,905 profiles of these counts to a representative under a renaming of the marks. Sections 83–85 exclude (7,19,37) through 131 edges in Lean and by an independent rational check. Lean matches all 250,683 unordered profiles to 15,647 representatives, including 105 that use the blank-neighbor deletion bound. Import `MathProofs.Erdos151.RamseySevenComplete` for `Frozen.seven_triple` and `bound_from_four_triples`. The latter leaves 58 triples at 131 edges. Lean's configurations carry the class sizes and the ordered edge total as data, and the enumeration of the profiles of the labels of two or three marks is proved complete. A refinement of the alternative by the number of blank edges excludes none of the eleven triples at 132 edges. Page 42 proves the 50-edge floor on 21 vertices. The 44-edge floor on 20 vertices alone would now remove 119 and 120. Import `MathProofs.Erdos151.RamseyCutTests` for `bound_from_twenty` and `unlisted109`. No particular numerical value of H(63) or H(64) is assumed as a known fact.

Pages 43–45 give the 119-edge mark deletion and the three small edge floors. Lean proves the 40-incidence threshold and reduces the floors to four extensions of two core orders. An exhaustive Python check excludes the four extensions. Lean certifies explicit graphs attaining 37, 44 and 51 edges at orders 19, 20 and 21. This removes 119–120 from the computational reduction. The Lean reduction still requires the 44-edge floor. [Verification and scope](../../VERIFY-179.md#tranche-34-2026-12-25)

The original dossier treats [63](../../research/erdos151-order63-complete/README.md), [64](../../research/erdos151-order64-complete/ORDER64.md) and [65 onward](../../research/erdos151-corrected-finite-band/through65/PROOF.md) separately. The formal reduction uses a wheel matching to exclude cubic cores and counts incidences directly in the mixed case. The [independent finite checks](checks/README.md) reconstruct mixed links, rooted Wagner neighborhoods and coloring witnesses. The formal proof does not consume these outputs.

## Paper reproduction

Copy only `paper.md` and `render.py` into an empty directory. Run `python3 -IB render.py` there. The tranche 34 renderer used Pycairo with Cairo 1.18.6, DejaVu Serif, Fira Sans and Fira Mono. It fixes both timestamps and reads no research files. The paired-link figure is drawn from the eight adjacency masks checked by `checks/mixed_links.py`. Font versions and renderer versions can affect PDF bytes. Two separate clean renders of the tranche 34 source on bakkie produced the [recorded hash](../../VERIFY-179.md#paper).

For the tranche 43 [main PDF](paper.pdf) the coordinator used DejaVu Serif, Sans and Mono on bakkie with a copy of the renderer adjusted to shrink fixed lines and table cells. The [supplement PDF](active-transfers.pdf) used two passes of pdflatex. See [the coordinator record](../../VERIFY-179.md#tranche-44-2026-12-26) for the file digests. The coordinator subsequently rebuilt both PDFs through §213. The [tranche 47 record](../../VERIFY-179.md#tranche-47-2026-12-26) identifies those files.
