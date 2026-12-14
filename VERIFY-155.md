# PR #155 verification

**PASS.** `SchreierDipole.headline : Headline` is unconditional at the repository pin. All three strips and seven small markings in the original `Residual` are proved in Lean. The fresh warning-as-error build, axiom audit and single-core kernel replay passed. The 20-page PDF matches the TeX.

[Original claim](research/erdos-gyarfas/dipole-linear-c3/metabelian-witness/THEOREM-METABELIAN-SCHREIER.md) · [Paper](preprints/schreier-dipoles/paper.pdf) · [TeX](preprints/schreier-dipoles/paper.tex) · [Lean map](lean/docs/schreier-dipoles.md) · [Main](lean/MathProofs/SchreierDipole/Main.lean) · [One-point supplement](preprints/schreier-dipoles/one-point.md)

## Scope and provenance

The original draft head was `2c2f0ce368175b123d194751e292f30f6cb5014b`. I integrated master `4d8225c75e3daecab390c67541c1842af5ed523a` before the verification changes and subsequently integrated `210af353f3d165c5b15d45dde1bf2db48818f9df`. The formalization tranche started from `c1b6e4fbb9689ed35dbd5f7db0d98cafcce9ca35` and integrated master `9a576cbcf7cecf471158dbcfb8d35a0f90969c01` after #156 in `212c9916510a6580c700d47b9b063c1906432ddc`. All 797 tracked files under the original `metabelian-witness` directory are unchanged. Fetched Python, JavaScript and shell programs were treated as data throughout. The independent computations below used newly written checks and literal data. Git hooks were disabled.

The target is the statement at the start of the linked research note. For a generating pair $x,y$ of a metabelian group $G$, make two copies of the finite set of right cosets $H\backslash G$. Join left $Hg$ to right $Hg,Hgx,Hgy$. Assume these three neighbors are distinct for every $Hg$. The goal is a simple cycle of length $2^k$ with $k\ge2$. In particular, no assertion about all cubic graphs or a uniform bound of 32 is being certified.

## What Lean establishes

The definitions of `Headline` and `Residual`, and the reduction from `Headline` to `Residual` by equivalence, are unchanged from the start of this tranche. [Main](lean/MathProofs/SchreierDipole/Main.lean) adds the following declarations.

* `residual : Residual` proves every alternative in the original restricted assertion. It does not need the noncontraction hypothesis.
* `headline : Headline` is `headline_iff.mpr residual`.
* `dyadic_of_metabelian H x y gen proper` applies the result directly. Its group hypotheses are `[Group G]`, `[IsMulCommutative (commutator G)]` and `[Finite (Coset H)]`. The two explicit premises are generation and properness.

### Reduction

* `Strip.fourteen` gives a simple 16- or 32-cycle if no nonzero marked period $(i,j)$ has $|i|,|i+j|\le3$ and $|j|\le2$. It does not require a finite index or a normal stabilizer. It implies the earlier unwrapped length assertion. A prescribed root is outside this statement.
* `Flat.bound` gives a simple 4-, 8- or 16-cycle when $G'\le H$. `lift_normal_two` lifts projected dyadic cycles and treats coincident projected labels. `two_by_abelian` proves existence at finite index when $G'\le HN$ for a normal 2-subgroup $N$. This last argument does not need $G'$ abelian.
* `Projected.roster_contracts` constructs a strictly smaller subgroup action from any of 27 verified markings, including the required paths and disjointness. The proof needs the corresponding coset comparison. The contraction is used in an induction. It does not by itself establish the headline.
* `Palette.reduce`, `Strip.split`, `Strip.table` and `Strip.classify` give a new direct classification. The six label changes reduce the short relations to five forms. Considering just the first horizontal return in the relevant width gives 36 parameter choices. The proof works with the actual period lattice. It does not assume a census, an affine atlas or an externally generated classification.
* `Strip.three_rows` and `Strip.slope_three` close two long models by the same word argument. Seven face values suffice. Under the absence of a simple cycle of either length, three pairs at distance two each have at least one zero. Of the 54 resulting supports, 21 mark the zero sum as nonzero in the first simultaneous round of Section 9 and 33 in the second. I independently counted these cases. Lean proves the contradiction directly in an arbitrary additive abelian group.

### Proof of the residual cases

Here $F=G'/(G'\cap H)$ and the period lattice is the kernel of the marking in $G/(HG')$. The fiber can be arbitrarily large. Appendix references are to the new paper. The [Lean map](lean/docs/schreier-dipoles.md) links the individual modules.

| Cases | Argument in the kernel |
| --- | --- |
| Strips $(0,1,2),(2,1,7),(0,2,3)$ and small $(5,1,1),(2,0,3)$ | `Strip.roots`, `Strip.remaining` and `Strip.small` check the affine windows of Appendices A and B. The last two markings use a change of identity and an exchange of labels respectively. |
| $(1,0,1)$ | `One.one_site` with `One.Data.solved` proves the full returns of the two 32-step words. Surjectivity onto the three quotients in Appendix C realizes 14 starts. There are 240 same-shore pairs per start, 225 coefficient rows, 1,025 two-polynomial exclusions and 376 selection nodes. No field enumeration is needed. |
| $(2,0,2),(2,1,2)$ | `Rail.klein` and `Rail.cyclic` share 95 word nodes in `RailRoot` and a further 16-edge test. The opposite-face identity holds at every base. The face coordinates generate $F$. This forces the linear part of $x^2$ to be the identity. Appendix D finishes by exchanging the marks or using explicit paths. |
| $(7,2,1)$ | `Double.seven` constructs the chart on the actual cosets and proves rotation of the support. The 14 local implications and the 19 nonempty supports up to rotation use 247 bivariate rows, 241 word checks and 404 word nodes. Eleven supports are eliminated directly by the zero faces and local sums. Eight require further words, as in Appendix E. |
| $(1,0,2)$ | `Slit.order_two` uses a new argument uniform in the displacement group. On retaining just one bridge the gains are $Tt+a,Tt+b$. In $F/(T-I)F$ the classes of $a,b,2a-b,2b-a$ are nonzero by properness and two octagons. The 31 walks in Appendix F give $(T-I)(b-a)=0$ via 106 nodes, 2,160 forbidden-class leaves, 308 direct identity leaves and 34 reuses. Applied at every base this forces $T=I$. A rectangle forces signed equality of the offsets, which then generate the cyclic fiber. The second bridge completes the proof. |

The row checkers in `Digits`, `Polynomials`, `Univariate` and `Bivariate` use exact coefficient identities. Every signed comparison has a no-carry proof. A common exponent shift is invertible. The odd-order proofs can cancel powers of two. All walks include intermediate vertices, with duplicate tests on both shores. The finite proof tables are literal Lean declarations. Neither a search program nor the output of an external solver is trusted by the proof.

## Strip data and independent replay

[Appendices A and B](preprints/schreier-dipoles/paper.tex) and the [detailed proof and verifier](preprints/schreier-dipoles/strips.md) give a common alternative to the displacement-image analysis of the three remaining strips. This proves a length bound of 32 even for arbitrary abelian fibers without a finiteness or parity assumption. For slope zero the fixed-point-free hypotheses come from properness. For slope two and two rows a fixed-point test gives a simple 4-cycle or 8-cycle. Starting the words at coordinate zero makes it possible to handle every collision by an integer relation. Projecting to the quotient by the image of $T-I$ supplies the fixed-point test.

I searched using the forward affine recurrence and verified the [slope-zero certificate](preprints/schreier-dipoles/slope-zero.json) independently with a signed suffix calculation, a different pivot order and exact integer elimination without saturation. The replay of the code printed in the supplement checked all 838 nodes and 4,930 branches. It used 168 words of length 4, 172 of length 8, 423 of length 16 and 75 of length 32. The fixed-point test discharged 3,248 branches. I also tested a missing branch, a changed root word, a false fixed-point test and an invalid child index. The verifier rejected all four.

The [slope-two certificate](preprints/schreier-dipoles/slope-two.json) uses only five levels per shore and has 171 nodes, 881 branches and 676 fixed-point tests. It also covers the order-five small marking by changing the identity matching. The [two-row certificate](preprints/schreier-dipoles/two-rows.json) uses only three levels and has 347 nodes, 1,239 branches and 860 fixed-point tests. It also covers the order-six small marking after swapping the marks. I checked all 1,356 nodes and 7,050 branches with the common verifier. The Lean version now checks the same branching proofs using 455 word declarations shared among the 1,356 nodes.

## Independent checks from the verification tranche

I reconstructed the following tests from the word and chart data, separately from the submitted verifiers. For relation membership I used sparse integer rows, Euclidean pivot reduction and exact divisibility. In odd-order modules a power of two multiplying a row may be cleared. I retained odd factors. For a reused chart node I verified that the earlier premises hold on the incoming branch. A path records vertices before steps and checks the last return separately. These checks test specific finite parts of the argument. They do not constitute an independent replay of every auxiliary computation in the research tree.

| Data or argument | Result |
| --- | --- |
| Local Schreier certificate | All 1,246 nodes reached. Recomputed the vertical integrals, endpoint relations and same-site collision lists. There were 928 length-16 and 318 length-32 words, with 35 nonzero site differences up to sign and maximum $\ell^1$ norm 7. |
| Original census | Enumerated 1,987 triangular lattice bases of indices 1 through 49. After the stated tests there were 112 residual kernels of index greater than one in 33 label orbits. Recomputing the three paths for each of 27 entries left orders 2, 4, 4, 5, 6, 7. |
| Shorter census used here | Enumerated the 36 parameter records and independently recomputed each of the six changes of labels. Thirteen records admit the listed contractions, three fall into the long slope-zero case by relabelling, and twenty give one of the seven small markings. The counts include repetitions. |
| One-point outer quotient | The [supplement](preprints/schreier-dipoles/one-point.md) contains the entire independent scalar test. Both words close formally. Three choices per coordinate give 54 tests. The polynomial contradiction uses 399 calls including the root and leaves. It applies to the odd derived-transitive case via the written residue-field argument. |
| Three-row and two-row bands | 264 three-row nodes, maximum same-shore horizontal span 4. For two rows, 2,148 variable-root nodes of span 3, including all 3,648 triples of mixed equations after projection. The translation chart had 61 words and 39 vertical branches. |
| Cyclic strips | For slopes 2 and $-2$ the respective variable-root charts had 1,324 and 1,199 nodes, with spans 7 and 9. Checked the pure collisions, the normalized mixed profiles and their small-image threshold subsets. In each chart eight ternary selections required further analysis. In the first, two candidate values coincide. In the second there are twelve eligible assignments, all covered by the three repair words. The slope-two involution and translation checks reached 568 and 4,998 nodes. |
| Slope zero | Recomputed all nine nodes for the large-image case and the mixed bounds $(16,8,4)$. Enumerating automorphisms of the 18 possible small abelian groups gave 178 parameter tuples, with the 37 listed exceptions to the period and square-zero tests. I checked the seven word identities and all 2,120 direct projections. The 50 split charts had 575 nodes, including 343 orbit tests. The eight remaining configurations reduce to period six. The separately generated period, square-zero and cubic charts are outside these numbers. |
| Order two, fixed sizes | The three displacement-image charts of order three had 66, 66 and 80 nodes, with 186 impossibility leaves. Built the automorphisms as full permutations and enumerated the pairs of distinct displacement parameters up to the centralizer, excluding the separate negative-identity case. For the 150 image-nine charts I checked 4,947 cyclic and 6,632 elementary-abelian nodes, including 10,932 terminals in total. For images of orders 5 and 7 the counts were 1,143 and 3,367 nodes. The reductions to these charts require separate arguments. |
| Order two, mixed equations | With $d=b-a$, the first two length-16 words close using $T^2d=-d$ and $T^2d=d$ respectively. The length-32 word closes identically. Its eight eligible augmentation rows yield 32 compatible subsets. The maximal counts by exponent gap are $(0,0,4),(1,1,2),(5,3,1)$. I checked the five critical words modulo five and the 14 mixed equations in the cyclotomic calculation. Zero, zero and four of these survive for independent, equal and opposite residues. |
| Order two, composite sizes | Enumerated all units for cyclic orders 9, 15, 21 and 25 and all 48 and 480 invertible two-dimensional matrices over the fields of orders three and five. Recomputed the image sizes, the restricted counts after deleting the exceptional class, the rational bounds and the projected 8-cycle. In the irreducible order-nine cases the maximum root occupancies were seven and six. The split case gave $(3,3),(9,7),(3,3)$. |
| Order four | Recomputed all 415 rail nodes, including 282 fixed-point tests and 38 pair equalities. Reconstructed the spanning tree and checked the 11 translation nodes. In the Klein marking the weighted words give lengths 16, 8, 8 with mixed-set sizes 8, 2, 2. |
| Order five | Checked 3,930 nodes using the forward affine recurrence and shifts from $-10$ to 10. There were 3,136 fixed-point nodes and 156, 464, 174 words of lengths 8, 16, 32 respectively. |
| Order six | Checked the four swap patterns and the alternate double-swap word, including the linear exponents. The length-32 and anti-eigenvalue length-16 words had 60 and 11 same-site comparisons respectively, covered by 11 and 3 forms up to sign and Laurent shift. |
| Order seven | Verified all 35 weighted patch nodes. The 128 support masks give nine surviving orbits including the empty one. All 230 nonempty-support nodes passed, with 62, 100, 12 words of lengths 8, 16, 32 and 56 contradictions. Checked the two flat words directly. |

### A sharpness check for the local bound

I used the regular group on triples $(a,b,c)$ modulo $(43,43,7)$ with multiplication $(a,b,c)(r,s,t)=(a+r,b+4^c s,c+t)$. The two marks $(1,0,1)$ and $(1,1,2)$ generate all 12,943 sheets. The group is metabelian since projection to $(a,c)$ has abelian kernel and abelian image. A short relation must satisfy $i+j=0\bmod 43$ and $i+2j=0\bmod 7$. In the range $|i|+|j|\le6$ this forces $i=j=0$.

Left translation moves any starting left vertex to the identity. From that root I enumerated all alternating paths up to length 16, cutting off revisits and immediate reversals and testing returns at lengths 4, 8 and 16. None occurred. The literal word `10101201210102102012102101020120` returned with 32 distinct pre-step vertices. Thus this 25,886-vertex example attains the local upper bound. This lower-bound computation is separate from the Lean theorems.

## Verification environment

The repo pins Lean 4.35.0 and mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine package checkout revisions used for the dependency outputs match the manifest. There are 123 scoped modules, all imported by `MathProofs.SchreierDipole.Main` or the entry point itself. The scan of this directory found zero occurrences of `sorry`, `admit`, `native_decide`, explicit axioms or unsafe declarations.

I used a clean export from `da31a0e656986a14e296b7b4a9359da707755c99` on 2026-12-14 UTC. Its scoped tree `c192d76dc2ed5114b82bf8ea383118a36dad3684` comprises 47,796 lines in `lean/MathProofs/SchreierDipole/`. The definitions and the proof through `headline_iff` match the incoming version byte for byte. The editor reported zero diagnostics. The command-line check used Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All 123 modules compiled sequentially with `-DwarningAsError=true`. A fresh output directory was first on `LEAN_PATH`, followed only by prebuilt package dependencies. No previous project oleans were available on that path. This checks the complete import closure of the entry point. The rest of the repository was outside the build.

The transitive audit covered **21,015 declarations**, including **19,240 theorem declarations**. The union of axiom dependencies was exactly `propext`, `Classical.choice` and `Quot.sound`. There were zero disallowed axioms. The 30 individual `#print axioms` checks include the certificate roots, the reduction, `residual`, `headline` and `dyadic_of_metabelian`. The latter three each use exactly those three standard axioms.

For the negative control, the checker rejected `MathProofs.SchreierDipole.Missing` for lack of oleans. Then `taskset -c 0 leanchecker --fresh -v MathProofs.SchreierDipole.Main` reported `replaying MathProofs.SchreierDipole.Main with --fresh` and exited with status 0. Both invocations were pinned to CPU 0. The shared build lock covered compilation, audit, replay and paper rendering from 03:55:32 to 04:09:06 UTC on 2026-12-14. The minimum recorded free space on the root filesystem was 121,556,942,848 bytes across 130 samples. The verified Lean tree and TeX are unchanged in the subsequent PDF and receipt commits.

### Paper receipt

I rendered [paper.tex](preprints/schreier-dipoles/paper.tex) twice at the start and twice at the end with pdfTeX 1.40.28 and shell escape disabled. All four runs produced the same 20-page [PDF](preprints/schreier-dipoles/paper.pdf) of 262,445 bytes. There were no box errors, missing characters or warnings. I inspected all 20 pages, checked the table of 31 two-row tests against `SlitRoot` and matched the 24 word entries in Sections 2 and 9 and Appendix C to the Lean tables. The supplementary checks in the preprint directory are separate from the build.

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `445106d5b840654f7183a9c9ae6a432cac135f4b8dc3a7ff3c7e09e4b775824a` |
| `paper.pdf` | `76259a4c82d78899c8065bdea555f3e31fc24e1b044cfcda1c98df2add36e740` |

### Reproduction

Use the pinned compiler and dependency outputs with a fresh output path as above. Starting in the exported `lean/` directory, use the following module order. Here `out` is the absolute path of the empty output directory and `LEAN_PATH` already points to the packages. The single-core replay below uses CPU 0 as in this run.

```bash
set -eu
export LEAN_PATH="$out:$LEAN_PATH" LEAN_NUM_THREADS=1
base=MathProofs/SchreierDipole
mkdir -p "$out/$base/Transfer"
while read -r m
do
  lean -DwarningAsError=true -o "$out/$base/$m.olean" "$base/$m.lean"
done <<'ORDER'
Grid
Balance
Tape
Cosets
Flat
Abelian
Projection
Subdivision
Arms
Digits
Polynomials
Window
Fixed
Theta
Projected
Lifting
Patterns
Roster
Catalogue
Forcing
Wide
Radius
Palette
Strip
Wrap
Spectrum
Orbit
Axes
Ribbon
Three
Band
Collision
Branches
Band00
Band01
Band02
BandRoot
RailCheck
Bivariate
Markings
Cases
Univariate
Trials
Odd
OneSite
FromPlane
Selection
Coefficients
Samples
Exclusions
Choices0
Choices1
Choices2
Choices3
Choices4
Choices5
RailEffect
Corners
CubePaths
FourSites
FaceSpan
Klein
Cyclic
DoublePaths
DoubleChart
DoubleNodes
UseWindow
Embedding
Triangle
MultiCoeffs
Hexagons
Flags
SlitCheck
SlitEffect
LocalPaths
Translations
TwoRows
Generated
Star0
Star1
Star2
Star3
Star4
Star5
Star6
Heawood6
Heawood18
Line00
Line01
Line02
Line03
Line04
Line05
Line06
Line07
LineRoot
OrderTwo
SlitRoot
Supports
Seven
OneRoot
RailRoot
Transfer/SchreierFiber
Transfer/FiberDyadicLaps
Transfer/CenterNormalizer
Transfer/DyadicPeriods
Transfer/AffineAveraging
Transfer/AffineTwoGroup
Transfer/CentralReturn
Transfer/NormalizerPeriod
Transfer/NormalizingSubgroup
Transfer/NormalizerGraphLift
Transfer/MarkedQuotientChart
Transfer/TwoShoreAction
Transfer/ActualRightCosetLift
Transfer/NormalTwoDescent
Transfer/Readout
Two
Widths
Rise00
RiseRoot
StripRoots
Main
ORDER
lean -DwarningAsError=true audit.lean
if taskset -c 0 leanchecker MathProofs.SchreierDipole.Missing
then
  echo "Unexpected success for the negative control"
  exit 1
fi
taskset -c 0 leanchecker --fresh -v MathProofs.SchreierDipole.Main
```

The audit input `audit.lean` is reproduced here.

```lean
import Lean
import MathProofs.SchreierDipole.Main

open Lean
#eval show MetaM Unit from do
  let env ← getEnv
  let mut mods : Std.HashSet Name := {}
  let mut checked := 0
  let mut theorems := 0
  let mut used : Std.HashSet Name := {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    unless (`MathProofs.SchreierDipole).isPrefixOf m do continue
    mods := mods.insert m
    checked := checked + 1
    if let .thmInfo _ := ci then theorems := theorems + 1
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "unexpected axiom {a} in {n}"
      used := used.insert a
  IO.println s!"{mods.size} modules, {checked} declarations, {theorems} theorems"
  IO.println s!"Axiom union {used.toList.mergeSort (fun a b => a.toString < b.toString)}"
  unless mods.size == 123 do throwError "unexpected module count"
  IO.println "Disallowed axioms 0"

#print axioms SchreierDipole.clear_short
#print axioms SchreierDipole.unwrapped
#print axioms SchreierDipole.Flat.bound
#print axioms SchreierDipole.lift_normal_two
#print axioms SchreierDipole.two_by_abelian
#print axioms SchreierDipole.derived_two
#print axioms SchreierDipole.derived_odd
#print axioms SchreierDipole.finite_image
#print axioms SchreierDipole.headline_iff
#print axioms SchreierDipole.compress
#print axioms SchreierDipole.Radius.dichotomy
#print axioms SchreierDipole.Palette.reduce
#print axioms SchreierDipole.Strip.split
#print axioms SchreierDipole.Strip.table
#print axioms SchreierDipole.Strip.classify
#print axioms SchreierDipole.Strip.fourteen
#print axioms SchreierDipole.Strip.three_rows
#print axioms SchreierDipole.Strip.slope_three
#print axioms SchreierDipole.Projected.roster_contracts
#print axioms SchreierDipole.Strip.roots
#print axioms SchreierDipole.One.Data.solved
#print axioms SchreierDipole.Rail.n0
#print axioms SchreierDipole.Rail.klein
#print axioms SchreierDipole.Rail.cyclic
#print axioms SchreierDipole.Double.seven
#print axioms SchreierDipole.Slit.solved
#print axioms SchreierDipole.Slit.order_two
#print axioms SchreierDipole.residual
#print axioms SchreierDipole.headline
#print axioms SchreierDipole.dyadic_of_metabelian
```
