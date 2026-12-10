# VERIFY-262 — first-hand proof and PDF verification

**Verdict: FAIL at the requested headline Lean-proof-plus-PDF bar.**

The headline autonomous-chain balance theorem has no Lean statement in this dossier. Its companion `AutonomousChainArithmetic.lean` proves three natural-number arithmetic statements, not the poset theorem. Successful component builds and a rendered paper cannot close that gap. This is a failure to meet the specified formalization bar, not a claimed mathematical counterexample to the written theorem.

Completed checks: **51/51 fresh module builds and 51/51 axiom inspections exited 0**. All **300 public theorems** use only the allowed standard axioms. Source counts: **sorry 0; admit 0; native_decide 0; axiom declarations 0**. There were 15 ordinary warnings and no placeholder-proof warnings. The final paper is a visually checked **5-page, 73,374-byte PDF**; its exact checksum and full evidence are recorded below.

Verification date: December 9, 2026 (America/Los_Angeles; the corresponding UTC run continues on December 10).
Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262`.
Inspected HEAD: `c1bdf74badf05e9a9e1ae10f25b59b9b608cd218`.

## PR scope and provenance

Read-only GitHub metadata for [PR #262](https://github.com/derekblair/math-proofs/pull/262), titled **One-third balance from a long autonomous chain**, returned the same head, branch `cleveland/poset-autonomous-chains`, and base `master` at `221b4b8032c14cd6c4c59ec4dbb701b9a785aca0`. The PR is open and draft. Its changed-file list contains 256 files, all under `research/reports/autonomous-chain-balance/`. Local comparison against that actual base gives `256 files changed, 18240 insertions(+)`. Local `master` and `origin/master` refs were stale and were not used to define the PR scope. No branch was switched or ref changed.

The PR is a cumulative research dossier: the original long-chain argument, arithmetic checks, finite fixtures, order-map and rank-swap components, later conditional bounds, and external exact search/certificate programs. Its body explicitly disclaims an end-to-end Lean result and a solution of the full conjecture. The latest source includes a degree-five certificate checkpoint, although the older PR-body discussion still calls degree five unresolved. Neither wording establishes a Lean theorem of that class.

There is no `PROOF.md` in this dossier. The audit used `README.md`, the original arithmetic companion, the companion report/Lean files, the PR body and changed-file inventory, and the checked-in paper and `VERIFY-325.md` to identify inherited artifacts. Historical verification claims were not substituted for the fresh builds below. JavaScript replays and certificate searches were not rerun and are not certified by this audit.

## Exact headline claims

For a finite poset `P`, let `C=(c₁<⋯<cₖ)` be an autonomous chain: each outsider is below every element of `C`, above every element, or incomparable with every element. Let those sets be `D,U,I`, with cardinalities `d,u,r`, and put `m=d+u`. Let `δ(P)` be the maximum, over distinct pairs, of the smaller of their two comparison probabilities in a uniformly chosen linear extension.

The README claims:

1. **Quantitative long-chain result:** if `r>0` and `k≥6`, there is a chain–incomparable-outsider comparison with balance at least `min(163/486, 1−(m+4)/(k+m+1))`; consequently `δ(P)` has that lower bound.
2. **One-third consequence:** if `r>0` and `k≥max(6,ceil((m+10)/2))`, a pair in `C×I` has comparison probability in `[1/3,2/3]`. There is no upper bound on `r`.
3. **Particular-witness obstruction:** for the disjoint union of `d₀<c₁<⋯<cₖ` and `z₁<z₂<z₃<z₄`, the comparison `d₀<z₂` has probability `9/15=3/5` at `k=1` and `25/35=5/7` at `k=2`. Thus this particular outside witness is lost under one-step expansion. This is not a counterexample to preservation of the existence of some balanced pair, or to the conjecture.

The quantitative claim must retain `r>0`; without it, a chain would contradict the asserted positive lower bound. The paper states that hypothesis explicitly. The `r=0` ordinal-sum observation in the README is a separate written statement and supplies no chain–outsider witness.

### What the headline Lean companion actually states

In namespace `MathProofs.Research.AutonomousChain`, the entire theorem content of `AutonomousChainArithmetic.lean:3–7` is:

```lean
theorem aggregate_tail_cutoff (k m : Nat) (h : m + 10 ≤ 2*k) :
    3*(m+4) ≤ 2*(k+m+1) := by omega
theorem next_atom_below_third : 3 * 80 < (243 : Nat) := by decide
theorem contraction_changes_witness :
    15 ≤ 3*9 ∧ 3*9 ≤ 2*15 ∧ 2*35 < 3*25 := by decide
```

These are exact, nonvacuous arithmetic claims. The first is the cross-multiplied threshold implication; the second compares the proposed atom constant to one third; the third checks the displayed fractions against the balance interval. The module imports only `Init`. It contains no poset, linear-extension, probability, autonomous-chain or balanced-pair definition.

### Missing formal bridges

The following necessary steps are written arguments, not consequences assembled in a dossier Lean theorem:

- Representing conditioned uniform linear extensions by constrained weakly increasing insertion-gap vectors, with the correct conditional weights and cross-order restrictions.
- The Pólya-urn coupling, monotonicity of the left/right validity probabilities, decreasing tilt in the total tail count, and stochastic-domination/expectation inequality.
- Averaging that inequality over internal orders and choosing an actual outsider with the required tail bound.
- Representing chain-insertion ranks as a mixture of binomial laws, proving the universal interior-atom bound `80/243`, and converting a median crossing into balance at least `163/486`.
- Combining the cases into the quantitative theorem and the existence of a pair in `C×I`, with all finite-poset hypotheses.
- Identifying the two contraction fractions with actual linear-extension event counts. The three arithmetic inequalities alone do not count extensions.

Thus even complete success of every component check cannot give PASS for the headline bar required by `BRIEF.md`. The full finite-poset 1/3–2/3 conjecture is outside the claim and remains explicitly unresolved in these sources.

## Statement fidelity beyond the headline

`MinimalFacetOdds.md` asserts for distinct marked minima `v,u` of any finite poset, with `A=e(P+v<u)`, `B=e(P+u<v)`, `f=e(P−v)` and `g=e(P−u)`, that `Bf≤2Ag` and `Ag≤2Bf`. It also asserts the stronger wedge bounds `nfC≤2(n−1)DA` and `(n−1)DA≤nfC`, where `D=e(P−{v,u})` and `C=e(P/{v,u})`, together with their reversed-mark analogues. These imply one-third comparison probability for a first-position maximizer and a balanced pair for tied first counts. The Lean file supplies substantial finite-box injections, exact enumeration/cardinality lemmas, sum identities, leading-coefficient arithmetic and finite examples. Its report explicitly leaves the global order-map identifications, pointwise triangle counting identity, and extension-count leading-term assembly in prose. Those are not optional hypotheses that this audit can silently discharge.

`MajorityStructuralPruning.lean` supplies legal rank swaps, involution and injection bounds, and conditional zero/one-blocker exclusions on a complete legal rank roster. The strict count bounds ensure that roster is nonempty; the separately proved forward/reverse partition supports the arithmetic contradiction. These are useful conditional components, not a Lean theorem that every nonchain poset has a balanced pair. The majority-tournament reduction, conversion from extreme blockers to the formal hypotheses, and certification of the entire prefix program remain prose/program arguments.

More generally, natural-number inequalities with supplied moment, correlation, ordering, roster-completeness, or count hypotheses are certified only under those hypotheses. Finite `decide` fixtures certify their explicitly defined finite objects, not arbitrary-size posets. No missing probabilistic bridge is supplied by a successful arithmetic build. The inventory below makes each module's component scope explicit.

## Complete Lean-file scope inventory

All line numbers below are in the named Lean file within the dossier. This is an inventory of the formal components, not a claim of fresh-build success.

| File | Exact component scope and representative declarations |
|---|---|
| AffineWordRegularity.lean | Four exact flag-count fixtures (:19); concrete noncommuting matrices with specified eigenvectors (:39); integer backward-cut/parity identities (:42,:45). No general regular-language theorem. |
| AutonomousChainArithmetic.lean | Only the natural-number cutoff and two numerical certificates quoted above (:3,:5,:6). |
| CapDeficit.lean | Truncated-natural residual count (:3) and deficit cross-multiplication (:7); no distributional convex-order theorem. |
| CommutingWordClock.lean | Polynomial commutation/trace identities (:7,:13), clock decrement/anchor interval (:19,:23), leading-tie identity (:30). |
| ConditionalFrontier.lean | Natural-number assumptions on counts yield s<2 for two competitors (:6) and s=0 for one (:32); the Shepp/sliding assumptions are inputs. |
| ConditionalPrefixPaths.lean | Endpoint factor cancellation (:7), residual masses and greedy split (:22,:28); tiny exact-hit counts/failure (:61,:66). No complete conditioned-word coupling. |
| ConvexMarkedRankCoupling.lean | One/many rank reinsertion inequalities (:6,:15) and relative-rank subtraction (:24), conditional on an input rank bound. |
| CriticalEndpointContraction.lean | Nonnegative-count overlap and exterior-swap bounds (:5,:13,:27,:31); exact marked-count recurrence values and wrong-midpoint counterexample (:56,:63). |
| DeletedPrefixRates.lean | Arithmetic excess bounds, matching residuals, scaled hazard implication (:7–32), numerical fixed-horizon obstruction (:42). |
| DeletionSlotTransfer.lean | Centered Cauchy inequality, list Cauchy, scalar variance transfer, deficit/surplus and quantile transfer (:2,:20,:61,:116); no extension-law derivation. |
| DetachedAnchorCPC.lean | Binomial-ratio arithmetic (:4), Hadamard/scaling reverse-TP2 closure (:9,:14), two-summand cross inequality with explicit mixed-term premise (:20). |
| DirectedBlockerFixture.lean | Dominated-jump arithmetic contradiction (:4), one explicit finite legal-path/deficit certificate (:45). |
| DisconnectedSeparator.lean | Finite rational range checks and several explicit inequalities/one five-margin fixture (:27–42); no arbitrary-tail separator theorem. |
| EarlyRelease.lean | Exact separator/cut constants (:5,:10), two specified abstract chamber-weight fixtures for Shepp margins/head bounds (:24,:32,:33). |
| ExactFibonacciSigns.lean | Exact core lists (:17,:18), universal polynomial defect recursion and parity (:23,:31), core count identity (:43). |
| FibonacciCaps.lean | Conditional bulk inequalities and one Fibonacci step range (:5,:17,:22); no arbitrary-cap classification or census theorem. |
| FinitePivotRateArithmetic.lean | First/second/third power sums (:15,:23,:32), natural AM–GM and square-rate inequality (:39,:50). |
| FixedAnchorCPCBarriers.lean | Five explicitly enumerated anchor/rank/swap fixtures and a strict comparison reversal (:20,:28,:40,:45,:55). |
| ForcedMinimalStem.lean | Scalar crossing and exhaustion contradiction (:5,:10), concrete chain arithmetic fixture (:14). |
| GeneralWindowCoupling.lean | Integer interval contraction/expansion inverses and monotonicity (:8–24), release/deadline exchange, hole capacity and shifted-window arithmetic (:29–38). |
| HeadProbability.lean | Three exact rational/polynomial cutoff signs (:13,:17,:22), not a general head-probability statement. |
| HingeNearTie.lean | Universal integer pointwise hinge inequalities (:12,:33) and exact rational/Taylor numerical certificates (:54–66), not the full probabilistic 37/36 theorem. |
| JointRankWindowMLR.lean | Collision exclusion and nonempty mixed release/deadline interval arithmetic (:4–24), not a joint-rank likelihood-ratio theorem. |
| MajorityRunsFixture.lean | Arithmetic dominated-jump contradiction (:4) and one 49-extension fixture with specified majority/minority/unmatched counts (:34). |
| MajorityStructuralPruning.lean | General finite legal-rank swap/involution/counting and blocker contradiction rules (:28,:60,:104,:141,:158,:175), plus partition (:194), under explicit roster/event/structural assumptions. |
| MinimalFacetOdds.lean | Conditional facet-to-odds arithmetic (:6,:26,:33); genuine component-swap injections and finite cardinality consequences (:133–360); finite sums/grid bounds, leading-coefficient arithmetic (:381–516); two literal deletion fixtures (:544,:569). Missing general weak-map/extension assembly. |
| MixedSpectralThresholds.lean | One actual grid-port enumeration (:20), universal polynomial defect/commutation/centered-comparison identities (:29–40), primitive trace integer residue (:45). |
| NearTieMinima.lean | Low/high scalar moment cases and their combined implication B<2A for ratio 1999G<=2000F (:7–93), with explicit moment/positivity assumptions. |
| OrdinalCPC.lean | Scalar pairwise column composition (:5–49), finite rotated-array CPC/log-concavity/shuffle barrier (:79–88), parametric polynomial shuffle failure (:96,:101). |
| OrientedHeadCutoffArithmetic.lean | Scalar impossibility at 4/15 under strict comparison, partition and oriented-odds hypotheses (:5); addition of oriented inequalities (:28). |
| PrimeAdjacencyFixture.lean | One exact 169-extension fixture including strict majority, module census and adjacent blocker/count lists (:30). |
| QuantileCapGap.lean | Rational pointwise/covariance certificates and constants (:4–89), plus real exponential/logarithmic monotonicity/bound lemmas (:98–132). The finite-poset 207/200 near-tie interpretation is not assembled. |
| RankTailBarrier.lean | Explicit forward/reverse coefficient lists, negative discrete coefficient and support (:24–33), universally nonnegative integer quadratic (:41). |
| RankTiltedOddsArithmetic.lean | Pair-factor/covariance identities, finite weighted Chebyshev (:5–58), scalar contradiction at 257/1000 given the odds and partition hypotheses (:75). |
| RankWindowMLR.lean | Conditional cross-product composition (:4,:13) and pinned-rank/marker arithmetic (:22–28), no general window law. |
| RegenerationInequality.lean | Universal one/two-sided induction from C*m(t+1)<=(C-1)*m(t) to the powered bound (:5,:21); coupling step bound remains a premise. |
| ReleaseWordCoupling.lean | Five set-inclusion insertion cases (:11–31), release/deadline shift arithmetic and rank reinsertion (:35–61); no full sampling/coupling theorem. |
| SeparatorFrontier.lean | Two finite extension-count counterexamples (:45,:54) and conditional scalar bounds t<=3 / 86D<25F (:60,:69). |
| SharpBlockOddsArithmetic.lean | Integer exchange-ratio/denominator identities and monotonicity (:3–18), explicit minimal-factor-two arithmetic fixture (:29). |
| SharperNearTieMinima.lean | Cubic and monotonicity inequalities (:3,:15), scalar 203/200 near-tie implication under moment bounds (:29). |
| ShiftedWindowLogConcavity.lean | Min/max/intersection midpoint arithmetic (:4–17), cross-product log-concavity assuming the two overlap-ratio bounds (:25). |
| SternPoset.lean | Explicit finite flags (:23), universal integer ray/cross-product recursion and exact index comparison (:37–80), conditional state separation (:95), row-crossing and central algebraic balance certificates (:105–133). Not a full arbitrary-word poset semantics theorem. |
| TailExchange.lean | Conditional exchange ratio/cap arithmetic (:3,:6), sign-scaled and finite-list children bounds (:8,:22). |
| ThinPosetNonTP2.lean | Concrete encoded relation, degree<=4 and ideals checks (:31–37), exact 3x3 transfer matrix and incompatible inequalities (:41,:44). |
| TwoMinimumCutoffArithmetic.lean | Shepp polynomial/slack identity, histogram obstruction, TP2 conditional split, association rearrangement and decimal-to-101/400 conversion (:3–41). |
| TwoMinimumCutoffFinite.lean | Exact closed Boolean finite certificates `quarter_finite_check` (:261) and `cutoff_certificate` (:263), whose definition checks shape coverage/trees/residuals (:258–260). Semantic connection to arbitrary two-minimum posets remains separate. |
| TwoSidedFrontier.lean | Two specified literal poset counts (:45,:53) and conditional group-product failure (:61). |
| VariableCutoffBarrier.lean | Specified conditional/unconditional counts and strict conditional obstruction (:22–30); parametric positive-natural family inequality (:34). |
| VarianceFacetOdds.lean | Scalar variance/near-tie inequalities including 41/40 (:4–66), finite weighted Chebyshev with valid ordered rows (:109–141), conditional clone criterion (:157). |
| WeightedClosure.lean | Nonpositive closed-set arc transfer and residual-to-original inference (:7–28), abstract inversion saturation and branching alternative (:41,:50). |
| WindowDeletionBarriers.lean | Concrete conditional-middle, unconditional-gap, late-release and nonminimal-deletion counts and numerical failures (:25–59). |


## Independently reproduced prefix-extrema wording defect

Inspected actual `grouped-enhanced-cone-replay.cjs:143–152`, including the closure-local `cmp` and both structural checks. `MajorityStructuralPruning.md:28` says its prefix `cmp` evaluation of A/B and their extrema holds for every valid completion. The claim of **exact extrema** is false. It misses future/future comparabilities at distances <=b.

Reproduction command (no search launched):

    node /tmp/math-verify-262-prefix-extrema.cjs

Exit code: 0. Full output is also `/tmp/math-verify-262-prefix-extrema.json`. The evaluator copies only the observed `cmp`/structural logic, independently enumerates the four-vertex relation, checks transitivity, maximum incomparability degree and absence of dangling future bits, then compares the blocker sets. Key exact output:

    D=3, b=5
    prefix=[1,3], completion=[1,3,0,0]
    comparable=[[0,2],[0,3],[2,3]]
    incomparable=[[0,1],[1,2],[1,3]]
    incomparabilityDegrees=[1,3,1,1]
    transitive=true, noDanglingBits=true, prefixRelationSubset=true
    prefixBlockers={A:[],B:[2,3],Amax:[],Bmin:[2,3]}
    completionBlockers={A:[],B:[2,3],Amax:[],Bmin:[2]}
    prefixStructural=false, completionStructural=true

Thus the historical caveat is real and independently reproduced. The completion is the chain 0<2<3 plus isolated 1. It is a valid naturally labelled bounded-degree poset, not a strict-majority counterexample.

The corrected sufficiency implication is valid: on every valid completion, the prefix comparison relation is a **subrelation** of the completed relation. For this check i,j are already in the prefix, so membership in A=Pred(j)\\Pred(i) and B=Succ(i)\\Succ(j) is determined by their known masks; a future candidate B vertex is certified to exist by its required incomparability bit with j. No candidate beyond j+b can be in B because it is comparable after both i,j. A lies entirely inside the prefix, so Amax is exact. Comparisons between future B vertices can be missing, hence every actual B-minimum lies in the computed Bmin, and computed Bmin can be larger. Therefore computed |Amax|+|Bmin|<=1 still implies the actual sum<=1, exactly what the pruning rule needs. Rule 1's A=B=empty test is unchanged. The wording defect does not invalidate the Lean rank-swap/count lemmas or establish a false-positive prune in this logic. The inspected Lean, report, and replay sources were left unchanged by this reproduction.

## Complete written-report inventory: first half

Read full text of sorted non-VERIFY `*.md` files at indices 0–38. This inventory distinguishes each written/report claim from what the Lean companions actually state. It does not certify the external citations or independently re-prove all written results. Build results belong to VERIFY-262. Paths are relative to `research/reports/autonomous-chain-balance/`.

| Report | Headline and honest verification scope |
|---|---|
| CASSINI-ZERO-MARGIN.md | For arbitrarily long identical marked windows, connected bounded-degree examples have opposite exact one-third signs for a specified pair; a degree-three variant flips a fixed two-query Golden Partition strategy. Written tail/core derivation plus finite JS replay, explicitly no Lean proof. Does not decide existence of some balanced pair or some successful strategy. |
| CRITICAL-ENDPOINT-CONTRACTION.md | Weak critical pairs satisfy `2p(y,x)<=p(z,x)+p(y,z)`, with strictness for nontwin antichain triples; derives restrictions on maximum reversals in the neighborhood-dominance order, and gives a width-three midpoint-shortening obstruction. Lean checks conditional exterior/overlap arithmetic and exact fixture numerators/signs, not the general swap proof or poset interpretation. |
| CapDeficit.md | Universal finite-grid stop-loss and continuous cap-deficit convex order, yielding all-order clone count inequalities. Lean checks the residual identity and deficit algebra; earlier modules provide box injections/Chebyshev. Their composition, continuous limit and general clone-count identification remain prose. |
| CommutingWordExactDecision.md | Written decidability theorem for arbitrary regular words of positive commuting two-port 2x2 transfers, including rank-one resets and algebraic thresholds. Uses two-mode spectral reduction, effective logarithmic separation and exponent-relation feasibility. Replays verify finite instances, not the large cutoff/lattice solver; Lean checks local clock/transfer identities only. No noncommuting/general-poset claim. |
| ConditionalAnchorCPCFrontier.md | Explicit fixed-rank/conditional coupling and neighbor-probability obstructions; unrestricted CPC and certain fixed-first-anchor MLR questions remain open. WindowDeletionBarriers and FixedAnchorCPCBarriers kernel-check the displayed finite counts/inequalities. Sampled max-flow/MLR successes are expressly evidence, not universal theorems. |
| ConditionalFrontier.md | Written chain-ideal frontier product/sliding inequality; under no balance, width three forces first/last fork predecessor/successor coincidences. Lean verifies only one-/two-competitor integer consequences; Shepp conditioning, sliding injection and full poset reduction remain prose. No width-three solution. |
| ConditionalPrefixPaths.md | Written survival-conditioned first-choice dominance, mixed-horizon inequality and whole-word nested-prefix coupling under ideal deletion; exact-hit conditioning has a finite counterexample. Lean checks endpoint-factor cancellation, residual routing arithmetic and the tiny counterexample; the universal couplings remain unformalized. |
| ConvexMarkedRankCoupling.md | Written uniform shifted release/deadline coupling and joint relative-rank monotonicity for translated convex marked sets, with a disconnected-graph obstruction to dropping convexity in this proof. Lean proves repeated reinsertion and relative-rank arithmetic only; stationary coupling and poset reduction remain prose. |
| CoupledSuffixConeGap.md | Exact written prefix/exterior-order and grouped-ideal factorizations, two-sided product coupling, and a computer-assisted degree<=4 gap/classification at 436/1250 with the three-element tight summand exception. Closed integer-certificate tree, not a size census; standalone JS certificates are explicitly not Lean proofs. Also states conditional search termination under a strict one-sided infinite-word hypothesis; does not prove that hypothesis generally. |
| CriticalRunTrimming.md | Written exterior-uniform finite-location reduction for balanced pairs inside homogeneous positive two-state runs, including critical limiting signs; feeds the two-run decision argument. Finite replay checks trimming algebra, with no end-to-end Lean or arbitrary-poset/word decision claim. |
| DIRECTED-BLOCKER-FLOW.md | Written conditional forward-blocker projection and directed deficit-flow principle; seven-label fixture and six representative skeleton certificates. Lean checks the 49-extension case's explicit paths/arcs/counts only. Report expressly does not cover all six-run configurations; later six-run report expands coverage. |
| DeletedPrefixEnvelope.md | Written rank-hazard-envelope moment inequality and exact rational sufficient comparison test, never weaker than the earlier clone test and stronger on sampled instances. BigInt replay/ablation checks examples; global hazard and this corollary are not end-to-end Lean. |
| DeletedPrefixHazards.md | Written universal ideal-deletion scaled first-hit hazard inequality, survival-ratio order and rank-gap moment corollaries, based on mixed-endpoint geometry and a stationary prefix exchange coupling. Lean checks excess/marginal/hazard arithmetic and the same-horizon counterexample, not the mixed-endpoint/coupling/combinatorial theorem. |
| DeletionSlotTransfer.md | General arithmetic variance and sharp histogram sufficient conditions for preserving a comparison after reinsertion, plus exact limitations/witness examples. Lean covers integer/list inequalities; insertion-slot-to-extension bijection remains prose. Exploratory deletion scans make no general preservation claim. |
| DetachedAnchorCPC.md | Written nonlocal CPC for constant-window endpoint anchors with detached predecessor/successor blocks, and closure under detached interval padding. Lean checks ratio, product/scaling and two-summand determinant algebra; full counting bijections/MLR dependencies and infinite classes remain prose. |
| DetachedMiddleSeparatorCPC.md | Written multivariate CPC for `A disjoint-union (B ordinal-sum {y} ordinal-sum C)` with arbitrary upstream/downstream marked subsets, via splice and opposite TP2 factors. OrdinalCPC verifies finite-list composition algebra; splice and inherited coupling/MLR results remain unformalized. |
| DisconnectedSeparator.md | Written width-three reduction excluding a no-balance two-slot separator with disconnected upper comparability graph, using independent shuffle laws, classical rank inequalities and exact constants. Seven Lean certificates cover finite/numerical ranges and margins, not the full separator deduction or classical dependencies. |
| EarlyRelease.md | Written necessary exceptional second-vertex mass >0.0437 for a remaining width-three separator; supplies abstract chamber distributions showing scalar Shepp/head constraints alone are insufficient. Five Lean certificates check constants/abstract margins only; pairing and minimization remain prose. Abstract tables are not asserted to be realizable posets. |
| ExactBoundaryCertificates.md | Written exact robust-window and majority-prefix certificate reductions; closed JS checks cover degree 1/2/3 variants, while capped degree-3/4 attempts are expressly inconclusive. No Lean verification of this addition and no new general conjecture theorem. |
| ExactFibonacciSigns.md | Written exact semilinear decision procedure for any fixed template with arbitrary Fibonacci run lengths, and a degree-five designated-pair oscillation family. Lean verifies core counts, quadratic defect recurrence and scaled comparison identity; gluing, semilinearity and all-template semantics remain prose. The example still has another balanced pair. |
| ExplicitVarianceRangeCutoff.md | Written quantitative extraction of cited range/variance and width arguments: polynomial-logarithmic incomparability-degree bound in rank deviation and explicit astronomical cutoff `3^(13*10^30)` for balance<=1/3. Exact replay checks elementary constants/finite cases; no full Lean theorem or independent replacement of cited results. Does not decide exact balance infimum. |
| FIVE-MAJORITY-RUNS.md | Written all-size theorem: at most five comparable runs in the strict-majority order force a balanced pair. Lean checks a six-run finite obstruction to pointwise charging and a dominated-jump arithmetic lemma, not the all-size theorem. Run count is not minimum jump number or width. |
| FiniteExtremalApproximation.md | Written uniform locality and finite-automaton additive approximation to bounded-degree balance infimum, polynomial in inverse precision for fixed degree; cited degree cutoff yields computability of global infimum. Exact finite replays, expressly no Lean proof. Equality with 1/3 and a margin-independent counterexample-size bound remain open. |
| FinitePivotRate.md | Written sharp-order `Theta(n^(-1/2))` convergence of minimal-pivot strong odds to 4/3, explicit finite-n bound and distinct asymptotic lower/upper constants. Lean checks power sums and AM–GM/square arithmetic; poset reduction, real inequalities and asymptotics remain prose. Exact optimal asymptotic constant is open. |
| ForcedMinimalStem.md | Written rank budget `(1-alpha)^k>2/3` for a minority-free forced stem, with chain-ideal and two-minimum consequences. Lean checks crossing/exhaustion arithmetic and a numerical fixture; rank log-concavity and full poset argument remain prose. |
| FreelyAttachedUpperCPC.md | Written multivariate nonlocal CPC for arbitrary old poset with a new upper block attached through the middle marker; extends to a functional rank-dependent attachment cutoff whose 1-Lipschitz property is proved in prose. Uses existing OrdinalCPC composition algebra; splice and inherited joint deletion/MLR theorems are not assembled in Lean. |
| GeneralFiniteRankOdds.md | Written normalized shadow injection, finite-rank mixture bound and closed-form block-star odds strengthening for arbitrary predecessor count; asymptotic statement is for a relaxed prefix law on the square-root scale. Exact JS replays, expressly no Lean kernel verification of this theorem. |
| GeneralShiftedWindowCoupling.md | Written uniform whole-word stochastic coupling for arbitrary two-sided integer windows on translated consecutive domains; removes convexity via Hall connectivity and tight-block product induction, then treats arbitrary marked subsets and interval support. Lean verifies compression/expansion, local exchange, hole capacity and reinsertion arithmetic only. Hall/stationarity/induction and general poset theorem remain prose; arbitrary nonconsecutive slot sets are explicitly excluded by a counterexample. |
| GeneralWindowIdealDeletion.md | Written stochastic and marginal/joint likelihood-ratio order for deleting release-one ideals under shared two-sided windows, including earlier domain translation. Proof uses weak propagation, moving holes, tight blocks and Hall paths; only the small counterexamples to dropping minimality/release-one assumptions are directly kernel-checked in WindowDeletionBarriers. No full Lean/CPC theorem. |
| GlobalBalanceApproximation.md | Written local-error `2(1-1/binomial(2D,D))^t` bound and finite graph approximation of the balance infimum, with computable global infimum via cited qualitative cutoffs. RegenerationInequality proves only propagation of assumed step bounds; maps, coupling, automaton and external cutoffs remain prose. Equality at 1/3 is not decided. |
| GroupedEnhancedCone.md | Method report: grouped exterior ideals tighten exact suffix-cone certificates and close the degree-four target tree faster; deterministic finite count comparisons are not an independent semantic proof. Explicitly no full Lean claim. Its then-open degree-five status is superseded by the following reports. |
| GroupedEnhancedD5.md | Reports a closed exact degree-five prefix search (46,475 nodes), with candidate-superset replay. A known thin-poset class is recovered by this route; independent construction audit and Lean semantic bridge remain pending. “Full D6 ... remain open” means this search/program's extension, not a claim that the known degree-six mathematical class is unsolved. |
| GroupedEnhancedD5Certificate.md | Documents the exported degree-five certificate schema and optimizer-free BigInt checker for the same closed tree. Checker shares tree/column construction with exporter; report explicitly requests separate construction verification. Artifact/checker status, not a Lean theorem or unrestricted proof. |
| HeadProbability.md | Written universal bound `P(b<a,b<c)>2877/10000` for minimal b winning both comparisons weakly, yielding a separator length<=2 consequence and an upper-limit family below 1/3. Lean checks three rational/Taylor/cubic certificates, not polytope/FKG/integral arguments or the separator reduction. |
| HingeNearTie.md | Written strict 37/36 first-count near-tie window for arbitrary minima, using associated hinge and survival bounds. Lean checks integer pointwise hinges and exact constants; homogeneity/continuity extension, probabilistic integration and final poset theorem remain prose. |
| IntegratedTailDominance.md | Written all-threshold integrated cap-tail dominance and all-clone count lower bounds for arbitrary marked minima. Uses formally checked predecessor weighted-list algebra, but FKG/grid-limit/poset-count identification and the complete new theorem are not end-to-end Lean. |
| JointRankWindowLikelihoodRatio.md | Written joint pointwise count-ratio inequality for coordinatewise comparable injective marked assignments under domain translation, including order changes of incomparable marks and separated translations. Lean checks collision/nonempty-window/interval arithmetic only. Hall support/path and ratio assembly remain prose; expressly not full multivariate LR on incomparable vectors or unrestricted CPC. |
| MajorityStructuralPruning.md | Written zero-/one-extreme-blocker pruning justification; Lean does prove general legal-rank swap/injection/count contradiction components for an explicitly complete roster. Majority-order and extrema-to-hypothesis conversion remain prose. Its claim at line 28 that prefix extrema are exact is false; independently reproduced conservative-overestimate correction is recorded in the scope audit and VERIFY-262. |
| MarkedRelativeRankCoupling.md | Written whole-word coupling for shifted ideal/filter cuts and joint stochastic monotonicity of relative ranks conditional on a single marker. ReleaseWordCoupling kernel-checks local inclusion, release/deadline and reinsertion arithmetic; connectedness, generator and stationary projection remain prose. No arbitrary likelihood-ratio or CPC claim. |

## Findings beyond the already recorded headline gap

- No additional report-to-Lean scope inflation was found in these 39 full-text reports: each separates written global arguments/certificate computations from local formal ingredients. Module names should still not be read as end-to-end theorem names.
- The previously reported prefix-extrema wording defect in MajorityStructuralPruning.md:28 is present. Its conservative sufficient-condition correction remains valid; this audit does not downgrade the actual legal-roster Lean theorem on that basis.
- GroupedEnhancedCone.md's statement that degree five remains open is historical and superseded within the same dossier by GroupedEnhancedD5.md and GroupedEnhancedD5Certificate.md. GroupedEnhancedD5.md's “Full D6 ... remain open” should be read as the unfinished degree-six extension of this certificate route: ExactBoundaryCertificates.md and CoupledSuffixConeGap.md explicitly acknowledge the already known degree-six class. This is a report-status ambiguity, not a new Lean theorem.
- Historical statements of Lean versions (mostly 4.36.0) and past successful checks are not fresh verification evidence for the repository pin. The current verifier's 4.35.0 per-file build and axiom results control VERIFY-262.

## Report-by-report scope inventory, second half

Read the full text of all 39 reports below (indices 39–77 of the 78 sorted dossier `*.md` files excluding `VERIFY-*`). Their replay totals and historical review/build assertions are source claims, not fresh executions by this report-reading pass. General written results are not promoted by the component Lean builds. No additional purported end-to-end Lean theorem was found.

| Report | Headline claim and verification boundary |
|---|---|
| MinimalFacetOdds.md | Universal two-marked-minimum inequalities `Bf≤2Ag`, `Ag≤2Bf`, stronger wedge bounds and first-count consequences; five- and eleven-element deletion-witness obstructions. Lean supplies swap/count/arithmetic components and finite fixtures; global weak-map identification, triangle counting identity and leading-term assembly remain prose. |
| MixedSpectralThresholds.md | A specified comparison in an actual 5-thin transfer family has a nonsemilinear two-length balance region; fixed-data point queries are polynomial in binary lengths. Lean covers local flags and identities, not the irrational-cone/logarithmic complexity arguments or global witness existence. |
| NearTieMinima.md | `1999g≤2000f` forces `B<2A`, with geometric spacing of minima in hypothetical counterexamples. Lean checks homogeneous scalar low/high cases; survival, integration and polytope moment identification remain written. |
| NoncommutingAffineWordRegularity.md | Exact regularity for aligned positive transfer alphabets with signed inverse-integer contractions, plus a number-field variant. Separate generic positive-matrix nonregularity example is not asserted poset-realizable. Lean covers actual flags and local arithmetic, not the automaton/nonregularity theorems. |
| OrdinalSeparatorCPC.md | Positive-gap CPC for ordinal separation, freely insertable middle markers, and specified comparable downstream vectors; conditional incomparability-component reduction; abstract free-shuffle closure barrier. Lean proves finite composition algebra and explicit barrier identities; structural/MLR assembly remains prose. Signed GCPC falsity is distinguished from positive-gap CPC. |
| OrientedHeadOdds.md | Universal coefficientwise oriented bounds for exclusive minimum heads, conditional-mean rank budget and the conditional `4/15` cutoff. Lean checks combination and cutoff arithmetic; normalized-Fishburn and ideal/shuffle argument remain written. Random sample had no `λ≥3` head-direction case and is not offered as that theorem's proof. |
| QuantileCapGap.md | Inverse-hazard covariance and opposite-gap inequalities give `200g≤207f ⇒ B<2A`. Lean covers algebra, polynomial/logarithmic bounds and final constants, not continuous survival/covariance integrals or their poset interpretation. |
| README.md | Long autonomous-chain quantitative and one-third balance result with `r>0`; specified contraction-witness loss; links general minimum odds. Only cutoff and numerical certificates are in the headline Lean companion. No end-to-end theorem or full-conjecture claim. |
| REGULAR-CORRIDOR-EXACT-SIGN.md | Polynomial-bit universal test and finite counter-witness for a specified comparison or specified two-query strategy over two independent regular exterior languages. Written proof and exact replay, no general Lean algorithm; no unspecified-pair existence result. |
| RankTailFrontier.md | Beta/Bernstein rank reduction and an abstract negative-coefficient barrier despite nonnegative continuous constraints. Its opening explicitly records later written survival-ratio progress in DeletedPrefixHazards; the old unproved-frontier wording is historical. Lean covers coefficient lists and quadratic positivity, not the full rank law. |
| RankTiltedOdds.md | Sharp arbitrary-group low-predecessor star odds and stronger rank moments; conditional exclusive-two-head cutoff `(15−√33)/36`, hence `257/1000`. Lean proves five arithmetic/weighted-list components; slice/FKG/Fishburn and global poset assembly remain written. |
| RankWindowLikelihoodRatio.md | Shifted-window one-coordinate likelihood-ratio ordering; translated marked relative ranks; restricted CPC for global, isolated or constant-window endpoint anchors. Local Lean algebra/pinning only; coupling, tight-block induction and structural application remain prose. Explicitly does not sum arbitrary interior-anchor slices. |
| RelativeRankCovariance.md | Joint relative-rank regression gives `Cov(rank x,rank y)≤min(Var x,Var y)`, asymptotically sharp coefficient 1. Written consequence of marked coupling with finite replay; no full Lean proof. |
| ReleaseWordCoupling.md | Simultaneous prefix inclusion under ideal deletion with lower rank bounds, and shifted-release coupling, using legal adjacent-swap stationary laws. Lean covers set-inclusion cases and release arithmetic; graph connectivity, generator and stationarity assembly remain written. Exact-hit conditioning is excluded. |
| SEVEN-RUN-CONTIGUOUS-BLOCK-DELETION.md | Blocker-preserving contiguous deletion yields necessary conditions; exact seven-run screen reports 1,907 branches/1,882 profiles. Written projection plus external enumeration; no seven-run resolution or Lean verification. |
| SEVEN-RUN-SCREEN-AND-PROJECTION.md | Forward-blocker closure projection and arbitrary endpoint reverse-pair domination; 1,906 necessary source profiles and 1,931 branches before later refinement. External finite screen only, not realizable counterexamples or a full class theorem. |
| SHORT-MODULES-AND-BLOCKERS.md | Conditional one-step witness transfer with independent tilt/atom requirements; effective-blocker lower bound and a prime fixture showing a naive choice premise fails. Lean finite fixture only; neither universal lemma fully formalized, and existence-preserving contraction remains unresolved. |
| SIMULTANEOUS-FORWARD-SWAP-LIFTING.md | General lifting of disjoint forward swaps via ordinary effective blockers; two seven-run calibration exclusions and signed correlation obstruction. Written theorem/external replay, explicitly no Lean proof and no full seven-run coverage. One displayed successor-mask typo is recorded below. |
| SIX-MAJORITY-RUNS-THEOREM.md | Balance for the unbounded-order class whose strict majority order has at most six comparable runs; 5,632 finite patterns and integer-flow coverage. Written projection plus external exact checker, not a Lean formalization and not a width-six theorem. |
| SPARSE-CUT-LOCAL-BALANCE.md | Rectangular-partition bounds, joint local-order error and optimal eligible cut schedules without a uniform degree hypothesis. Written probabilistic/algorithmic result and finite replay; no exact-zero-margin or Lean result. |
| SYMMETRIC-TRANSFER-EXACT-SIGN-BARRIER.md | Undecidable strict one-third acceptance question for fixed strongly mixing symmetric nine-state matrices with variable rational start. Generic matrix reduction and replay algebra, explicitly no poset realization or Lean theorem. |
| SeparatorFrontier.md | Under a three-chain separator and five strict margins, run length `t≤3`; stronger disjoint-upper-chain exclusion plus two finite false-premise fixtures. Lean checks fixture counts and coarse scalar cutoffs, not separator/Shepp/cubic theorem assembly. |
| SharpBlockOdds.md | Sharp finite-size block Fishburn odds; independent-group minimal-pivot dimension-free bound and factor-two obstruction. Lean local ratio arithmetic/fixture only. The final independence restriction is this historical report's scope; RankTiltedOdds later removes it by a written proof. |
| SharpPrefixTailBox.md | Exact interleaving-DP suffix cap and safe mask propagation; complete D3 search, capped D4 runs. No Lean verification or new full degree-class result. |
| SharperNearTieMinima.md | `200g≤203f ⇒ B<2A` and stronger geometric first-count spacing. Lean cubic/monotonicity/homogeneous arithmetic; inherited moments, integrations and poset identification remain written. Later refinements are linked. |
| ShiftedWindowLogConcavity.md | Translation log-concavity for constrained word counts and arbitrary marked translations, using weak window propagation/tight blocks. Lean checks midpoint and overlap-ratio algebra, not Hall, coupling or full induction. |
| SternPosetTwoSided.md | Exact all-local-sign algorithm, context-free witness language and semilinear bounded-run exponent search for projectively unimodular positive two-state transfers; actual designated nonregular `m≥n` example. Lean local flags/sign/ray/separation; general algorithm and pushdown reduction remain written. Linear-time cited variant is not implemented; replay uses radix doubling. |
| SuffixIdealExchangeTree.md | Exchange ratios couple suffix-ideal groups; exact tree lower bound certifies eight specified prefixes. Lean arithmetic exchange/subtree components; poset construction/enumeration and full classes not formalized. Negative relaxation is not a counterexample. |
| THIN-POSET-LOCAL-BALANCE.md | Fixed-degree finite-window/minimax approximation to the infimal balance, polynomial in inverse error for fixed degree. Written regeneration/locality/automaton construction; external width/range cutoffs not extracted in this historical file. No exact one-third equality decision or Lean general proof. |
| THIN-POSET-NO-TP2.md | Actual 14-element degree-four poset gives positive cut matrix admitting no independent TP2 row/column ordering. Lean checks encoded relation, ideals, counts and numerical inequalities; incompatible-middle implication remains a short written argument. No balance counterexample. |
| THIN-POSET-RELATIVE-MIXING.md | Uniform relative error for the entire central-order event law via all-state cut floors, including rare events. Written coupling and finite replay; no exact one-third sign certificate or Lean formalization. |
| TwoMinimumCutoff.md | Exactly two minima with fixed two-by-three exclusive branch shape: `p≤101/400` forces a marked balanced pair. Lean verifies complete finite Boolean certificate and scalar algebra; arbitrary-poset slot reduction and Shepp remain written. Later `257/1000` combination is not a new end-to-end Lean theorem. |
| TwoRunExactDecision.md | Decidable two-variable homogeneous-run threshold combinations; whole-template decision with noncritical interior limits (companion trimming removes proviso). Written logarithmic cutoff/density/exponent-lattice argument; not unrestricted words, general posets or end-to-end Lean. |
| TwoSidedFrontier.md | Interior transport inequality; 16- and 18-element fixtures refute one-slot inference and multiplying two conditional Shepp groups. Lean finite DP results/product failure; universal transport, DP semantics and Shepp assembly remain written. |
| VANISHING-PREFIX-INVERSION-FLUX.md | Two-chain family has strict majority order but maximal normalized prefix flux exactly `1/(m+2)`, disproving any positive uniform flux bound. Written shuffle argument and external finite replay; no Lean or actual balance counterexample. |
| VariableCutoffBarrier.md | Infinite variable-cutoff family has wrong-sign nontrivial middle-rank slices while the full positive-gap array satisfies CPC. Lean literal `m=1` counts and symbolic scalar inequality; general counting/unconditional nonlocal proof remains written. No unrestricted CPC counterexample. |
| VarianceFacetOdds.md | Clone bound `2Af≥Ch`, criterion `(n−1)Dh>nfg`, and `40g≤41f ⇒ B<2A`. Lean weighted finite Chebyshev and exact scalar criteria; shifted-box/order-map/polytope identifications remain written. |
| WeakOrderSuffixClosure.md | Equal-suffix-weight groups, min-cut flow certificates and stronger inversion saturation; finite examples/search refinement. Five Lean abstract closure/branching facts, not semantic poset-to-program certification. Capped D5 search is historical and does not claim class closure here. |
| fibonacci-cap-stabilization.md | Exact cap criterion/stabilization for fixed Fibonacci bridges; computer-assisted all-caps-of-size-at-most-seven guarantee for arbitrary remainder. Lean only scalar bulk/range/odds lemmas; census, gluing bijection and cap classification remain external/written. No arbitrary-cap resolution or priority claim. |

### Additional report fidelity finding

`SIMULTANEOUS-FORWARD-SWAP-LIFTING.md:21` calls both calibration objects seven-run skeletons but prints its second successor-mask list as `[104,80,32,64,0,0]` (six entries). `simultaneous-forward-swap-replay.js:23` actually supplies `[104,80,32,64,0,0,0]` (seven entries). A trailing zero is missing in the prose transcription; entries such as 104 contain bit 6, so the six-entry transcription is not a complete six-vertex successor-mask encoding. This is a concrete documentation mismatch, not evidence that the program's stated certificate fails. No replay was rerun and no tracked file was changed by this reading pass.

Historical reports name Lean 4.34.1 or 4.36.0 in places. Those version strings describe earlier work and cannot replace this verification's repository pin and fresh exit/axiom records. Historical unresolved/frontier claims that have explicit follow-up links were read chronologically, not treated as fresh contradictions.


## Fresh build and axiom evidence

Actual pin: `leanprover/lean4:v4.35.0`. Compiler: `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.

All 51 dossier source files freshly compiled, and all 51 independent axiom-inspection invocations completed. All completed module build and axiom-inspection exit codes are 0; interrupted orchestration attempts are documented below. The axiom audit covers every one of the 300 public theorem/lemma declarations (plus the private helper transitively when used). Every dependency is a subset of `propext`, `Classical.choice`, `Quot.sound`. The source scan found zero prohibited tokens; `rg` exit 1 is the expected no-match result.

Initial build-volume free bytes: 1546506764288; final: 1547198271488; minimum pre-build sample: 1544964120576. Disk floor was never approached.

No tracked Lean source was altered. Initial/final SHA-256 checks match for all 51 source files. No dependency was installed, fetched, or rebuilt. All nine cached package revisions match the repository manifest. No preexisting dossier-adjacent build artifacts were found; the lane output directory was absent initially and was created clean. The run script also removes this lane output directory if present and stale dossier-adjacent artifacts before starting.

## Exact execution and artifact paths

Executed from repository worktree root:

```sh
python3 /tmp/math-verify-262-build/run.py
```

The first actual driver is preserved in /tmp/math-verify-262-build-attempt1/run.py; the four-module continuation is /tmp/math-verify-262-build/resume.py. Its subprocesses use this exact environment:

```sh
export LEAN_PATH=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/mathlib/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/plausible/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/importGraph/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/proofwidgets/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/aesop/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/Qq/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/batteries/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/Cli/.lake/build/lib/lean
```

Each row below uses the following exact parameterized commands (replace `<stem>` by the filename without `.lean`):

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/<stem>.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/<stem>.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/<stem>Audit.lean
```

Each audit file contains `import <stem>` followed by `#print axioms <fully.qualified.name>` for all public theorems/lemmas in that module. `declarations.json` preserves the complete inventory, `results.json` the expanded commands, exit codes, and wall times; `axioms-full.log` preserves all axiom output verbatim; `build-full.log` preserves all build output verbatim.

Prohibited-token scan:

```sh
rg -n '\b(sorry|admit|native_decide|axiom)\b' --glob '*.lean' /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance
```
Exit code: 1; matches: 0.

## Every module

| File | Public theorems/lemmas | Build exit | Axiom exit |
| --- | ---: | ---: | ---: |
| AffineWordRegularity.lean | 4 | 0 | 0 |
| AutonomousChainArithmetic.lean | 3 | 0 | 0 |
| CapDeficit.lean | 2 | 0 | 0 |
| CommutingWordClock.lean | 5 | 0 | 0 |
| ConditionalFrontier.lean | 2 | 0 | 0 |
| ConditionalPrefixPaths.lean | 5 | 0 | 0 |
| ConvexMarkedRankCoupling.lean | 3 | 0 | 0 |
| CriticalEndpointContraction.lean | 6 | 0 | 0 |
| DeletedPrefixRates.lean | 5 | 0 | 0 |
| DeletionSlotTransfer.lean | 10 | 0 | 0 |
| DetachedAnchorCPC.lean | 4 | 0 | 0 |
| DirectedBlockerFixture.lean | 2 | 0 | 0 |
| DisconnectedSeparator.lean | 7 | 0 | 0 |
| EarlyRelease.lean | 5 | 0 | 0 |
| ExactFibonacciSigns.lean | 5 | 0 | 0 |
| FibonacciCaps.lean | 3 | 0 | 0 |
| FinitePivotRateArithmetic.lean | 5 | 0 | 0 |
| FixedAnchorCPCBarriers.lean | 5 | 0 | 0 |
| ForcedMinimalStem.lean | 3 | 0 | 0 |
| GeneralWindowCoupling.lean | 7 | 0 | 0 |
| HeadProbability.lean | 3 | 0 | 0 |
| HingeNearTie.lean | 8 | 0 | 0 |
| JointRankWindowMLR.lean | 5 | 0 | 0 |
| MajorityRunsFixture.lean | 2 | 0 | 0 |
| MajorityStructuralPruning.lean | 12 | 0 | 0 |
| MinimalFacetOdds.lean | 42 | 0 | 0 |
| MixedSpectralThresholds.lean | 5 | 0 | 0 |
| NearTieMinima.lean | 5 | 0 | 0 |
| OrdinalCPC.lean | 10 | 0 | 0 |
| OrientedHeadCutoffArithmetic.lean | 2 | 0 | 0 |
| PrimeAdjacencyFixture.lean | 1 | 0 | 0 |
| QuantileCapGap.lean | 15 | 0 | 0 |
| RankTailBarrier.lean | 5 | 0 | 0 |
| RankTiltedOddsArithmetic.lean | 5 | 0 | 0 |
| RankWindowMLR.lean | 5 | 0 | 0 |
| RegenerationInequality.lean | 2 | 0 | 0 |
| ReleaseWordCoupling.lean | 9 | 0 | 0 |
| SeparatorFrontier.lean | 4 | 0 | 0 |
| SharpBlockOddsArithmetic.lean | 5 | 0 | 0 |
| SharperNearTieMinima.lean | 3 | 0 | 0 |
| ShiftedWindowLogConcavity.lean | 4 | 0 | 0 |
| SternPoset.lean | 11 | 0 | 0 |
| TailExchange.lean | 4 | 0 | 0 |
| ThinPosetNonTP2.lean | 5 | 0 | 0 |
| TwoMinimumCutoffArithmetic.lean | 6 | 0 | 0 |
| TwoMinimumCutoffFinite.lean | 2 | 0 | 0 |
| TwoSidedFrontier.lean | 3 | 0 | 0 |
| VariableCutoffBarrier.lean | 4 | 0 | 0 |
| VarianceFacetOdds.lean | 10 | 0 | 0 |
| WeightedClosure.lean | 5 | 0 | 0 |
| WindowDeletionBarriers.lean | 7 | 0 | 0 |

## Warnings

15 ordinary linter warnings. Zero proof-placeholder warnings. Full warning bodies remain in build-full.log.

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DeletedPrefixRates.lean:33:18: warning: Variable name `hh` is not explicitly referenced.
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DeletedPrefixRates.lean:33:31: warning: Variable name `hh'` is not explicitly referenced.
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DetachedAnchorCPC.lean:6:48: warning: This simp argument is unused:
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DetachedAnchorCPC.lean:6:67: warning: This simp argument is unused:
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/GeneralWindowCoupling.lean:13:39: warning: Variable name `h` is not explicitly referenced.
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/JointRankWindowMLR.lean:18:33: warning: Variable name `ra` is not explicitly referenced.
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MajorityStructuralPruning.lean:30:5: warning: Variable name `hij` is not explicitly referenced.
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MinimalFacetOdds.lean:305:27: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MinimalFacetOdds.lean:553:4: warning: Variable name `k` is not explicitly referenced.
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MinimalFacetOdds.lean:554:4: warning: Variable name `k` is not explicitly referenced.
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/OrdinalCPC.lean:27:16: warning: This simp argument is unused:
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/QuantileCapGap.lean:140:47: warning: this tactic is never executed
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/QuantileCapGap.lean:140:43: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/QuantileCapGap.lean:140:47: warning: Unused tactic linter: `ring` does nothing.
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/TailExchange.lean:8:52: warning: Variable name `hp` is not explicitly referenced.
```

## Standard-axiom sets

- propext: 33 declarations.
- (none): 65 declarations.
- propext, Quot.sound: 86 declarations.
- propext, Classical.choice, Quot.sound: 116 declarations.

## Cache revision verification

| Package | Commit |
| --- | --- |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| plausible | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| LeanSearchClient | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| importGraph | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| proofwidgets | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| aesop | `4a174c490d8707121c4a9290800489f105d85e07` |
| Qq | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| batteries | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| Cli | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

## Complete driver: cleanup, pinned environment, audit generation, and execution

```python
from pathlib import Path
import concurrent.futures, hashlib, json, os, re, shlex, shutil, subprocess, time
root=Path('/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262')
dossier=root/'research/reports/autonomous-chain-balance'
logs=Path('/tmp/math-verify-262-build')
out=root/'lean/.lake/verify-262'
lib=out/'lib/lean'
lean=Path('/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean')
cache=Path('/home/derekblair/lean-cache/mathlib-56a00585/packages')
sources=sorted(dossier.glob('*.lean'))
assert len(sources)==51
pin=(root/'lean/lean-toolchain').read_text().strip()
assert pin=='leanprover/lean4:v4.35.0'
manifest=json.loads((root/'lean/lake-manifest.json').read_text())
cache_checks=[]
for p in manifest['packages']:
    d=cache/p['name']
    rev=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
    assert rev==p['rev'], (p['name'],rev,p['rev'])
    cache_checks.append({'package':p['name'],'revision':rev})
cleaned=[]
# Remove only this lane's output tree and artifacts belonging to dossier modules.
if out.exists():
    shutil.rmtree(out)
for source in sources:
    for ext in ('.olean','.ilean','.olean.server','.olean.private','.ir','.c','.bc'):
        artifact=source.with_suffix(ext)
        if artifact.exists():
            artifact.unlink()
            cleaned.append(str(artifact))
lib.mkdir(parents=True)
(logs/'audit').mkdir(exist_ok=True)
lean_path=':'.join([str(lib)]+[str(cache/p['name']/'.lake/build/lib/lean') for p in manifest['packages']])
env=os.environ.copy()
env['LEAN_PATH']=lean_path
records=[]
decls={}
for source in sources:
    stack=[]
    names=[]
    for line in source.read_text().splitlines():
        m=re.match(r'\s*(namespace|section)(?:\s+(\S+))?\s*$',line)
        if m:
            stack.append((m[1],m[2] or ''))
            continue
        if re.match(r'\s*end(?:\s+\S+)?\s*$',line):
            if stack: stack.pop()
            continue
        m=re.match(r'\s*(?:theorem|lemma)\s+(\S+)',line)
        if m:
            prefix='.'.join(x[1] for x in stack if x[0]=='namespace')
            names.append((prefix+'.' if prefix else '')+m[1])
    decls[source.stem]=names
assert sum(map(len,decls.values()))==300
(logs/'declarations.json').write_text(json.dumps(decls,indent=2)+'\n')
meta={'root':str(root),'dossier':str(dossier),'output':str(out),'lean':str(lean),'lean_path':lean_path,'pin':pin,'cache':cache_checks,'cleaned_artifacts':cleaned,'disk_initial':shutil.disk_usage(out)._asdict(),'initial_source_sha256':{str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'version':subprocess.check_output([str(lean),'--version'],text=True).strip()}
(logs/'metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
scan_cmd=['rg','-n',r'\b(sorry|admit|native_decide|axiom)\b','--glob','*.lean',str(dossier)]
scan=subprocess.run(scan_cmd,text=True,capture_output=True)
(logs/'prohibited-scan.log').write_text(scan.stdout+scan.stderr)
meta['scan']={'command':shlex.join(scan_cmd),'exit_code':scan.returncode,'hits':len(scan.stdout.splitlines())}
(logs/'metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
def run(source):
    free=shutil.disk_usage(out).free
    if free<110_000_000_000: raise RuntimeError('Disk floor approached: '+str(free))
    cmd=[str(lean),'--root='+str(dossier),'-o',str(lib/(source.stem+'.olean')),str(source)]
    before=time.monotonic()
    with (logs/(source.stem+'.build.log')).open('w') as f:
        p=subprocess.run(cmd,env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT)
    result={'file':source.name,'build_command':shlex.join(cmd),'build_exit':p.returncode,'build_seconds':round(time.monotonic()-before,3),'free_bytes':free,'theorems':decls[source.stem]}
    if p.returncode==0:
        audit=logs/'audit'/(source.stem+'Audit.lean')
        audit.write_text('import '+source.stem+'\n'+''.join('#print axioms '+name+'\n' for name in decls[source.stem]))
        audit_cmd=[str(lean),str(audit)]
        with (logs/(source.stem+'.axioms.log')).open('w') as f:
            a=subprocess.run(audit_cmd,env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT)
        result['axiom_command']=shlex.join(audit_cmd)
        result['axiom_exit']=a.returncode
    print(source.name, 'build='+str(result['build_exit']), 'axioms='+str(result.get('axiom_exit')),flush=True)
    return result
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    for r in pool.map(run,sources):
        records.append(r)
        (logs/'results.json').write_text(json.dumps(records,indent=2)+'\n')
meta['disk_final']=shutil.disk_usage(out)._asdict()
meta['source_unchanged']=all(hashlib.sha256(p.read_bytes()).hexdigest()==meta['initial_source_sha256'][str(p.relative_to(root))] for p in sources)
(logs/'metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
with (logs/'axioms-full.log').open('w') as f:
    for r in records:
        f.write('### '+r['file']+'\n')
        path=logs/(Path(r['file']).stem+'.axioms.log')
        if path.exists(): f.write(path.read_text())
        else: f.write('NOT RUN: source build failed\n')
        f.write('\n')
with (logs/'build-full.log').open('w') as f:
    for r in records:
        f.write('### '+r['file']+'\n')
        f.write((logs/(Path(r['file']).stem+'.build.log')).read_text())
        f.write('\n')
print('COMPLETE',len(records),flush=True)
```

## Expanded commands and exit codes for every module

```text
FILE AffineWordRegularity.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/AffineWordRegularity.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/AffineWordRegularity.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/AffineWordRegularityAudit.lean
EXIT 0

FILE AutonomousChainArithmetic.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/AutonomousChainArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/AutonomousChainArithmetic.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/AutonomousChainArithmeticAudit.lean
EXIT 0

FILE CapDeficit.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/CapDeficit.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/CapDeficit.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/CapDeficitAudit.lean
EXIT 0

FILE CommutingWordClock.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/CommutingWordClock.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/CommutingWordClock.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/CommutingWordClockAudit.lean
EXIT 0

FILE ConditionalFrontier.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/ConditionalFrontier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/ConditionalFrontier.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/ConditionalFrontierAudit.lean
EXIT 0

FILE ConditionalPrefixPaths.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/ConditionalPrefixPaths.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/ConditionalPrefixPaths.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/ConditionalPrefixPathsAudit.lean
EXIT 0

FILE ConvexMarkedRankCoupling.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/ConvexMarkedRankCoupling.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/ConvexMarkedRankCoupling.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/ConvexMarkedRankCouplingAudit.lean
EXIT 0

FILE CriticalEndpointContraction.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/CriticalEndpointContraction.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/CriticalEndpointContraction.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/CriticalEndpointContractionAudit.lean
EXIT 0

FILE DeletedPrefixRates.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/DeletedPrefixRates.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DeletedPrefixRates.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/DeletedPrefixRatesAudit.lean
EXIT 0

FILE DeletionSlotTransfer.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/DeletionSlotTransfer.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DeletionSlotTransfer.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/DeletionSlotTransferAudit.lean
EXIT 0

FILE DetachedAnchorCPC.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/DetachedAnchorCPC.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DetachedAnchorCPC.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/DetachedAnchorCPCAudit.lean
EXIT 0

FILE DirectedBlockerFixture.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/DirectedBlockerFixture.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DirectedBlockerFixture.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/DirectedBlockerFixtureAudit.lean
EXIT 0

FILE DisconnectedSeparator.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/DisconnectedSeparator.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DisconnectedSeparator.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/DisconnectedSeparatorAudit.lean
EXIT 0

FILE EarlyRelease.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/EarlyRelease.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/EarlyRelease.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/EarlyReleaseAudit.lean
EXIT 0

FILE ExactFibonacciSigns.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/ExactFibonacciSigns.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/ExactFibonacciSigns.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/ExactFibonacciSignsAudit.lean
EXIT 0

FILE FibonacciCaps.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/FibonacciCaps.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/FibonacciCaps.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/FibonacciCapsAudit.lean
EXIT 0

FILE FinitePivotRateArithmetic.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/FinitePivotRateArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/FinitePivotRateArithmetic.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/FinitePivotRateArithmeticAudit.lean
EXIT 0

FILE FixedAnchorCPCBarriers.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/FixedAnchorCPCBarriers.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/FixedAnchorCPCBarriers.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/FixedAnchorCPCBarriersAudit.lean
EXIT 0

FILE ForcedMinimalStem.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/ForcedMinimalStem.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/ForcedMinimalStem.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/ForcedMinimalStemAudit.lean
EXIT 0

FILE GeneralWindowCoupling.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/GeneralWindowCoupling.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/GeneralWindowCoupling.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/GeneralWindowCouplingAudit.lean
EXIT 0

FILE HeadProbability.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/HeadProbability.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/HeadProbability.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/HeadProbabilityAudit.lean
EXIT 0

FILE HingeNearTie.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/HingeNearTie.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/HingeNearTie.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/HingeNearTieAudit.lean
EXIT 0

FILE JointRankWindowMLR.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/JointRankWindowMLR.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/JointRankWindowMLR.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/JointRankWindowMLRAudit.lean
EXIT 0

FILE MajorityRunsFixture.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/MajorityRunsFixture.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MajorityRunsFixture.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/MajorityRunsFixtureAudit.lean
EXIT 0

FILE MajorityStructuralPruning.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/MajorityStructuralPruning.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MajorityStructuralPruning.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/MajorityStructuralPruningAudit.lean
EXIT 0

FILE MinimalFacetOdds.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/MinimalFacetOdds.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MinimalFacetOdds.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/MinimalFacetOddsAudit.lean
EXIT 0

FILE MixedSpectralThresholds.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/MixedSpectralThresholds.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MixedSpectralThresholds.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/MixedSpectralThresholdsAudit.lean
EXIT 0

FILE NearTieMinima.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/NearTieMinima.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/NearTieMinima.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/NearTieMinimaAudit.lean
EXIT 0

FILE OrdinalCPC.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/OrdinalCPC.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/OrdinalCPC.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/OrdinalCPCAudit.lean
EXIT 0

FILE OrientedHeadCutoffArithmetic.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/OrientedHeadCutoffArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/OrientedHeadCutoffArithmetic.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/OrientedHeadCutoffArithmeticAudit.lean
EXIT 0

FILE PrimeAdjacencyFixture.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/PrimeAdjacencyFixture.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/PrimeAdjacencyFixture.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/PrimeAdjacencyFixtureAudit.lean
EXIT 0

FILE QuantileCapGap.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/QuantileCapGap.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/QuantileCapGap.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/QuantileCapGapAudit.lean
EXIT 0

FILE RankTailBarrier.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/RankTailBarrier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/RankTailBarrier.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/RankTailBarrierAudit.lean
EXIT 0

FILE RankTiltedOddsArithmetic.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/RankTiltedOddsArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/RankTiltedOddsArithmetic.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/RankTiltedOddsArithmeticAudit.lean
EXIT 0

FILE RankWindowMLR.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/RankWindowMLR.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/RankWindowMLR.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/RankWindowMLRAudit.lean
EXIT 0

FILE RegenerationInequality.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/RegenerationInequality.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/RegenerationInequality.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/RegenerationInequalityAudit.lean
EXIT 0

FILE ReleaseWordCoupling.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/ReleaseWordCoupling.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/ReleaseWordCoupling.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/ReleaseWordCouplingAudit.lean
EXIT 0

FILE SeparatorFrontier.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/SeparatorFrontier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/SeparatorFrontier.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/SeparatorFrontierAudit.lean
EXIT 0

FILE SharpBlockOddsArithmetic.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/SharpBlockOddsArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/SharpBlockOddsArithmetic.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/SharpBlockOddsArithmeticAudit.lean
EXIT 0

FILE SharperNearTieMinima.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/SharperNearTieMinima.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/SharperNearTieMinima.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/SharperNearTieMinimaAudit.lean
EXIT 0

FILE ShiftedWindowLogConcavity.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/ShiftedWindowLogConcavity.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/ShiftedWindowLogConcavity.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/ShiftedWindowLogConcavityAudit.lean
EXIT 0

FILE SternPoset.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/SternPoset.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/SternPoset.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/SternPosetAudit.lean
EXIT 0

FILE TailExchange.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/TailExchange.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/TailExchange.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/TailExchangeAudit.lean
EXIT 0

FILE ThinPosetNonTP2.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/ThinPosetNonTP2.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/ThinPosetNonTP2.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/ThinPosetNonTP2Audit.lean
EXIT 0

FILE TwoMinimumCutoffArithmetic.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/TwoMinimumCutoffArithmetic.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/TwoMinimumCutoffArithmetic.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/TwoMinimumCutoffArithmeticAudit.lean
EXIT 0

FILE TwoMinimumCutoffFinite.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/TwoMinimumCutoffFinite.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/TwoMinimumCutoffFinite.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/TwoMinimumCutoffFiniteAudit.lean
EXIT 0

FILE TwoSidedFrontier.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/TwoSidedFrontier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/TwoSidedFrontier.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/TwoSidedFrontierAudit.lean
EXIT 0

FILE VariableCutoffBarrier.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/VariableCutoffBarrier.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/VariableCutoffBarrier.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/VariableCutoffBarrierAudit.lean
EXIT 0

FILE VarianceFacetOdds.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/VarianceFacetOdds.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/VarianceFacetOdds.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/VarianceFacetOddsAudit.lean
EXIT 0

FILE WeightedClosure.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/WeightedClosure.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/WeightedClosure.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/WeightedClosureAudit.lean
EXIT 0

FILE WindowDeletionBarriers.lean
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --root=/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance -o /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/lean/.lake/verify-262/lib/lean/WindowDeletionBarriers.olean /home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/WindowDeletionBarriers.lean
EXIT 0
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-262-build/audit/WindowDeletionBarriersAudit.lean
EXIT 0

```

## Full warning contexts

### DeletedPrefixRates.lean

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DeletedPrefixRates.lean:33:18: warning: Variable name `hh` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hh

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DeletedPrefixRates.lean:33:31: warning: Variable name `hh'` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hh'

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'DeletedPrefixRates.lower_excess' depends on axioms: [propext, Quot.sound]
'DeletedPrefixRates.upper_excess' depends on axioms: [propext, Quot.sound]
'DeletedPrefixRates.split_marginals' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeletedPrefixRates.scaled_hazard_implies_ratio' depends on axioms: [propext, Quot.sound]
'DeletedPrefixRates.fixed_horizon_barrier' does not depend on any axioms
```

### DetachedAnchorCPC.lean

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DetachedAnchorCPC.lean:6:48: warning: This simp argument is unused:
  Nat.mul_left_comm

Hint: Omit it from the simp argument list.
  [apply] simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_assoc]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/DetachedAnchorCPC.lean:6:67: warning: This simp argument is unused:
  Nat.mul_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'DetachedAnchorCPC.binomial_ratio_decreasing' depends on axioms: [propext, Quot.sound]
'DetachedAnchorCPC.hadamard_reverse_tp2' depends on axioms: [propext]
'DetachedAnchorCPC.row_column_scale' depends on axioms: [propext]
'DetachedAnchorCPC.two_summand_cross' depends on axioms: [propext, Quot.sound]
```

### GeneralWindowCoupling.lean

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/GeneralWindowCoupling.lean:13:39: warning: Variable name `h` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _h

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'GeneralWindowCoupling.contract_expand' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.expand_contract' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.expand_monotone' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.expand_outside' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.release_deadline_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeneralWindowCoupling.hole_capacity' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.shifted_window_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### JointRankWindowMLR.lean

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/JointRankWindowMLR.lean:18:33: warning: Variable name `ra` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _ra

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'JointRankWindowMLR.no_collision' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.mixed_release_deadline_nonempty' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.opposite_exclusive_impossible' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.endpoint_nonempty_right' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.endpoint_nonempty_left' depends on axioms: [propext, Quot.sound]
```

### MajorityStructuralPruning.lean

```text
'MajorityStructural.blocker_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.no_blocker_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MajorityStructuralPruning.lean:30:5: warning: Variable name `hij` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hij

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'MajorityStructural.swap_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.swap_rank_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.one_pred_blocker_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.one_succ_blocker_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.swap_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.strict_counterexample_blocker_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.predecessor_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.successor_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.no_blocker_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.forward_reverse_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### MinimalFacetOdds.lean

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MinimalFacetOdds.lean:305:27: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MinimalFacetOdds.lean:553:4: warning: Variable name `k` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _k

Note: This linter can be disabled with `set_option linter.unusedVariables false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/MinimalFacetOdds.lean:554:4: warning: Variable name `k` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _k

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'MinimalFacet.wedge_odds' depends on axioms: [propext, Quot.sound]
'MinimalFacet.better_first' depends on axioms: [propext, Quot.sound]
'MinimalFacet.same_first' depends on axioms: [propext, Quot.sound]
'MinimalFacet.swap_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.positive_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.positive_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.positive_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.posPair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negPair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.inj_list_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.positive_cardinality' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_cardinality' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.grid_upper' depends on axioms: [propext, Quot.sound]
'MinimalFacet.grid_product_lower' depends on axioms: [propext, Quot.sound]
'MinimalFacet.grid_area_lower' depends on axioms: [propext, Quot.sound]
'MinimalFacet.triangle_area' depends on axioms: [propext, Quot.sound]
'MinimalFacet.leading_coefficient' depends on axioms: [propext, Quot.sound]
'MinimalFacet.shifted_box' depends on axioms: [propext, Quot.sound]
'MinimalFacet.deletion_boundary_fixture' does not depend on any axioms
'MinimalFacet.exact_half_deletion_fixture' does not depend on any axioms
```

### OrdinalCPC.lean

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/OrdinalCPC.lean:27:16: warning: This simp argument is unused:
  Nat.mul_assoc

Hint: Omit it from the simp argument list.
  [apply] simp [u, v, w, z, Nat.mul_left_comm, Nat.mul_comm]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'OrdinalCPC.compose' depends on axioms: [propext, Quot.sound]
'OrdinalCPC.barrier_cpc' does not depend on any axioms
'OrdinalCPC.barrier_lc' does not depend on any axioms
'OrdinalCPC.barrier_after_shuffle' does not depend on any axioms
'OrdinalCPC.family_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrdinalCPC.family_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### QuantileCapGap.lean

```text
'QuantileCapGap.pointwise_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.covariance_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.polynomial_rhs_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.final_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/QuantileCapGap.lean:140:47: warning: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/QuantileCapGap.lean:140:43: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/QuantileCapGap.lean:140:47: warning: Unused tactic linter: `ring` does nothing.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'QuantileCapGap.exp_secant_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.second_kernel_ratio_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.log_115_over32' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.log_product_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### TailExchange.lean

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/TailExchange.lean:8:52: warning: Variable name `hp` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hp

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'TailExchange.exchange_bound' does not depend on any axioms
'TailExchange.exchange_cap' depends on axioms: [propext, Quot.sound]
'TailExchange.scaled_negative' depends on axioms: [propext, Quot.sound]
'TailExchange.children_bound' depends on axioms: [propext, Quot.sound]
```


## Full independent axiom-inspection output

```text
### AffineWordRegularity.lean
'AffineWord.actual_flags' depends on axioms: [propext]
'AffineWord.genuine_noncommuting' does not depend on any axioms
'AffineWord.backward_cut' depends on axioms: [propext, Quot.sound]
'AffineWord.odd_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]

### AutonomousChainArithmetic.lean
'MathProofs.Research.AutonomousChain.aggregate_tail_cutoff' depends on axioms: [propext, Quot.sound]
'MathProofs.Research.AutonomousChain.next_atom_below_third' does not depend on any axioms
'MathProofs.Research.AutonomousChain.contraction_changes_witness' does not depend on any axioms

### CapDeficit.lean
'CapDeficit.residualCount' depends on axioms: [propext, Quot.sound]
'CapDeficit.deficitCross' depends on axioms: [propext, Quot.sound]

### CommutingWordClock.lean
'CommutingWordClock.commutingLetterModes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommutingWordClock.bilinearTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommutingWordClock.cutClockDrop' depends on axioms: [propext, Quot.sound]
'CommutingWordClock.anchorBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommutingWordClock.leadingTie' depends on axioms: [propext]

### ConditionalFrontier.lean
'conditional_two_competitors' depends on axioms: [propext, Classical.choice, Quot.sound]
'conditional_one_competitor' depends on axioms: [propext, Quot.sound]

### ConditionalPrefixPaths.lean
'ConditionalPrefixPaths.endpoint_factors_cancel' depends on axioms: [propext, Quot.sound]
'ConditionalPrefixPaths.residual_masses' depends on axioms: [propext, Quot.sound]
'ConditionalPrefixPaths.greedy_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'ConditionalPrefixPaths.exact_hit_counts' depends on axioms: [propext]
'ConditionalPrefixPaths.exact_hit_failure' depends on axioms: [propext]

### ConvexMarkedRankCoupling.lean
'ConvexMarkedRankCoupling.reinsert_one' depends on axioms: [propext, Quot.sound]
'ConvexMarkedRankCoupling.reinsert_many' depends on axioms: [propext, Quot.sound]
'ConvexMarkedRankCoupling.relative_rank' depends on axioms: [propext, Quot.sound]

### CriticalEndpointContraction.lean
'CriticalEndpointContraction.overlap_bound' depends on axioms: [propext]
'CriticalEndpointContraction.overlap_strict_left' depends on axioms: [propext, Quot.sound]
'CriticalEndpointContraction.exterior_swap_bound' depends on axioms: [propext, Quot.sound]
'CriticalEndpointContraction.exterior_swap_strict' depends on axioms: [propext, Quot.sound]
'CriticalEndpointContraction.marked_counts' does not depend on any axioms
'CriticalEndpointContraction.wrong_midpoint' does not depend on any axioms

### DeletedPrefixRates.lean
'DeletedPrefixRates.lower_excess' depends on axioms: [propext, Quot.sound]
'DeletedPrefixRates.upper_excess' depends on axioms: [propext, Quot.sound]
'DeletedPrefixRates.split_marginals' depends on axioms: [propext, Classical.choice, Quot.sound]
'DeletedPrefixRates.scaled_hazard_implies_ratio' depends on axioms: [propext, Quot.sound]
'DeletedPrefixRates.fixed_horizon_barrier' does not depend on any axioms

### DeletionSlotTransfer.lean
'centered_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
'slot_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'list_cauchy' depends on axioms: [propext, Classical.choice, Quot.sound]
'squared_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'transfer_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
'threshold_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'threshold_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'deficit_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'surplus_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'quantile_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]

### DetachedAnchorCPC.lean
'DetachedAnchorCPC.binomial_ratio_decreasing' depends on axioms: [propext, Quot.sound]
'DetachedAnchorCPC.hadamard_reverse_tp2' depends on axioms: [propext]
'DetachedAnchorCPC.row_column_scale' depends on axioms: [propext]
'DetachedAnchorCPC.two_summand_cross' depends on axioms: [propext, Quot.sound]

### DirectedBlockerFixture.lean
'MathProofs.Research.DirectedBlockers.dominated_jump_impossible' depends on axioms: [propext, Quot.sound]
'MathProofs.Research.DirectedBlockers.finite_deficit_certificate' depends on axioms: [propext]

### DisconnectedSeparator.lean
'DisconnectedSeparator.bounded_range' does not depend on any axioms
'DisconnectedSeparator.large_range' does not depend on any axioms
'DisconnectedSeparator.ratio_bound' does not depend on any axioms
'DisconnectedSeparator.lower_slots' does not depend on any axioms
'DisconnectedSeparator.small_x_exclusion' does not depend on any axioms
'DisconnectedSeparator.lower_middle' does not depend on any axioms
'DisconnectedSeparator.five_margin_fixture' does not depend on any axioms

### EarlyRelease.lean
'EarlyRelease.separator_R' does not depend on any axioms
'EarlyRelease.release_cut' does not depend on any axioms
'EarlyRelease.relaxed_shepp' does not depend on any axioms
'EarlyRelease.relaxed_margins' does not depend on any axioms
'EarlyRelease.relaxed_head_bounds' does not depend on any axioms

### ExactFibonacciSigns.lean
'exact_core_totals' depends on axioms: [propext]
'exact_core_pair' depends on axioms: [propext]
'step_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'unit_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'core_count_defect' depends on axioms: [propext, Classical.choice, Quot.sound]

### FibonacciCaps.lean
'FibonacciCaps.interiorLeft' depends on axioms: [propext, Quot.sound]
'FibonacciCaps.fibStepRange' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciCaps.bulkOddsThird' depends on axioms: [propext, Quot.sound]

### FinitePivotRateArithmetic.lean
'FinitePivotRate.first_sum' depends on axioms: [propext, Quot.sound]
'FinitePivotRate.second_sum' depends on axioms: [propext, Quot.sound]
'FinitePivotRate.third_sum' depends on axioms: [propext, Quot.sound]
'FinitePivotRate.amgm_nat' depends on axioms: [propext, Quot.sound]
'FinitePivotRate.square_rate' depends on axioms: [propext, Quot.sound]

### FixedAnchorCPCBarriers.lean
'FixedAnchorCPCBarriers.tail_fixed_anchor_counts' does not depend on any axioms
'FixedAnchorCPCBarriers.translated_pair_prefix_counts' does not depend on any axioms
'FixedAnchorCPCBarriers.fixed_earlier_swap_counts' does not depend on any axioms
'FixedAnchorCPCBarriers.left_probability_reverses' depends on axioms: [propext]
'FixedAnchorCPCBarriers.fixed_rank_endpoint_counts' does not depend on any axioms

### ForcedMinimalStem.lean
'ForcedMinimalStem.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'ForcedMinimalStem.cannot_exhaust' depends on axioms: [propext, Quot.sound]
'ForcedMinimalStem.chain_fixture' does not depend on any axioms

### GeneralWindowCoupling.lean
'GeneralWindowCoupling.contract_expand' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.expand_contract' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.expand_monotone' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.expand_outside' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.release_deadline_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'GeneralWindowCoupling.hole_capacity' depends on axioms: [propext, Quot.sound]
'GeneralWindowCoupling.shifted_window_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]

### HeadProbability.lean
'head_breakpoint' does not depend on any axioms
'head_final_bound' does not depend on any axioms
'separator_cubic_sign' does not depend on any axioms

### HingeNearTie.lean
'HingeNearTie.sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'HingeNearTie.hinge_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'HingeNearTie.hinge_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'HingeNearTie.exp_taylor_bound' does not depend on any axioms
'HingeNearTie.z_bound' does not depend on any axioms
'HingeNearTie.m_value' does not depend on any axioms
'HingeNearTie.cov_bound' does not depend on any axioms
'HingeNearTie.final_bound' does not depend on any axioms

### JointRankWindowMLR.lean
'JointRankWindowMLR.no_collision' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.mixed_release_deadline_nonempty' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.opposite_exclusive_impossible' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.endpoint_nonempty_right' depends on axioms: [propext, Quot.sound]
'JointRankWindowMLR.endpoint_nonempty_left' depends on axioms: [propext, Quot.sound]

### MajorityRunsFixture.lean
'MathProofs.Research.MajorityRuns.dominated_jump_impossible' depends on axioms: [propext, Quot.sound]
'MathProofs.Research.MajorityRuns.exact_fixture' depends on axioms: [propext]

### MajorityStructuralPruning.lean
'MajorityStructural.blocker_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.no_blocker_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.swap_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.swap_rank_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.one_pred_blocker_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.one_succ_blocker_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.swap_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.strict_counterexample_blocker_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.predecessor_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.successor_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.no_blocker_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MajorityStructural.forward_reverse_partition' depends on axioms: [propext, Classical.choice, Quot.sound]

### MinimalFacetOdds.lean
'MinimalFacet.wedge_odds' depends on axioms: [propext, Quot.sound]
'MinimalFacet.better_first' depends on axioms: [propext, Quot.sound]
'MinimalFacet.same_first' depends on axioms: [propext, Quot.sound]
'MinimalFacet.edge_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.connected_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_lo' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_hi' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.highFlag_const' does not depend on any axioms
'MinimalFacet.lowFlag_const' does not depend on any axioms
'MinimalFacet.positive_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.highFlag_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.lowFlag_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.positive_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.swap_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.posPair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negPair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.positive_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.inj_list_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.mem_cart' depends on axioms: [propext, Quot.sound]
'MinimalFacet.length_cart' depends on axioms: [propext, Quot.sound]
'MinimalFacet.nodup_cart' depends on axioms: [propext, Quot.sound]
'MinimalFacet.positive_cardinality' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.negative_cardinality' depends on axioms: [propext, Classical.choice, Quot.sound]
'MinimalFacet.sum_mono' depends on axioms: [propext, Quot.sound]
'MinimalFacet.sum_add' depends on axioms: [propext, Quot.sound]
'MinimalFacet.sum_mul' depends on axioms: [propext]
'MinimalFacet.sum_mul_right' depends on axioms: [propext, Quot.sound]
'MinimalFacet.sum_exchange' depends on axioms: [propext, Quot.sound]
'MinimalFacet.sum_rectangle' depends on axioms: [propext, Quot.sound]
'MinimalFacet.grid_upper' depends on axioms: [propext, Quot.sound]
'MinimalFacet.grid_product_lower' depends on axioms: [propext, Quot.sound]
'MinimalFacet.grid_area_lower' depends on axioms: [propext, Quot.sound]
'MinimalFacet.triangle_area' depends on axioms: [propext, Quot.sound]
'MinimalFacet.leading_coefficient' depends on axioms: [propext, Quot.sound]
'MinimalFacet.shifted_box' depends on axioms: [propext, Quot.sound]
'MinimalFacet.deletion_boundary_fixture' does not depend on any axioms
'MinimalFacet.exact_half_deletion_fixture' does not depend on any axioms

### MixedSpectralThresholds.lean
'MixedSpectralBalance.grid_ports' depends on axioms: [propext]
'MixedSpectralBalance.shared_defect' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedSpectralBalance.commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedSpectralBalance.centered_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedSpectralBalance.primitive_trace_numerator' does not depend on any axioms

### NearTieMinima.lean
'NearTieMinima.low_lower' depends on axioms: [propext, Quot.sound]
'NearTieMinima.near_tie_low' depends on axioms: [propext, Classical.choice, Quot.sound]
'NearTieMinima.normalized_high' depends on axioms: [propext, Quot.sound]
'NearTieMinima.near_tie_high' depends on axioms: [propext, Quot.sound]
'NearTieMinima.near_tie' depends on axioms: [propext, Classical.choice, Quot.sound]

### OrdinalCPC.lean
'OrdinalCPC.opposed_products' depends on axioms: [propext, Quot.sound]
'OrdinalCPC.one_eq' depends on axioms: [propext]
'OrdinalCPC.pair_le' depends on axioms: [propext, Quot.sound]
'OrdinalCPC.cross_head' depends on axioms: [propext, Quot.sound]
'OrdinalCPC.compose' depends on axioms: [propext, Quot.sound]
'OrdinalCPC.barrier_cpc' does not depend on any axioms
'OrdinalCPC.barrier_lc' does not depend on any axioms
'OrdinalCPC.barrier_after_shuffle' does not depend on any axioms
'OrdinalCPC.family_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'OrdinalCPC.family_failure' depends on axioms: [propext, Classical.choice, Quot.sound]

### OrientedHeadCutoffArithmetic.lean
'OrientedHeadCutoff.cutoffFourFifteenths' depends on axioms: [propext, Quot.sound]
'OrientedHeadCutoff.combine_oriented' depends on axioms: [propext, Quot.sound]

### PrimeAdjacencyFixture.lean
'MathProofs.Research.PrimeAdjacencyFixture.exact_fixture' depends on axioms: [propext]

### QuantileCapGap.lean
'QuantileCapGap.pointwise_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.covariance_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.entropy_lower_at747' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.exp_series_upper_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.sqrt_035_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.polynomial_rhs_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.final_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.final_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.false_plain_covariance' does not depend on any axioms
'QuantileCapGap.false_normalized_c_covariance' does not depend on any axioms
'QuantileCapGap.false_reference_covariance' does not depend on any axioms
'QuantileCapGap.exp_secant_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.second_kernel_ratio_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.log_115_over32' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuantileCapGap.log_product_mono' depends on axioms: [propext, Classical.choice, Quot.sound]

### RankTailBarrier.lean
'RankTailBarrier.forward_coefficients' does not depend on any axioms
'RankTailBarrier.reverse_coefficients' does not depend on any axioms
'RankTailBarrier.discrete_failure' does not depend on any axioms
'RankTailBarrier.first_hit_support' does not depend on any axioms
'RankTailBarrier.homogeneous_quadratic_nonneg' depends on axioms: [propext, Quot.sound]

### RankTiltedOddsArithmetic.lean
'TiltedOdds.pair_factor' depends on axioms: [propext, Quot.sound]
'TiltedOdds.pair_cov' depends on axioms: [propext, Quot.sound]
'TiltedOdds.cross_sum' depends on axioms: [propext, Quot.sound]
'TiltedOdds.finite_chebyshev' depends on axioms: [propext, Quot.sound]
'TiltedOdds.cutoff257' depends on axioms: [propext, Quot.sound]

### RankWindowMLR.lean
'RankWindowMLR.adjacent_cross' depends on axioms: [propext]
'RankWindowMLR.cross_compose' depends on axioms: [propext]
'RankWindowMLR.right_bad_pinned' depends on axioms: [propext, Quot.sound]
'RankWindowMLR.left_bad_pinned' depends on axioms: [propext, Quot.sound]
'RankWindowMLR.marker_cut_shift' depends on axioms: [propext, Classical.choice, Quot.sound]

### RegenerationInequality.lean
'regeneration_product_bound' depends on axioms: [propext, Quot.sound]
'two_sided_regeneration_product_bound' depends on axioms: [propext, Quot.sound]

### ReleaseWordCoupling.lean
'ReleaseWordCoupling.base_insert' does not depend on any axioms
'ReleaseWordCoupling.retained_insert' does not depend on any axioms
'ReleaseWordCoupling.extra_insert' does not depend on any axioms
'ReleaseWordCoupling.extra_extra_lower_alone' does not depend on any axioms
'ReleaseWordCoupling.extra_extra_upper_alone' does not depend on any axioms
'ReleaseWordCoupling.shifted_release_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReleaseWordCoupling.shifted_release_earlier' does not depend on any axioms
'ReleaseWordCoupling.shifted_deadline_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReleaseWordCoupling.reinsert_marked' depends on axioms: [propext, Quot.sound]

### SeparatorFrontier.lean
'separator_quarter_fails' depends on axioms: [propext]
'upper_winner_need_not_first_third' depends on axioms: [propext]
'separator_at_most_three' depends on axioms: [propext, Quot.sound]
'three_requires_large_tail' depends on axioms: [propext, Quot.sound]

### SharpBlockOddsArithmetic.lean
'SharpBlock.exchange_denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
'SharpBlock.centered_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'SharpBlock.ratio_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'SharpBlock.one_step_ratio_decreases' depends on axioms: [propext, Classical.choice, Quot.sound]
'SharpBlock.minimal_factor_two_fixture' does not depend on any axioms

### SharperNearTieMinima.lean
'Sharper.cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharper.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharper.nearTie' depends on axioms: [propext, Classical.choice, Quot.sound]

### ShiftedWindowLogConcavity.lean
'ShiftedWindowLogConcavity.min_midpoint' depends on axioms: [propext, Quot.sound]
'ShiftedWindowLogConcavity.max_midpoint' depends on axioms: [propext, Quot.sound]
'ShiftedWindowLogConcavity.intersection_midpoint' depends on axioms: [propext, Quot.sound]
'ShiftedWindowLogConcavity.overlap_ratio_logconcave' depends on axioms: [propext]

### SternPoset.lean
'SternPoset.exact_flags' depends on axioms: [propext]
'SternPoset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.ray_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.adjacent_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.cross_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.cross_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.exact_critical_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.no_state_collision' depends on axioms: [propext, Quot.sound]
'SternPoset.row_crossing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.central_algebra' depends on axioms: [propext, Classical.choice, Quot.sound]
'SternPoset.central_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]

### TailExchange.lean
'TailExchange.exchange_bound' does not depend on any axioms
'TailExchange.exchange_cap' depends on axioms: [propext, Quot.sound]
'TailExchange.scaled_negative' depends on axioms: [propext, Quot.sound]
'TailExchange.children_bound' depends on axioms: [propext, Quot.sound]

### ThinPosetNonTP2.lean
'ThinPosetNonTP2.relation_checked' depends on axioms: [propext]
'ThinPosetNonTP2.maximum_incomparability_at_most_four' depends on axioms: [propext]
'ThinPosetNonTP2.ideals_checked' depends on axioms: [propext]
'ThinPosetNonTP2.transfer_counts_checked' depends on axioms: [propext]
'ThinPosetNonTP2.incompatible_betweennesses' does not depend on any axioms

### TwoMinimumCutoffArithmetic.lean
'Slot.shepp_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.shepp_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.histogram_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.conditional_ratio_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.rectangular_association' depends on axioms: [propext, Classical.choice, Quot.sound]
'Slot.decimal_cutoff' depends on axioms: [propext, Quot.sound]

### TwoMinimumCutoffFinite.lean
'SlotCone.quarter_finite_check' depends on axioms: [propext]
'SlotCone.cutoff_certificate' depends on axioms: [propext]

### TwoSidedFrontier.lean
'two_literal_counts' depends on axioms: [propext]
'mixed_literal_counts' depends on axioms: [propext]
'conditional_group_product_fails' depends on axioms: [propext]

### VariableCutoffBarrier.lean
'VariableCutoffBarrier.conditional_counts' does not depend on any axioms
'VariableCutoffBarrier.unconditional_counts' does not depend on any axioms
'VariableCutoffBarrier.conditional_obstruction' does not depend on any axioms
'VariableCutoffBarrier.family_obstruction' does not depend on any axioms

### VarianceFacetOdds.lean
'VarianceFacet.monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.varianceBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.closeM' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.capUpper' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.nearTie' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.rearrange' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.crossSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.weightedChebyshev' depends on axioms: [propext, Classical.choice, Quot.sound]
'VarianceFacet.cloneCriterion' depends on axioms: [propext, Classical.choice, Quot.sound]

### WeightedClosure.lean
'WeightedClosure.arc_nonpositive' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeightedClosure.transfer_sum_nonpositive' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeightedClosure.nonnegative_original' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeightedClosure.inversion_saturation' does not depend on any axioms
'WeightedClosure.saturation_branch' depends on axioms: [propext, Classical.choice, Quot.sound]

### WindowDeletionBarriers.lean
'WindowDeletionBarriers.conditional_counts' does not depend on any axioms
'WindowDeletionBarriers.conditional_middle_CPC_fails' depends on axioms: [propext]
'WindowDeletionBarriers.unconditioned_counts' does not depend on any axioms
'WindowDeletionBarriers.no_unconditional_violation' depends on axioms: [propext]
'WindowDeletionBarriers.late_release_counts' does not depend on any axioms
'WindowDeletionBarriers.nonminimal_counts' does not depend on any axioms
'WindowDeletionBarriers.common_failure' does not depend on any axioms

```

## Four-module clean continuation driver

```python
from pathlib import Path
import concurrent.futures, hashlib, json, os, re, shlex, shutil, subprocess, time
root=Path('/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262')
logs=Path('/tmp/math-verify-262-build')
meta=json.loads((logs/'metadata.json').read_text())
dossier=Path(meta['dossier']); out=Path(meta['output']); lib=out/'lib/lean'; lean=Path(meta['lean'])
decls=json.loads((logs/'declarations.json').read_text())
env=os.environ.copy(); env['LEAN_PATH']=meta['lean_path']
missing={'FixedAnchorCPCBarriers','TwoMinimumCutoffFinite','TwoSidedFrontier','WindowDeletionBarriers'}
initial={r['file']:r for r in json.loads((logs/'results.json').read_text())}
records=[]
# The first attempt's tool transcript explicitly recorded build=0 and axioms=0
# for all 47 completed module pairs. Preserve those observations without rerunning.
for stem in sorted(set(decls)-missing):
    source=dossier/(stem+'.lean')
    assert (lib/(stem+'.olean')).exists()
    txt=(logs/(stem+'.axioms.log')).read_text()
    names=set(re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",txt))
    assert names==set(decls[stem]),stem
    cmd=[str(lean),'--root='+str(dossier),'-o',str(lib/(stem+'.olean')),str(source)]
    acmd=[str(lean),str(logs/'audit'/(stem+'Audit.lean'))]
    r=initial.get(source.name,{'file':source.name,'build_command':shlex.join(cmd),'build_exit':0,'build_seconds':None,'free_bytes':meta['disk_initial']['free'],'theorems':decls[stem],'axiom_command':shlex.join(acmd),'axiom_exit':0})
    r['provenance']='First attempt: tool transcript explicitly reported build=0 axioms=0; completed olean and full axiom log retained.'
    records.append(r)
(logs/'results.json').write_text(json.dumps(records,indent=2)+'\n')

def run(stem):
    source=dossier/(stem+'.lean')
    free=shutil.disk_usage(out).free
    if free<110_000_000_000: raise RuntimeError('Disk floor approached: '+str(free))
    removed=[]
    for ext in ('.olean','.ilean','.olean.server','.olean.private','.ir'):
        target=lib/(stem+ext)
        if target.exists(): target.unlink(); removed.append(str(target))
    cmd=[str(lean),'--root='+str(dossier),'-o',str(lib/(stem+'.olean')),str(source)]
    before=time.monotonic()
    with (logs/(stem+'.build.log')).open('w') as f:
        p=subprocess.run(cmd,env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT)
    result={'file':source.name,'build_command':shlex.join(cmd),'build_exit':p.returncode,'build_seconds':round(time.monotonic()-before,3),'free_bytes':free,'theorems':decls[stem],'removed_artifacts':removed,'provenance':'Resumed fresh build after first attempt interruption; immediate per-module result record.'}
    if p.returncode==0:
        audit=logs/'audit'/(stem+'Audit.lean')
        audit.write_text('import '+stem+'\n'+''.join('#print axioms '+name+'\n' for name in decls[stem]))
        audit_cmd=[str(lean),str(audit)]
        with (logs/(stem+'.axioms.log')).open('w') as f:
            a=subprocess.run(audit_cmd,env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT)
        result['axiom_command']=shlex.join(audit_cmd);result['axiom_exit']=a.returncode
    (logs/(stem+'.result.json')).write_text(json.dumps(result,indent=2)+'\n')
    print(stem+'.lean', 'build='+str(result['build_exit']), 'axioms='+str(result.get('axiom_exit')),flush=True)
    return result
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    for f in concurrent.futures.as_completed([pool.submit(run,stem) for stem in sorted(missing)]):
        records.append(f.result());records.sort(key=lambda row:row['file'])
        (logs/'results.json').write_text(json.dumps(records,indent=2)+'\n')
meta['disk_final']=shutil.disk_usage(out)._asdict()
meta['source_unchanged']=all(hashlib.sha256((root/p).read_bytes()).hexdigest()==sha for p,sha in meta['initial_source_sha256'].items())
meta['first_attempt_driver_exit']=143
meta['first_attempt_confirmed_pairs']=47
meta['resumed_modules']=sorted(missing)
(logs/'metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
for kind in ('axioms','build'):
    with (logs/(kind+'-full.log')).open('w') as f:
        for r in records:
            f.write('### '+r['file']+'\n')
            path=logs/(Path(r['file']).stem+'.'+kind+'.log')
            f.write(path.read_text() if path.exists() else 'NOT RUN: source build failed\n')
            f.write('\n')
print('COMPLETE',len(records),flush=True)
```

## Execution interruption and preserved observations

The first foreground driver was terminated with shell-runner exit 143 (SIGTERM), while four source builds were still running. The external origin of the signal was not established. No Lean diagnostic indicated a failed theorem. The four interrupted files were FixedAnchorCPCBarriers.lean, TwoMinimumCutoffFinite.lean, TwoSidedFrontier.lean, and WindowDeletionBarriers.lean. The other 47 source/audit pairs explicitly printed successful exits in the tool transcript; their fresh outputs and complete axiom logs were retained. The original ordered collector had persisted only its first 17 records. For the other 30 completed pairs, successful exit records were reconstructed from the observed terminal lines copied verbatim below; unavailable per-file timings and free-space samples are omitted.

The full first attempt was preserved in /tmp/math-verify-262-build-attempt1. An attempted nohup/setsid launch did not survive the tool boundary and never entered the driver (empty log and unchanged metadata). No complete second sweep occurred. Only the four interrupted modules were retried, after deleting any partial outputs for those four modules, in detached tmux window @28 of the preexisting math-verify-262 session. The original session and active window were left intact. The completed retry driver shell exit is 0. All 51 successful source compilations and all 51 successful independent axiom inspections are represented above. No Lean source was changed between attempts.

Verbatim successful lines observed from the first attempt (copied from the tool transcript):

```text
AutonomousChainArithmetic.lean build=0 axioms=0
CommutingWordClock.lean build=0 axioms=0
CapDeficit.lean build=0 axioms=0
ConditionalFrontier.lean build=0 axioms=0
AffineWordRegularity.lean build=0 axioms=0
CriticalEndpointContraction.lean build=0 axioms=0
ConvexMarkedRankCoupling.lean build=0 axioms=0
DeletionSlotTransfer.lean build=0 axioms=0
ConditionalPrefixPaths.lean build=0 axioms=0
DetachedAnchorCPC.lean build=0 axioms=0
DeletedPrefixRates.lean build=0 axioms=0
DirectedBlockerFixture.lean build=0 axioms=0
EarlyRelease.lean build=0 axioms=0
FibonacciCaps.lean build=0 axioms=0
ExactFibonacciSigns.lean build=0 axioms=0
FinitePivotRateArithmetic.lean build=0 axioms=0
DisconnectedSeparator.lean build=0 axioms=0
ForcedMinimalStem.lean build=0 axioms=0
HeadProbability.lean build=0 axioms=0
HingeNearTie.lean build=0 axioms=0
MajorityRunsFixture.lean build=0 axioms=0
JointRankWindowMLR.lean build=0 axioms=0
GeneralWindowCoupling.lean build=0 axioms=0
MixedSpectralThresholds.lean build=0 axioms=0
NearTieMinima.lean build=0 axioms=0
OrdinalCPC.lean build=0 axioms=0
OrientedHeadCutoffArithmetic.lean build=0 axioms=0
MinimalFacetOdds.lean build=0 axioms=0
PrimeAdjacencyFixture.lean build=0 axioms=0
MajorityStructuralPruning.lean build=0 axioms=0
RankTiltedOddsArithmetic.lean build=0 axioms=0
RankTailBarrier.lean build=0 axioms=0
RegenerationInequality.lean build=0 axioms=0
RankWindowMLR.lean build=0 axioms=0
ReleaseWordCoupling.lean build=0 axioms=0
SharpBlockOddsArithmetic.lean build=0 axioms=0
SharperNearTieMinima.lean build=0 axioms=0
QuantileCapGap.lean build=0 axioms=0
ShiftedWindowLogConcavity.lean build=0 axioms=0
SternPoset.lean build=0 axioms=0
TailExchange.lean build=0 axioms=0
TwoMinimumCutoffArithmetic.lean build=0 axioms=0
SeparatorFrontier.lean build=0 axioms=0
ThinPosetNonTP2.lean build=0 axioms=0
VariableCutoffBarrier.lean build=0 axioms=0
VarianceFacetOdds.lean build=0 axioms=0
WeightedClosure.lean build=0 axioms=0
```

Continuation terminal output:

```text
WindowDeletionBarriers.lean build=0 axioms=0
FixedAnchorCPCBarriers.lean build=0 axioms=0
TwoSidedFrontier.lean build=0 axioms=0
TwoMinimumCutoffFinite.lean build=0 axioms=0
COMPLETE 51
```


## Paper PDF, rendering, and final artifact verification

- Source: `research/reports/autonomous-chain-balance/paper.tex`.
- PDF: `research/reports/autonomous-chain-balance/paper.pdf`.
- Absolute PDF: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-262/research/reports/autonomous-chain-balance/paper.pdf`.
- Title: **One-third balance from a long autonomous chain — Written proof and the scope of its Lean arithmetic companion**.
- Author line: **Derek Blair**.
- Pages: **5**, US Letter, PDF 1.5.
- File size: **73374 bytes**.
- SHA-256: `1ebed817d606d443f1ac39b0430c84cf69fc19107b1983a6c75be1da3498399e`.

The inherited paper at the checked-out head concerned PR #325's structural-pruning core. It was replaced at the brief's requested filenames with a paper about PR #262's headline. The earlier versions remain in Git history; the historical `VERIFY-325.md` describes those earlier bytes, not this new paper. The new abstract and theorem retain `r>0`, make no end-to-end Lean claim, give the faithful tail/atom proof outline and exact arithmetic statements, and report this run's build and axiom results. References are the two versioned local source documents, not an unverified external bibliography.

The declared `~/.local/bin/tectonic` symlink points to a missing bundled location. The existing runtime binary below was found and its `--version` command returned `Tectonic 0.17.0` (exit 0). No installation, bundle download, or system change was needed; compilation used only cached resources.

All following commands were run from the worktree root. Final compile and output checks each exited **0**:

```sh
mkdir -p /tmp/math-verify-262-pdf/final /tmp/math-verify-262-pdf/render
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-262-pdf/final research/reports/autonomous-chain-balance/paper.tex > /tmp/math-verify-262-pdf/final-build.log 2>&1
cp /tmp/math-verify-262-pdf/final/paper.pdf research/reports/autonomous-chain-balance/paper.pdf
pdftotext -layout research/reports/autonomous-chain-balance/paper.pdf /tmp/math-verify-262-pdf/paper.txt
pdftoppm -scale-to 1400 -png research/reports/autonomous-chain-balance/paper.pdf /tmp/math-verify-262-pdf/render/page
pdfinfo research/reports/autonomous-chain-balance/paper.pdf > /tmp/math-verify-262-pdf/pdfinfo.txt
sha256sum research/reports/autonomous-chain-balance/paper.pdf
git diff --check
git diff --exit-code HEAD -- 'research/reports/autonomous-chain-balance/*.lean'
git diff --cached --quiet
```

All five final PNG pages were visually inspected: the title, equations, theorem statements, Lean transcription, verification section, references, and page numbers render legibly without clipping, missing symbols, overlap, or blank pages. Text extraction also succeeded, and no result placeholders remain. The final TeX log has no overfull/underfull box or unresolved-reference warning. The older bundled Fontconfig emitted configuration-schema warnings about the system font configuration; these did not prevent compilation or correct rendering.

Draft compilation history is disclosed separately from the final successful result. The first draft command below exited **1** on an unescaped closing brace in the displayed maximum (then line 234). Correcting that TeX delimiter allowed the identical command to exit **0** on the second draft; its bibliography spacing warnings were then removed with ragged-right bibliography formatting. After inserting the measured Lean results, the final command above exited **0**.

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-262-pdf/draft research/reports/autonomous-chain-balance/paper.tex > /tmp/math-verify-262-pdf/draft-build.log 2>&1
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-262-pdf/draft research/reports/autonomous-chain-balance/paper.tex > /tmp/math-verify-262-pdf/draft-build-2.log 2>&1
```

Final `pdfinfo` output:

```text
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 17:13:11 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           5
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       73374 bytes
Optimized:       no
PDF version:     1.5
```

## Files changed and final disposition

Exactly these task deliverables are left uncommitted:

1. Modified `research/reports/autonomous-chain-balance/paper.tex`.
2. Modified `research/reports/autonomous-chain-balance/paper.pdf`.
3. New `research/reports/autonomous-chain-balance/VERIFY-262.md`.

The preexisting untracked `BRIEF.md` and `launch-codex-lane.sh` were left unchanged. Lean sources, replay programs, existing reports, pins, and manifests were not edited. Generated Lean artifacts are confined to the ignored `lean/.lake/verify-262/` lane directory; supporting logs and renderings are under `/tmp`. No lane Lean/compiler-driver process remains active. The preexisting tmux session was retained, including its original window; the additional verification window is idle.

No commits, pushes, branch switches, PR creation/merges/comments, installs, or removals of installed software occurred. The checked-out HEAD remains `c1bdf74badf05e9a9e1ae10f25b59b9b608cd218`. Read-only PR metadata and the changed-file list were obtained through the GitHub connector.

**Final result:** component compilation and standard-axiom checks succeeded; the paper PDF was made and rendered. **Overall verdict remains FAIL at the specified headline bar**, because the autonomous-chain balanced-pair theorem is absent from Lean and its essential probability/poset bridges remain unformalized. No PR review gate was applied.
