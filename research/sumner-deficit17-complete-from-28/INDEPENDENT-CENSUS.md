# Independent finite signed-orbit census through order 28

Scope: exact enumeration of normalized order28 deficit17 classes and preceding cutoffs, not a proof that they embed. No remote changes. This independently reproduces the Dreamer census by a different Python derivation and does not read its JS or use its Prüfer code.

## Raw words and impossible incoming slot configurations

Use d=n−17 and reserve one outgoing singleton at p. The normalized signed p-root word has exactly d inward child branches, nontrivial inward shapes spending b−1 and outward shapes spending b for a rooted oriented b-tree. A singleton inward slot is implicit, so if q nontrivial choices exceed d, that word is invalid; otherwise append exactly d−q incoming singletons. The signed rooted counts are generated from scratch as unordered multisets of signed smaller child types. For exact q counting a direct bivariate ordinary generating product tracks pairs (e,q) for the incoming forest, with binomial multiplicity for repeated signed branches. A separate univariate product counts the remaining outward forest. Its reserve is a designated type, not a labelled leaf, so arbitrary copies of that leaf create no further multiplicity. The uncorrected deficit17 convolution gives 23,724,665,731.

At n28 the forbidden (e,q) weights after multiplication by outward degree are:

```
(12,12)=130
(13,12)=252; (13,13)=42
(14,12)=620; (14,13)=91; (14,14)=15
(15,12)=4126; (15,13)=674; (15,14)=98; (15,15)=16
```

Their sum is 6,064.

## Exact sign ambiguity and higher-overlap search

A normalized finite word has a distinguished p and polarity with d exact incoming arcs and an outgoing leaf. If two different normalized words represent the same unrooted reversal class, either the polarity differs at one vertex or there are two eligible vertices. If such an exact word is in the higher cutoff, the strictly higher witness likewise either has the other sign at the same vertex or lies at another vertex.

For a single vertex eligible both ways, its degree is at least 2d, leaving at most n−1−2d=5 excess vertices off its immediate branch roots. The code builds every signed rooted component of size ≤6 by a fresh canonical multiset grammar, every multiset of their allowed excess, and both signs of the remaining singleton multiplicities. This exhausts every same-root ambiguity and same-root overlap.

For distinct eligible vertices, each has total degree≥d+1. The nonleaf tree degree budget is Σ(degree−1)=n−2; the selected hubs use ≥2d, so at order28 at most four other nonleaves occur and the full induced nonleaf skeleton has order at most six. Internal skeletons are generated **as connected (k−1)-edge subsets** of K_k and separately quotiented by an exact unrooted two-tag code (H marks the two candidate hubs, I the other internal vertices). Every excess degree allocation, internal arc orientation and inward/outward singleton multiplicity is tried on each representative. Quotienting before these choices is valid since a tag-preserving skeleton isomorphism transports all later degrees and signed leaf counts, all of which remain enumerated.

Each aggregate candidate is finally canonicalized by its *set of exact eligible normalized signed rooted words*. Emitting a sign requires an actual opposite singleton at that root; it is not inferred just from aggregate degree. A common rooted word between two such sets proves oriented rooted isomorphism after the selected global flip, hence the unrooted reversal class and full sets are identical. Distinct roots or polarities producing literally identical rooted words create no subtraction. Each higher-overlap class subtracts the size of its exact normalized word set; each other class subtracts one less than the size. This also handles multiple eligible signs in symmetric stars. It derives the exact correction 1,466 higher and 3,538 duplicate words. Strict deficit17 contributes 23,724,654,663.

The lower comparison is derived rather than hard-coded: all k≤14 are beyond their ambiguity ranges at n28, and k15 contributes a (slot,overlap,duplicate) adjustment of (0,1,2). k16 has raw 4,485,531,429 and correction (120,40,98). This independently produces lower cutoff total 5,536,583,808 and hence total **29,261,238,471** at n28. The n29–32 outcomes are all independently regenerated in the same run as regression controls.

Run `python3 signed-orbits.py`. The cold receipt ends INDEPENDENT-DEFICIT17-DOWN-TO-N28-SIGNED-ORBITS-PASS. Unlike the Dreamer JS, this code does not enumerate unsigned one-center shapes and then separately orient them, uses no Prüfer words or predetermined degree-coloured skeleton representation, computes q slot truncation as a full independent two-variable coefficient, and recomputes both lower finite cutoff corrections. It only compares results to the expected published census after its own canonicalization.

## Separate zero-inward logic check

The exact zero-row proof is separate from the census. In the direct arm overflow, replacing branch caps by 23 at b13 and 21 at b12 suffices for (b,i)=(13,1),(13,2),(12,3). **For (14,1), merely replacing U by 25 does not suffice at unchanged split**: 25−14+ceil(1/2)=12>11. This exact geometry must use the generalized last-three lemma instead: b+i=15 forces the entire remaining outward side to be p→r←B14 plus the reserved outward singleton, and initial inbound volume D=11 packable exactly. A nonpure B14 fits its D+b=25 cap by the pinned independently reproduced order14/25 nonpure theorem; the four pure-star exact rooted words are in the actual host53 overflow replay. This is a proof wording correction, with the existing literal roster unchanged.

Other checked logic: grouped baseline misses imply each directed-reachable node has negative mass M≤10, since otherwise a prefix exposing it leaves at most four right vertices including the reserve, and at most one order-three right job that fits before that reserve. For group h≤6 and after removing five p leaves, the grouped transfer condition M+h≤14 is valid using the independently proved core imbalance bound 2r+1 (r counts all other positions including vacancies). The exact host53 scout handles groups admitting M≥9. The literal wrapper really deletes five p-inward singleton labels, recanonicalizes a 28-vertex target with 11 inward hub neighbors, and passes host53 into the solver; matching histograms across larger hosts do not constitute evidence on their own. The wrapper and finite controls themselves are replayed separately by the parent.
