# Order 26, deficit 18 zero-excess: exact left-aware ledger and two large source/trim families

Fix p with eight incoming original leaves, one designated outgoing original leaf,
and all 16 other vertices in outward-attached rooted branches at p. Every tree
with this exact mark qualifies; the weights below are signed rooted literals,
not underlying or oriented isomorphism counts, not full D18, and not Lean.

## Actual width-49 certificates

The preserved drivers port the same-order D17 left-aware signed grammar to
d=8, total nonreserve outward mass16, host49. The previous n27 computation
is not a host theorem premise; this run changes the actual median window,
hub mass and conservation check and recomputes all feedbacks.
At proper branch order≤15 use U_b=2b−2 (U1=1), all noncircular from the
D17 predecessor map. Use uniform U16=31 from the independent actual
order16/31 atlas (SHA f0b5c2ce2d5498405e134eec1f1aa114489c44907ebf29951726dd3f5ab6dc82);
no B16/30 is assumed. The existing oriented path, three-leaf,
and conservative integral Dross–Havet refinements only lower legal
individual proper subtree capacities. The negative aggregate receives at
most 15 vertices because at least one nonhub directed path vertex is
retained. Two explicit lane prefix inequalities are checked, not just
the outgoing inequality. All 1,343 median width-seven patterns and all
smaller ordered patterns in the existing model kernel are checked.

The independently computed Euler transform gives 5,609,297,942 rooted
literals. Both-side direct passes 2,367,792,584. The remaining compresses
exactly into 225,789 profiles; 622,385,260 weight passes grouped widths≤7,
leaving 2,619,120,098 over 1,378 NDJSON rows. There is no inheritance of
the old, unsound right-only exact count. The group script uses exact signed
multisets for the complete directed-arm failures with contexts, and the
independent cap bounds ensure compressed acceptance is conservative.

## Two node-specific structural criteria

A designated outward singleton contributes one torso leaf at p, and a
genuine extra outward singleton in the forest (shape 1+15) contributes
another. The full torso (delete the eight inward p-leaves) has order18.
To restore those leaves, it suffices that the embedded p have ambient
indegree at least 22 in shape 1+15 (three forced torso successors)
and at least 23 in sole16 (two forced torso successors).

### Shape 1+15

Suppose B15 has at least one nonroot original inward leaf and the torso
has a non-p source x whose p-rooted descendant subtree of order s, together
with original inward leaves other than q outside that subtree, totals ≥5. The safe outbound
queue cap is at most 28, so a pivot with indegree between 8 and 20 gives
the immediate disjoint input/output pools. Otherwise let L contain the
vertices with indegree≤7, M score21, and H score≥22.
If a vertex in M has ≤1 successor in L, it has ≥26 successors outside L.
Trim one inward nonroot leaf from B15 and place B14 in that cone. It has
cap26. The surviving parent image has ambient indegree≥21, so the
removed leaf can be restored (p and at most 14 other B images compete).
At most one restoration competes for a p-inleaf; enough p-out positions
remain for the two leaves, and enough p-in positions for eight.

If no medium choice works and L has ell>0, ell≤15. At most
A=7ell−choose(ell,2) arcs enter L from outside. Each M vertex sends at
least two; |M|≤floor(A/2). Some v in L receives at most floor(A/ell) from
outside L. It has ≥34 successors outside L and ≥24 in H (verified for
all ell=1..15). Map x to v. First trim t=max(0,5−s) nonroot original inward B-leaves
outside x's subtree. Then the p-component after removing x has order≤13
and cap24. Embed it first in H successors. If t=0, x has subtree size≥5
and is not a leaf, so the order17 remaining torso has at least two
components and sum of proper caps ≤32. If t>0 the remaining mass is
≤16 and the proper cap sum≤31 even with one component. Other components
fit in unused non-L successors. Restore the trimmed leaves, all of whose
parents are outside x's subtree, hence have ambient indegree≥21 and at
most sixteen competing earlier torso positions. Then restore p-inleaves.

If L is empty, no medium vertex can remain in this fallback, so ambient
minimum indegree≥22. Trim one nonroot original inward B-leaf. Embed the
order17 torso by greedy if all outdegrees≥16; otherwise put a torso
sink on a vertex with outdegree≤15 and pack remaining components
(total order16, sum caps≤31) inside its ≥33 predecessors. Global
ambient indegree≥22 then restores the trimmed leaf, and the full torso
leaves at least eight free predecessors of p.

### Sole16

Same argument with beta31 (direct pivot scores 8..17), M being scores
18..22, H scores≥23, and three rather than one inward B-leaves required.
A good medium has ≥24 non-L successors and uses B13/24 after trimming
three; global indegree≥18 suffices to place the three leaves in succession.
The p-outleaf and eight p-inleaves still fit. If every medium is bad,
each sends ≥3 arcs to L, so the same cardinality estimate leaves ≥28
H successors of v. Choose any one of the three prescribed inward nonroot original leaves
as source x at v, and trim the remaining two. The p-component of the
remaining torso after deleting x has order15 (cap28), and every other
attachment of x's (unique) arc goes into it. Restore the two trimmed
leaves at parents with ambient indegree≥18; no parent was x. The no-L
one-leaf torso trim works as above. No source-size hypothesis is needed.

## Disjoint independent signed projection (all visible profiles)

This stage is only over H7-open roots of shape 1+15 or 16, a total of 1,009
exact profiles. Now admit arbitrary visible positive children in the big
branch. For each visible node, derive its hidden negative forest's mass and
attached leaf count by subtracting all visible positive children. The hidden
degree bucket (0,1,≥2) is restricted by the original projected branch cap.
Whether every directed arm fails uses these displayed data only: in both
directions the checked lane queue sees the hidden negative aggregate, and
no p-first forward directed arm can continue through a negative arc.
This remains true at every descendant negative exit; its internal signs
are unobserved but counted exactly by the negative grammatical completion.

For a signed rooted subtree let I count actual original inward leaves
excluding its root (cap 5). For a nonroot source x let Z_x=s_x−i_x,
where s_x is its descendant subtree order and i_x counts original inward
leaves in that subtree, **including x itself if x is such a leaf**.
A newly inward-attached nontrivial child which internally starts at a
source is a genuine source; its score Z is its order minus its inward-leaf
count. A negatively attached singleton has score 0 after counting itself.
Existing nonroot scores propagate under either attachment polarity.
If global I≥5, some inward leaf supplies source x itself and the B15
condition holds automatically. Otherwise I and all relevant i_x below it
are exact, so testing I+max_x Z_x≥5 exactly verifies the count of outside
available inward leaves plus descendant size. Capping Z at five is
harmless for this threshold. An empty witness set uses Z=0; with I<5
that cannot make an acceptance. Input condition I≥1 comes from the
medium trim, and for sole16 just I≥3 is checked.

Independent Euler transforms recover signed rooted totals at every
order, and each projected H7 exact weight is separately reconstructed.
The multiset count choose(w+k−1,k) applies to each fixed signed type
bucket, including coincident visible child keys; positive visible
children never become sources merely by being attached from above.
The H7-stage new acceptance is 1,640,546,060 (315,930,844 for 1+15
and 1,324,615,216 for sole16). This supersedes the older hidden-only
728,228,386 subtotal; do not add it. H7 now certifies exactly at
least 4,630,723,904 signed rooted literals by these stages, leaving
978,574,038 uncertified. Any later H8 counting must remove its actual
overlap for each profile, not just add independent totals.

## Disjoint sink-queue stage

For q-in-only big branches q is a sink in the torso. Write β_q for the
decreasing-surplus predecessor queue capacity of the signed components
of B−q, using their certified leaf-conditioned proper caps. q-in means
no positive children in the displayed branch root q (not just any
internal sink), so every branch root qualifies automatically when its
copy lies among q's predecessors.

Shape 1+15, β_q≤20: there are ≥6 vertices of ambient indegree ≥22 by
averaging (48·5+21·44<1176). Choose p with at least three successors in
the induced high-score tournament (T6 average 2.5). Among three such
successors take q pointing to at least one of the two others, reserved
as p-outleaves. Thus q has at least 22 original predecessors, at most
two occupied (p and perhaps one reserve). Seat all B−q there. p then
has ≥8 incoming seats free, since its three known torso successors
are q and both reserves and ambient indegree≥22.

Sole16, β_q≤25: if ≥4 vertices have ambient indegree≥26, choose a
transitive triple p→q→z with p→z among them. (In any four-tournament,
a vertex with two successors exists.) q's predecessor pool loses only
p, so retains ≥25, and p has ample indegree to restore eight.

In the remaining case at most three vertices exceed 25. Let m be
the ambient maximum indegree. For m≤25, the entire zero-side family
has a simple direct degree-peeling proof below. Otherwise let b
count vertices of ambient indegree≥23. Averaging gives
1176≤22·49+3b+3(m−25) so b≥58−m. A maximum-score q has ≥9 predecessors
P of indegree≥23, by excluding itself and ≤48−m successors from those b.
If m≥27, choose p∈P with at least two successors (at most three
tournament vertices can have outdegree≤1, by induced averaging). Any
p-successor z≠q is its reserve. q's pool loses at most p,z, enough.
If m=26, let Z be q's 22 successors. If every z in Z points to every
p in P, the indegrees in P sum to at least 22|P|+choose(|P|,2)≥26|P|.
Since 26 was maximal this makes every p in P have score26, contradicting
that at most three do. Take p→z between P and Z. Thus q's pool loses
only p, and retains 25. In both constructions q and z are known
successors of p, so its ≥23 incoming seats lose at most 15 and eight fit.

For completeness, if m≤25 and a general zero-side target has order26,
trim the eight inward p-leaves and one outward reserve. Repeatedly
delete a working vertex of indegree≤15. At m=24 the host is regular.
At m=25 deleting eight would require original deficits at least
Σ_{j=0}^7(25−15−j)=52, but the total is only 49. Thus ≤7 deletions
occur and working minimum outdegree is at least 48−25−7=16. At least
25 original vertices have indegree≥24 because those of score≤23
consume ≥2 deficits each; select p of such score still present.
Both working semidegrees≥16 allow greedy embedding of the trimmed
17-vertex torso, with at most 15 competing choices per placement.
In the original host p has ≥24 predecessors and ≥23 successors,
only 16 other images used. The eight incoming leaves and one outgoing
reserve thus extend independently in two disjoint ambient pools.

For exact accounting the constrained negative forest recurrence sorts
all job buckets by decreasing surplus c−b. A repeat-count k for a bucket
preserves the exact binomial multiplicity of the grouped hidden types,
subject to last prefix used+c−b≤β_q. The queue subtotal is counted only
when the existing leaf/source criterion fails, using the same joint I,Z
state, so it is disjoint at literal level even when sharing a profile.


Queue adds 82,566,865 disjoint rooted literals: total proved 4,713,290,769, pending 896,007,173 at H7. This strictly supersedes the previous terminal tally, not an increment over its universe. No H8 partial counts enter.

## Sharper four-case sink and one-outleaf queue theorem

This stage replaces the queue cutoffs just above. q may have no outward
child or exactly one outward child x which is an original singleton.
All q's other branches point to q. For root shape 1+15, p's reserve
count is two and p must have ambient indegree >=22; for sole16 one
reserve and p must have ambient indegree >=23. Define beta as the exact
queue cap of the inward q forest. The four resulting sufficient cutoffs
are, respectively:
  1+15 with q-out count 0 or 1: 23 or 22;
  sole16 with q-out count 0 or 1: 25 or 24.
The sole16 no-out case remains precisely the preceding proof.

For 1+15, q without an outleaf: if six vertices have ambient indegree
at least 26, choose p with three successors in that set, one as q and
the other two as reserves. Their images and p consume at most three
q-predecessor seats, leaving >=23. Otherwise at most five exceed 25.
For ambient max m<=25 use the preceding complete zero-side peeling proof.
For m>=26 let b count ambient scores >=22. Since the complementary
scores are <=21, summing scores gives
1176 <= 21*49+4b+5(m-25), hence a max q has at least
ceil((76-m)/4)>=7 eligible high predecessors (remove q and its 48-m
successors from the b). At most five vertices can have outdegree <=2
by internal averaging. Choose p among these predecessors with at least
three successors, then two other than q as reserves. q's pool loses
at most three, leaving at least 23.

For 1+15, q with one outleaf x: if six vertices have score >=25, the
induced tournament contains p→q→x and p→z1,z2. To see this, choose
p of maximal outdegree, at least three. If outdegree >=4, use an arc
q→x among four successors and reserve the other two. Otherwise some
successor q beats some external predecessor x of p; if not, any such
external x beats p and all its three successors, contradicting maximality.
Reserve the other two successors. Now q loses at most three predecessor
seats because x is an outneighbor; q indegree >=25 suffices.

If there are at most five ambient scores >=25 and no terminal sink,
use the complete near-regular case if m<=25. Otherwise use maximum q
of score m>=25, its (existing) outneighbor x, and draw p from q's
predecessors of score >=22. Summing scores now gives
1176<=21*49+3b+5(m-24), hence at least ceil((120-2m)/3)>=8 such p.
At most seven vertices have outdegree <=3, so choose p with four or
more successors, then choose two distinct p-successors other than q,x.
q loses at most three seats, so beta<=22 fits.

If there is a terminal sink, delete it from the working tournament
Q48 (total indegree 1128, same working indegree as ambient at every
remaining vertex), and use the sink as x. If working max m>=25,
there are at most four working vertices above 24, so the corresponding
inequality 1128<=21*48+3b+4(m-24) gives
ceil(24-m/3)>=9 high predecessors of a max q. One has ambient at least
four successors, allowing reserves other than q,x. If working m=24,
the separate working near-regular case below covers the full family.

For sole16, q with one outleaf x: if four vertices have ambient score
>=26, the induced tournament contains p→q→x and p→z. Choose a max-out
p; if degree 3 use an arc among its successors, and if degree 2 some
successor beats p's lone predecessor or else that predecessor would
have outdegree 3. q loses only p and perhaps z from its predecessors.
Otherwise at most three exceed 25. If no terminal sink and m>25,
the argument from the q-in case gives >=9 q-predecessors of score>=23,
among which choose p with at least three ambient successors (at most
five have outdegree<=2). Any q successor is x, and another p
successor distinct q,x is z. m>=26 suffices. If no terminal and
m<=25 apply near-regular peeling.

If terminal, remove it. In Q48, at most two working vertices exceed
25. For m>=26, use the terminal as x. Writing b for working
vertices of indegree>=23, 1128<=22*48+3b+2(m-25) gives at least
ceil((m-22)/3) eligible q predecessors. If m<=45 all working vertices
have ambient outdegree >=3; if m=46 or 47 there are >=8 predecessor
choices and at most five have ambient outdegree<=2. Thus some p with
>=3 ambient successors gives z distinct q,x. q pool loses <=2.
If working m=25, b>=24 by score total, so q with 22 working successors
has an eligible p predecessor. Use the terminal instead as p reserve
z (available to every working vertex), and any working q successor
as x. q loses only p, giving 24 seats. If working m=24, use the
following complete near-regular peeling adaptation.

In Q48 with m=24 after deleting a terminal sink, deficits total 24.
Four successive working deletions of current indegree<=15 would
spend >=9+8+7+6=30, impossible. Thus at most three deletions leave
working semidegree>=16 (outdegree >=47-24-3=20). Some remaining p
has original indegree 24 (at least 24 vertices had that score).
Greedily embed the torso trimmed of eight p-inleaves and one p-out
reserve; this has order17 and remains entirely within working vertices.
Restore eight inleaves and use the terminal sink as reserve.

In all four queue cases enough free ambient p-predecessors remain
since the q image and the reserve(s) are known successors of p;
their required number is eight. The visible singleton x never
consumes a q predecessor seat. The signed multiset controller applies
the queue cut only to profiles with exactly this zero/one-out root
shape, and excludes any already accepted source/trim words before
counting the queue gain, including within the same profile.


The updated queue tally is 108,218,391 disjoint rooted literals,
25,651,526 more than the preceding version; exact remaining H7
obligation is 870,355,647. No H8 stage has been subtracted.
