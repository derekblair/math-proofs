# No rootable independent marker set: exact separated fixture and infinite amplification

A red-stable marker set S of size at least two is rootable if all of its red-neighbor vertices lacking a blue edge into S lie in one component of the red path forest H−S, its exceptional gap. Ordinary weak domination is the special case with no missing boundaries. The rooted-first-block parity method uses such a gap as the anchor block. The multi-gap *consecutive prefix* criterion allowing blue attachments only to S outside strict prefix interior is actually equivalent for existence to the one-gap criterion: remove all strict interior markers of that prefix from S, keeping its two boundary markers. The formerly multiple prefix gaps merge into one exceptional gap; all other gaps and allowed blue targets are unchanged. This does not invalidate the protected-prefix guarantee, but it proves this extension alone cannot handle additional graphs.

## Exact simple separated n28 counterexample to rootability

Use red numeric Hamilton cycle on 0,…,27. The blue cycles are
* O1=(16,26,24),
* O2=(14,6,20,18,0,8,10,2,22,4,12),
* E=(23,19,25,1,27,11,7,5,3,17,15,9,13,21).

Blue uses precisely the two odd O cycles on evens and the even E cycle on odds. Red crosses shores, so the graph is simple quartic. Exhaustive V8 search over all 710,618 red-independent sets of size ≥2 finds none rootable. Separate exact search fixes each oriented prospective gap of the red cycle (700 choices). Begin with its two endpoints selected and its interior forbidden. Whenever some red neighbor v of current markers is outside the gap and has no blue neighbor yet selected, branch on selecting a blue neighbor of v that is not forbidden and not red adjacent to existing markers. This is exhaustive: any valid completion must include one such blue neighbor. If no obligation is missing, the current partial marker collection is itself a valid certificate. Search depth is ≤28 because each step adds a new marker, and all 3,834 finite nodes reject. Thus it defeats all single-gap and consecutive-prefix certificates on this hard subclass.

A different Hamilton cycle still exists and retains the protected wrap edge. A literal route beginning on the protected edge is
(27,0,1,25,19,18,20,6,14,12,4,22,2,10,8,9,13,21,23,24,26,16,15,17,3,5,7,11)
and closes to 27. It uses six red edges. The gap-oriented Lean checker and literal alternate pass with no axioms.

## Arbitrarily large no-rootable graphs from exact open-copy profiles

Open the base red wrap edge, producing the path 0,…,27 with blue edges unchanged. Obligations now refer only to internal red-path neighbors. Exact closure search using this red adjacency gives these three finite profiles:
1. No nonempty red-independent set dominates all its internal red neighbors via blue.
2. If the vertex immediately **before the first** selected index is the only permitted exception, the sole possible set is {27}.
3. If the vertex immediately **after the last** selected index is the only permitted exception, the sole possible set is {0}.

These profiles use the same forcing search as the gap test. For (1) try each single marker seed. For (2) fix first marker a and forbid all lower-indexed selections, and permit the exception a−1 only when it exists. For (3) fix the last marker and reverse the index inequalities. The only allowed seed in (2) or (3) leaves no additional index on its allowed side, proving literal singleton uniqueness. V8 complete open stable enumeration independently verifies these profiles.

Take k cyclically ordered copies of the open base and add a red edge from each copy's vertex 27 to the next copy's vertex 0. This red cycle is spanning and the blue 2-factor remains unchanged inside copies. For k≥2 the graph is simple quartic. As the base alternate uses the removed wrap edge, its complementary Hamilton path from 0 to 27 can be substituted in one copy, keeping all other red traversals and joining edges. Hence each graph actually has a second Hamilton cycle.

Suppose there were a rootable set S in this cyclic sum and let J be its exceptional gap. Every active copy (one containing a marker) has at least one internal undominated red-neighbor vertex by profile (1), and that vertex must lie in J. Since J is a single red interval containing no marker, it can meet internal obligations of at most two active copies, namely the copies containing its endpoints. If two active copies occur, the source of J can exempt only the immediate successor of its last local marker within that open copy; the destination can exempt only the immediate predecessor of its first local marker. Profiles (3) and (2) force their respective selected sets {0} and {27}. The exterior red neighbor after the destination's vertex 27 is outside J. If the next copy is the source, that neighbor is selected (violating red independence); otherwise it is in an inactive copy and has no selected blue neighbor (violating the exterior obligation). Both impossible.

If there is one active copy and J is internal to it, neither open endpoint can be selected: its external red neighbor in an inactive copy would be undominated outside J. Closing its wrap would give the same rootable certificate in the base graph. If J passes through the other copies, its two pieces inside the active copy are the prefix before the first and suffix after the last selected marker. Both open endpoints cannot be selected, since then there would be no internal defect and profile (1) would fail. On closing the base wrap, red stability thus persists, and any new boundary obligation caused by closing lies in that same wrap-exceptional gap (only arises when exactly one open endpoint is selected). Again there would be a rootable set in the base, impossible. This proves an infinite obstruction in general quartics with actual Hamilton alternates, without assuming the expanded graph still has only three blue components.

## What the obstruction rules out

It rules out proving the conjecture by showing that every quartic with a given Hamilton cycle admits a rootable red-independent marker set, even if any consecutive run of defective gaps may be locked. It does not give a counterexample to Sheehan's conjecture, or rule out more general rotation and parity proofs. The construction already has a second Hamilton cycle; the proof explicitly exhibits it.

When trying disjoint locks, requiring every potential terminal to see both or neither ports of every locked red segment makes the forbidden-pivot degree correction independent of lock orientation. But imposing this condition at both original outside red neighbors already supplies a two-cut switch reversing that segment. It is therefore not, by itself, a promising general existence criterion.

The standalone bit-mask replay checks 832,039 nonempty open stable sets, all 710,618 closed stable sets of size at least two, the three open profiles, and the protected alternate. Lean checks the exhaustive bounded gap search, the open profiles and the alternate without axioms, sorry, or native_decide. The completeness interpretation of the search and the infinite amplification are written proofs and are not fully formalized. Context: [Thomason's rooted rotation argument](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf). No priority claim.
