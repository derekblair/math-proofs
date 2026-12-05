# Tight internal-wire complexity for depth-three hyperclique circuits

**Written proof, not Lean-verified or independently reviewed.** For any fixed integers h≥2 and h<k≤2h−1, the function deciding whether an h-uniform N-vertex hypergraph contains a k-clique requires Θ(N^k) internal wires in depth-three De Morgan circuits. Only wires **between noninput gates** are counted. Gates may have arbitrary fan-in. The lower bound holds in expected wire count for an input-independent random mixture of such circuits with worst-case error at most 1/3. For k>2h−1 the lower extends to Ω(N^(2h−1)) by padding. This is a depth-three wire bound, not a general gate-size, time, or space lower bound.

The proof adapts [Chukhin's depth-three restriction-to-formula method for OV, §8](https://arxiv.org/html/2611.06231#S8), using a hyperclique-specific random restriction with constant expected surviving fan-in at every literal-only gate and the [selector formula lower bound](PROOF.md). Unlike an arbitrary fixed assignment of the outside edges, the restriction below both protects the remaining hyperclique task and supplies sufficiently independent chances to force gates with either sign.

## Randomly exclude vertices with a randomized blocking scope

Use the k-partite problem with n labels per color, which is a projection of the general problem at N=kn. Every h-subset J of the k roles is a separate input table for its legal edges. Fix repeated-color h-edges to zero in the general-to-partite view.

Independently for every vertex label in every color mark it live or excluded with probability 1/2 each. Independently give each excluded label v a uniformly chosen blocking scope J_v containing its color. There are binom(k−1,h−1)≥2 choices. Restrict every edge as follows:
1. A tuple all of whose vertices are live stays an input variable.
2. If the tuple includes an excluded vertex v and its scope is J_v, set the edge to zero.
3. Every other tuple with at least one excluded vertex gets an independent fair bit.

Every candidate k-tuple that uses an excluded label v fails at its h-edge in scope J_v. No legal edge on live vertices was fixed. Therefore the restricted function is exactly the partite hyperclique function on the live color classes. With probability bounded below by an absolute positive constant for large n, every class retains at least n/3 labels (e.g. a union bound of binomial tail estimates). On that event further restrict to equal size floor(n/3), if necessary, by removing extra labels with zero incident edges. The restricted Boolean formula must then have expected Ω(n^k) leaves in the bounded-error mixture model. This last claim applies conditionally on every fixed restriction in that event, because the random choice of the original circuit is independent of it and each completion of the restricted input inherits the original worst-case error guarantee.

## Constant mean surviving literal count

Consider an arbitrary AND or OR gate reading only input literals. Remove duplicate literals and evaluate any opposite-sign pair as a constant before the restriction. Let τ be the number of its free literals if it has not become a constant; set τ=0 if fixed. Let C=binom(k,h). On τ≥r, there is a scope J contributing at least r/C distinct free edges. Among these edges some color j in J has at least (r/C)^(1/h) distinct vertex labels: their number is at most the product of the h numbers of labels in their individual coordinates.

For a fixed pair (J,j), condition on the liveness of all colors other than j. Form a set of eligible labels v in color j: some literal of this gate in scope J uses v and has all h−1 other labels live. Select one such representative literal for each eligible v, using only this conditioning and the gate's original literal list. If the witness event for (J,j) occurs then at least ceil((r/C)^(1/h)) labels are eligible. Regardless of the signs of the selected literals, each selected literal has probability at least
```
Pr[v excluded] · Pr[J_v≠J | v excluded] · Pr[fair bit forces gate]
 ≥ (1/2) (1/2) (1/2) = 1/8
```
of forcing the AND/OR gate to a constant. The h−1 live other labels ensure no other blocking vertex forces this edge to zero. The events for different eligible v use independent vertex choices and distinct representative edge coins. Hence the conditional probability of the witness event and a nonconstant gate is at most (7/8)^ceil((r/C)^(1/h)) when the eligibility count is large enough, and zero otherwise. Union bound over at most hC pairs gives
```
Pr[τ≥r] ≤ min(1, hC (7/8)^ceil((r/C)^(1/h))).
```
The sum over integer r≥1 converges to a constant depending only on h,k. Thus E[τ]=O_(h,k)(1), uniformly in the gate's unreduced fan-in, input signs and n. No simultaneous good event over all gates is needed.

## Formulas from restricted depth-three circuits

First discard gates not on a path to the output, remove duplicate wires to a gate, and group all literal inputs of each nonbottom gate into one extra bottom gate of the same AND/OR type feeding it. This applies to the output as well when it has both literal and nonliteral inputs. An existing nonbottom gate already has depth at least two, so this does not increase depth. If the original count of internal wires is W, there are at most W+1 noninput gates on paths to the single output. The grouping adds at most W+1 internal wires and leaves all bottom gates literal-only. Trivial output gates reading only literals may be treated as a single bottom root.

In any depth-three circuit, every nonbottom nonoutput gate must feed directly into the output: a path through another nonoutput gate would have length at least four from an input. After removing duplicates it is used once. Only bottom gates need copying. For each restriction unfold those bottom gates once for every wire to a noninput gate. Replace all unbounded gates by equivalent binary AND/OR trees, simplifying constants. If all paths are fixed, one leaf suffices. Otherwise the formula leaf count is at most
```
1 + Σ_(literal-only g) d(g) τ_g,
```
where d is the internal fanout after grouping, with weight one if g itself is the literal-only output. To see the bound, propagate fixed bottom values to their consumers, simplifying fixed or neutral branches; the only remaining nonconstant leaves are the counted free literal occurrences. There is no need to copy the middle gates. The expected formula size is thus O(W+1) by the uniform bound on E[τ]. The same holds after averaging over independently chosen randomized circuits. Comparing with the Ω(n^k) lower bound on the nondegenerate liveness event proves the claim. The matching upper bound is the depth-two brute-force disjunction with one AND gate per k-tuple; it has O(N^k) internal wires.

## Relation to earlier bounds and limits

[Chukhin, TR26-342](https://eccc.weizmann.ac.il/report/2026/342/) proves hyperclique lower bounds in a constant-depth **gate count** model and an OV wire bound at depth three. The present result counts internal wires specifically, with a matching brute-force exponent for the stated uniformities and clique sizes. The formula projection, random restrictions and going from expected formula size to an original wire lower bound are not claimed as new generic techniques. No priority claim is made. There is no contradiction with subquartic arithmetic algorithms, which use different gates and greater circuit depth. The [small exact replay](check-blocking-scope-restriction.mjs) checks preservation of the live subinstance and the local forcing mechanism.
