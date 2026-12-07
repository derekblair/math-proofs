# Exact CPC across a detached middle separator

December 7, 2026. The independently reviewed deletion and relative-rank likelihood-ratio theorems combine to give an exact class in which the first marked element can occupy an arbitrary position in an arbitrary completely disconnected component. The middle marker must be a separator in its own component (or after imposing the relevant marked comparisons). This goes beyond the greatest-element hypothesis for detached anchors in DetachedAnchorCPC.md. Full CPC and 1/3–2/3 remain open; no priority claim.

## 1. Setup

Let P be the disjoint union

    P = A ⊔ (B ⊕ {y} ⊕ C),

where ⊔ denotes disjoint union (no cross relations) and ⊕ is ordinal sum. A,B,C are arbitrary finite posets; B may be empty. For the ordinary triple x,y,z, take x in A or B and z in C. In particular x can have any internal rank in any width of the fully detached A; it need not be greatest, least, or isolated.

More generally choose any subset X of upstream markers in A∪B, and any subset Z of downstream markers in C. Write u_x=rank(y)-rank(x)>0 for x∈X and v_z=rank(z)-rank(y)>0 for z∈Z. We count F(u,v), with infeasible assignments zero. The positivity of every upstream gap forces each selected upstream marker before y. We prove for all coordinatewise comparable u≤u' and v≤v':

    F(u',v) F(u,v') >= F(u,v) F(u',v').

The coordinate comparisons need not preserve the order of incomparable labels within either vector. For singleton vectors this is the requested nonlocal positive-gap CPC. The dual theorem permits upstream marks in B and downstream marks in A∪C after swapping the roles of the two sides.

## 2. Exact splice bijection

Let m=|A|, p=|B|. Define P0=A⊔(B⊕{y}). For 0≤a≤m let K(a,u) count full extensions of P0 with exactly a A-labels before y (so rank(y)=p+a+1) and upstream gaps u relative to y. In every such word all B-labels precede y, and the suffix after y consists of the remaining n=m-a A-labels in a fixed linear order given by that word.

For n≥0 let D(n,v) count extensions of C disjoint from a fixed n-element chain, with the chosen Z-labels at ranks v in this suffix poset. The chain represents the fixed order of the n surviving A-labels.

Given an extension of P counted by F, delete all C-labels. This leaves a unique word of P0 counted by K, because y<C and the upstream gaps are unchanged. Record the word of C and its interleaving with the ordered A suffix (after y); this is precisely an extension counted by D(n,v). Conversely, a P0 word and the C/chain extension determine a unique extension of P by replacing the chain labels with the remaining A suffix in the order already specified by P0. All B and y relations to C hold automatically, since C labels occur after y. There are no A/C cross relations. Thus the choices are independent given a, even though the membership and internal A order of the suffix vary across P0 words.

Consequently the exact identity is

    F(u,v) = sum_(a=0)^m K(a,u) D(m-a,v).

No conditional independence assumption beyond this explicit bijection is needed.

## 3. Opposite-sign likelihood-ratio factors

First apply JointRankWindowLikelihoodRatio.md, Section 5 (or RankWindowLikelihoodRatio.md for one marker), to the order dual of P0. The translated marker is y (all of X are surviving marks); fixing its rank and comparing the relative X-offset vectors is the joint theorem's §5 application. Increasing a by one translates y's rank in the dual left by one, with the relative offsets interpreted in that same dual domain. In that reversed poset y has rank

    (m+p+1)+1-(p+a+1) = m-a+1,

and the previously upstream marks have positive relative offsets u. The theorem gives reverse TP2 between y's rank in the reversed poset and coordinatewise comparable u. Since a increases when that rank decreases, this gives TP2 in (a,u):

    K(a,u)K(a',u') >= K(a,u')K(a',u)  for a<a', u<=u'.

This is inherited nonlocal, including zero counts. Upstream positions may swap their internal ordering, as allowed by the previously reviewed joint theorem.

Next replace the fixed n-chain in the suffix model with n distinct isolated labels. For any fixed assignment v of Z ranks, the count in the antichain model is exactly n! D(n,v): erase the names of those isolated labels, then any of their n! orders gives a word with the same marked ranks. When n<n', the antichain model of size n is obtained from size n' by deleting n'-n isolated labels, an ideal of minimal release-one labels. All marked labels are retained, all absolute windows free in both models. The inherited joint ideal-deletion MLR theorem in GeneralWindowIdealDeletion.md, §§5–7, therefore gives

    D(n,v)D(n',v') >= D(n,v')D(n',v)  for n<n', v<=v',

after canceling the two positive factorials. Thus D is TP2 in (n,v). Substituting n=m-a reverses its row order, giving reverse TP2 in (a,v).

For each comparable pair of upstream vectors and comparable pair of downstream vectors, K transposed into rows u,u' and columns a is TP2, while D(m-a,v) has reverse-TP2 two columns. Cauchy–Binet (kernel-certified for arbitrary finite lists in OrdinalCPC.lean, theorem compose) proves the displayed inequality for F: its determinant is the sum over a<a' of [K(a,u)K(a',u')−K(a',u)K(a,u')] times [D(m−a,v)D(m−a',v')−D(m−a,v')D(m−a',v)], a sum of nonpositive terms. This argument uses the proven ideal deletion theorem rather than an unproved assumption that abstract log-concavity survives arbitrary shuffling.

## 4. Corollaries and exact scope

- P=A ⊔ Q, x∈A, y,z∈Q, y comparable to every element of Q: take B={q<y} and C={q>y}. Then Q=B⊕{y}⊕C. If z<y the positive-gap counts vanish; otherwise the theorem applies. Actual rank of y in P is generally highly variable.
- A distinguished element in any poset having a deterministic rank in all linear extensions is comparable to every other label: if some q were incomparable, there would be words with both relative orders, and a path of legal adjacent swaps connecting them would at some step swap y, changing its rank. Therefore "y has deterministic rank within Q" is an equivalent form of that corollary.
- The same criterion applies if adding y<z to Q and taking closure makes y comparable to all Q-labels, since those additional relations leave the relevant positive-gap counts unchanged. More precisely for multi-markers, add only the relations x<y for X∩Q and y<z for Z∩Q (inside Q, never cross A–Q); take closure. If y then becomes comparable to all Q labels, the decomposition applies unchanged. Never impose a relative order between incomparable marks on the same side.
- The preceding detached-anchor result covered x as the greatest element of its detached component, or dually z as the least element of its own detached component. Here A may contain elements on both sides of x and incomparable to x; they interleave freely through y and z. The crucial remaining frontier is when y has incomparable labels inside its own Q-component: which Q labels lie before y then varies independently of A, and the single-index splice above is no longer valid without additional conditioning. This proof does not resolve that case.

## 5. Verification

`node detached-middle-separator-replay.cjs` enumerates 1,800 arbitrary A,B,C fixtures (1,058 multi-mark, arbitrary internal orders, including B empty). 42,984 exact formula count comparisons; 290,579 prefix-factor minors, 597,871 suffix-factor minors, 2,938,430 full comparable-vector minors (410,442 strict, 1,189,788 changed relative marker order), zero failures. The checker independently constructs the fixed-chain suffix words and the literal full poset words, not merely the factored formula.

The matrix-composition algebra is Lean verified in OrdinalCPC.lean (Lean 4.36.0). The bijection and the inherited joint/window theorems are written proofs, not yet end-to-end Lean. Independent review of this specific splice extension passed (below). No unrestricted CPC or priority claim.

Independent proof review at 61c652a0 (Quagmire, Board _49/_50): splice, rank/gap and factorial identities, both sign orientations and dual passed. Two independently coded Python batches (1,458 + 700 fixtures) agreed with literal words; 168,557 + 35,172 prefix minors, 213,286 + 74,654 suffix minors, 398,574 + 295,824 full comparable-vector minors, no failures. The auditors used rather than re-proved the dependencies in JointRankWindowLikelihoodRatio and GeneralWindowIdealDeletion. Their wording corrections appear above. The more general theorem (no disconnected A assumption) appears in FreelyAttachedUpperCPC.md.
