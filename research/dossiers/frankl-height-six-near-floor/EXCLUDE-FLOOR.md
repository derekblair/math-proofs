# Two-floor exclusion for empty-set-free height-six Frankl

**Theorem.** Let F be a minimum-cardinality counterexample to the
strict-majority union-closed assertion among finite nonempty
families of distinct nonempty sets of height at most six, and
among those choose minimum universe size n. Assume the known
empty-set-free height-five theorem. Then |F|≥4n+2. No hypothesis
on coatom-complement size or full-pair incidence is needed.
The proof excludes the two values |F|=4n−2 and |F|=4n.

**Status.** This is not a solution to height six. It is a paper
reduction from the height-five theorem, with only scalar arithmetic
Lean checked here. The bound on actual cross intersections below
replaces the earlier unverified global coatom-complement assumption.

## Proof

Tian's height-preserving minimality argument gives separation,
even |F|=2t, maximum coordinate frequency t, and t≥2n−1
([arXiv:2608.25147v1, Lemmas 2.1–2.2 and Proposition 2.5](https://arxiv.org/html/2608.25147v1#S2)).
Suppose t≤2n and fix a critical x of frequency t. The family
avoiding x is union closed, has t nonempty distinct members,
and has height ≤5 since its chains can be extended by U.
Choose a strict majority coordinate y in that family by the
height-five theorem ([Shimizu public Lean-proof record](https://aixiv.online/abs/2610.01371)).
Choose y globally undominated in occurrence inclusion: replacing
it by any dominating coordinate preserves its strict majority on
the avoiding family, and this cannot become x. Critical x is
also undominated by frequency and separation. Therefore
U and the C_a for a≠x,y are n−1 distinct both-containing
staircase members. For the original even family, pair counting
gives N00=N11+(t−f(y)), while 2N00<t by strict majority in
the x-avoiding family. Thus N00=N11=n−1 and y is critical.
The staircase exhausts F11. Put d=n−1, s=t−(2n−1)∈{0,1},
r=t−d=n+s.

Independently pick a uniform x-only member and a uniform y-only
member, and take their complements A,B restricted outside x,y.
Each singly-containing fiber has r members. Their cross
intersection is the complement of a both-containing staircase
member. We now prove it has at most two points, without assuming
this of arbitrary staircase members. Denote marginal
probabilities by α_z,β_z, and let c_z be the number of F11
complements containing z. Writing δ_z=t−f(z), exact cell
counts yield f00(z)=r(α_z+β_z−1)+c_z−δ_z.

For each z outside x,y choose an undominated w whose
occurrence family contains that for z. It misses at most one
F11 staircase member (exactly one if w not x,y; zero otherwise).
Pointwise dominance then gives
δ_z≥f(w)−f(z)≥f11(w)−f11(z)≥c_z−1.
### Why every actual cross complement has ≤2 points

For any coordinate a let M=U\C_a. If |M|≥3, its avoiding family
has height at most three. Otherwise it has a four-chain ending
in C_a (replace the last chain member by C_a if needed).
If there is any a-containing member whose trace on M is {a},
then C_a∪{a} belongs to F by union closure. Any a-containing
member with strictly larger proper trace P⊊M would give
a seven-chain: the four-chain, then C_a∪{a}, C_a∪P, U.
Thus if an {a}-trace exists, all a-containing traces are {a}
or M; all a-avoiders have empty trace. Two distinct points
of M\{a} would be inseparable, a contradiction. Hence no
a-containing member has trace {a}. Deleting a is then
injective because every avoiding member has empty M-trace,
and two sets that collide would differ exactly in a.
The deletion is a union homomorphism; injectivity makes it
an order embedding, since π(A)⊆π(B) gives π(A∪B)=π(B).
It cannot create the empty set (no singleton can be present
in a counterexample, by the injection in the next section).
Other coordinate frequencies are unchanged. This contradicts
minimal universe size, proving the height-at-most-three claim.

Now suppose a cross union X∪Y equals C_a with |M|≥3, where
X is x-only and Y is y-only. Necessarily a is outside x,y.
Both are in the a-avoiding family, of height at most three.
The subfamily of that family avoiding x,y contains at most
one member: two distinct members would give a two-chain
(possibly use their union). Its top can then be joined to X
for a strict x-only extension, and then to C_a for a fourth
member, because the former lacks y. Each of the singly-
containing subfamilies in the a-avoiding family has height
at most two, since C_a strictly extends every chain in it.
Deleting the fixed present coordinate x or y embeds its
sets in a ground set of at most |C_a|−2 points. A union-closed
family of height at most two on m points has at most m+1
members: its proper members' nonempty complements in its
top are pairwise disjoint. Hence each singly-containing
subfamily here has at most |C_a|−1 members.

The both-containing subfamily avoiding a has size c_a
by definition of c_a from the exact F11 staircase. Counting
all four trace types in the a-avoiding family, we obtain

    t+δ_a = |F avoiding a| ≤ 1+2(|C_a|−1)+c_a.

The earlier deficit cancellation δ_a≥c_a−1 gives
t≤2|C_a|≤2n−6, contradicting t≥2n−1.
This proves the uniform size-two bound for cross
intersections that actually arise, which is all we need.

### The low-weight contradiction

Since α+β−1≤αβ and independent sampling gives
Σα_zβ_z=E|A∩B|≤2, the total weight W of the double-
avoiding, union-closed d-set family F00 satisfies

    W ≤ 2r+n−2 = 3d+1+2s ≤ 3d+3.

No F member has size one or two. For a singleton, adjoining
it maps avoiders injectively into members containing it and
misses the singleton itself since ∅ is absent. For a two-set
{a,b}, adjoining it injects its double-avoiders into the
both-containing members and misses {a,b}. Hence
f(a)+f(b)=|F|+N11−N00>|F|, also impossible. Thus the sum of
the excesses |D|−3 over F00 members D is at most 3 and all
excesses are nonnegative.

The top T=union F00 belongs to F00, so 3≤|T|≤6. If
|T|≤4 there are at most four triples and one larger set,
so d≤5. If |T|=6, the top alone spends the three available
excess units; all other members are triples. Any two
distinct triples must union to T, so are disjoint and
there are at most two, giving d≤3. If |T|=5, its excess
2 leaves room for at most one four-set. Complement the
triples inside T to get two-sets. Distinct complementary
two-sets may intersect only in the single point omitted
by that unique four-set; if no four-set exists they are
pairwise disjoint. Each uses at least one of the other
four ground points, and these cannot be shared. Hence
there are at most four triples, one four-set and the top,
so d≤6. In every case n=d+1≤7. But all members of F have
size at least three, so height(F)≤n−2≤5, contrary to
the height-five theorem. This excludes t=2n−1 and t=2n.

## Comparison and remaining scope

Tian's empty-set-free argument gives t≥2n−1, i.e. |F|≥4n−2.
In the formulation with ∅ adjoined, that lower bound is 4n−1;
the parity shift must not be used inside the original even
cell identities. This result improves the height-six empty-set-
free bound to |F|≥4n+2 (and the adjoined count to 4n+3).
No general solution or literature priority is claimed.

For larger t, the height-five majority may leave extra
both-containing members outside the staircase; cross unions
can land in those members. The size-two argument above
controls cross unions equal to C_a, not those extras.

One further restriction is rigorous at larger t, but does not
give another floor exclusion. For any majority-selected
undominated pair, let p=N11−(n−1) be the number of extra
both-containing members and q=t−f(y). The same parity/count
gives 2(p+q)≤s with t=2n−1+s. The F11 deficit cancellation
weakens only to c_a−δ_a≤1+p (an undominated dominator is
omitted in at most one staircase member and p extras).
If a is absent in any x-only member and any y-only member,
then for |U\C_a|≥3 its avoiding family has height ≤3 and
the same four-fiber count t+δ_a≤2|C_a|−1+c_a applies,
whether or not the union equals C_a. It would give
t≤2n−6+p, impossible for 2p≤s. Thus every coordinate
in every realized cross intersection has principal
complement closure of size at most two. A size-three or
larger cross intersection is possible only as a
nonstaircase extra, and obtaining a uniform bound on its
mass remains open.

Source identifiers: Tian's paper is arXiv:2608.25147v1,
not a proof of height five. The height-five input is
Shunpei Shimizu, *A Lean-verified proof of the empty-set-free
height-five case of Frankl's conjecture*, Zenodo 23244603,
version 0.4.1, indexed at aiXiv:2610.01371; the complete
encoded endpoint is in HeightFive.lean, using Lean 4.34.1
and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The
aiXiv identifier is not an arXiv identifier. Independently
Haoran Wang's preprint of the same-height result is
Zenodo 23252932, indexed at aiXiv:2610.01315. This dossier
does not claim a fresh independent rebuild of either input.
