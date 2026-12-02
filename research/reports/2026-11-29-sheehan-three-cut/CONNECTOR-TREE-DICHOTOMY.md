# An exact two-tree parity test for all Hamilton alternates

The original anchored two-hub test loses rank on [genuine alternate columns](TWO-HUB-RANK-OBSTRUCTION.md). Expanding the auxiliary graph further, rather than trying to invert those columns, gives an exact existence equivalence: **a second Hamilton cycle exists if and only if some plant-valid connector instance has an even bad count.** The remaining task is to prove that such an even count always occurs; the equivalence does not prove Sheehan.

## Common path connector

Given any two partitions of the same vertex set into q nonempty parts, q−1 added labeled edges can join the parts of **both** partitions into trees. Greedily choose endpoints lying in different current parts in both partitions, and merge the respective parts. Such endpoints exist whenever both partitions have more than one part: if every pair separated by the first were together in the second, pick one pair separated by the first; every other vertex is separated from at least one endpoint, so all vertices would lie in a single part of the second. Previously chosen pairs have already merged on both sides and cannot be reused. Each chosen edge is acyclic in both quotient graphs, and q−1 merges connect each.

## The connector instance

In the original simple quartic graph use red Hamilton cycle H and blue 2-factor F. Choose a vertex s, a red root edge sr, and a blue root edge sw. Choose a set D of q blue cuts including sw and cutting every component of F. Remove sr and all D, obtaining the old core. Adjacent cuts are allowed; a degenerate path with one vertex still counts as one component. The planted blue core has q path components. Choose a connector forest T of q−1 edges joining these components into a tree (the endpoints of an added connector are original vertices and it may duplicate an old physical edge as a **labeled** edge).

Add vertices a,b and the four edges ab,ar,aw,bs. For each connector edge x_i y_i introduce its own new vertex c_i and add x_i c_i, y_i c_i, and b c_i, rather than adding x_i y_i directly. Prescribe red degree q at b, two at a, one at s and each c_i, and two at every other old vertex. Blue degrees are the complementary values. The full auxiliary graph has n+q+1 vertices and 2n+2q edges.

The planted red tree uses H−sr, ar, ab, and all b c_i. Its blue complement joins the old blue paths via the subdivided connectors, plus a and b as blue leaves via aw and bs. Thus these prescribed degrees are feasible (in particular all complementary degrees are nonnegative). By [Berman's ordered prescribed-degree two-tree parity, as stated by Cameron–Edmonds, Theorem 5](https://www.numdam.org/item/10.5802/aif.1694.pdf), the total number of such tree pairs is even.

## Exact good and bad branches

Vertex b has exactly one blue edge.

* It **cannot** be ab. In that case all edges from b to s and the c_i are red, but these are all red leaves. That forms a disconnected red star, not a red spanning tree.
* If **bs is blue**, all b c_i and ab are red, so no artificial link x_i c_i y_i enters red. Vertex a has exactly one red attachment ar or aw. Deleting the auxiliary vertices leaves a red Hamilton path from s to that attachment's old endpoint, which closes through sr or sw. The lift is injective: a closed cycle includes exactly one removed root edge and specifies the red core, then also which attachments are used; blue is the complement. Call this branch good.
* Otherwise the lone blue edge at b is **b c_j**. Then ab, bs, and all other b c_i are red. The count at c_j makes exactly one half of its artificial link red, ending at an old vertex z. With a's red attachment at t∈{r,w}, the red core must be a spanning path P on G−s with endpoints t,z. Indeed s has exhausted its red degree, every other old vertex has internal red degree two except for the two attachments, and the two attachments cannot land at the same vertex (that would disconnect the remaining original vertices). Removing the red branches incident to the new hubs leaves an old connected path, with s isolated. These are all the bad states.

There is an exact test for the blue side of a fixed punctured path P. Form Q on the original vertices using all non-P old-core edges and all the connectors T as unsubdivided labeled edges. It has n edges on n vertices. For each chosen artificial neighbor at z the blue tree exists precisely when deleting that chosen connector from Q gives a tree: all other blue artificial edges just subdivide the connectors, while a and the b/c_j attachments are leaves of the blue expansion. Thus a disconnected Q gives zero bad states; a connected Q has a unique cycle and gives as many bad states as connector edges on that cycle incident to z. In particular its parity is one exactly when at z the unique cycle switches between a connector edge and an old-core edge. No assumption is made that a general punctured path can itself close in G.

## Exactly two good states whenever any alternate exists

Assume F has at least two components. If F is Hamiltonian, choose D={sw} and no connectors; the bad class is empty, so the existence criterion already holds. Among nonplanted Hamilton cycles choose one K whose blue support B=E(K)∩E(F) is inclusion-minimal. It is nonempty. Pick any edge sw∈B and at s choose a red incident edge sr not used in K, which exists because K uses sw. Set
```text
D = (E(F) \ B) ∪ {sw}.
```
The cuts hit every F component: a full cycle in K would be the whole K and would force K=F. The cuts in its companion G−K are the common blue edges E(F)\B together with sr in place of sw; these hit every companion cycle too, because a component containing no common blue edge would be a cycle wholly contained in H and hence all of H, which again implies K=F. Both blue cores have q path components. Choose their common connector T by the first lemma. H and K now both have good tree pairs in the **same** connector instance: K's red path is K−sw extended by aw,ab, and the red edges to all c_i; its blue paths use the same connectors plus the appropriate blue leaf at a, and bs.

Any other good lift that closes through **sr** can use only blue edges from B\{sw}. If nonempty this violates inclusion-minimality of B, so this lift is H or impossible. A good lift closing through **sw** must use full B, again by minimality. For fixed B the old red indicators x_i along H satisfy x_(i−1)+x_i=2−deg_B(i) at every vertex. Two distinct binary solutions differ by alternating ±1 all the way around the rim, forcing n even and both solutions to be opposite full perfect-matching phases. The required missing edge sr then selects at most one of them. Thus the good branch has exactly the two states for H and K.

Conversely in any plant-valid connector instance, even bad count forces even good count by total parity. The planted state gives one, so another good state lifts to a distinct Hamilton cycle. This proves the existence equivalence using the enlarged connector family, independent of the rank defect of the two-hub rows. It is not yet a theorem that some bad count is always even.

## Zero-bad forcing from a possibly disconnected spanning 2-factor

Let J=H−R+B be a spanning 2-factor, **not assumed Hamiltonian**, with R red edges removed and B blue edges added. Choose a root sw∈B at s and a removed red sr at s. As above use D=(F minus B) together with sw, and suppose it hits every planted blue component. The planted blue core is the forest B−sw. The would-be companion core of J is R−sr, another forest because it is contained in the planted rim after deleting sr. Both have the same number q of components, since 2-factor degree sums give |R|=|B|. Both may have isolated vertices.

In the chosen old core, let Z be all possible opposite endpoints of a spanning path on the old vertices other than s, started at r or w. If every component of each of the two forests contains at least one vertex outside Z, take their partitions restricted to the safe set V minus Z (still q nonempty parts) and construct a common connector T using only safe endpoints. The planted tree pair exists. A bad pair is now impossible, because it would require an artificial red connector endpoint z∈Z. Therefore another good Hamilton lift exists, even if J has several cycles. If J is disconnected and not all vertices have blue degree one in B, the fixed-support rim equations have only one solution, so that good alternate uses a **proper nonempty subset** of B. This is a sufficient condition, not a theorem that one can always choose such a switch or safe set.

For an explicit nonvacuous case take the 11-vertex numeric rim and planted blue cycles (7,3,0), (8,10,2,6), (5,9,4,1). Set
```text
B = {(3,0),(10,2),(6,8),(5,9),(4,1)}
R = {(8,9),(10,0),(1,2),(3,4),(5,6)}.
```
The switched factor J disconnects into cycles (6,7,8) and (0,1,4,5,9,10,2,3). At s=5,r=6,w=9 the exact endpoint set is Z={0,2,4}. Common connector edges (1,3),(1,5),(1,6),(1,7),(1,9),(1,10) avoid Z. There are four good tree pairs and no bad ones. For example the lift (0,1,2,10,9,8,7,6,5,4,3) uses only blue edges (2,10),(3,0).

## Reproduction

`replay-connector-tree-dichotomy.cjs` independently enumerates original Hamilton cycles to select a smallest blue support, then exhausts exact degree-prescribed ordered tree pairs on the augmented graph and independently searches the punctured paths with the unique-cycle deletion criterion. It checks four literal quartics of orders nine and eleven. Three smallest-support examples have exactly two good and two bad states; the disconnected-switch forcing case has four good and zero bad. The independent old-path counts agree. Proofs are written, finite calculations exact, no end-to-end Lean or priority claim.
