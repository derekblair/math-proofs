# Unrestricted signed exact sparse K5 in m^2.001367 and transfer to C10

For each fixed ε>0, exact weighted simple non-induced K5 on any loop-free undirected m-edge host takes O(m^(2.001367+ε)), with signed O(log m)-bit integer edge weights, plus O(n) if reading an explicit roster of isolates. The same upper bound holds for signed simple non-induced C10 by the [same-input formula C10+132 K5](../sparse-c10-subquadratic-k5-equivalence/PROOF.md), whose additive cost is O(m^(1.961+ε)). Compared with the explicitly verified modern plug-in 2.001555801888 from [Mathialagan et al.'s exact-counting framework](https://arxiv.org/html/2307.15871), this is a **strict polynomial improvement in the same unrestricted model**. It is not subquadratic, a claimed worldwide record or a priority claim.

## From the owner method to a global result

The owner algorithm in PROOF.md needs only two size bounds: structural max degree O(m^A) and number of active labels O(m^B), where m may be an upper bound on the edge count of the working graph. It also works with independent allowed domains for each of five tagged roles: put the mask on appropriate unaries or role-pair input relations. Strong/weak degree classification and greedy owner sets are on the common working graph, ignoring role masks. This does not affect correctness. Indeed each surviving labeled clique still either has only weak edges, or has exactly one first strong role pair and exactly one structural owner thereof. The same restrictions apply during root neighborhood counting and in the two owner contractions and only decrease work.

Fix a labeling of the five roles. Split the nonisolated original graph labels into three bins: small (original degree ≤m^L), large (original degree ≥m^A), and central (strictly between). Choose one bin for each role, at most 3^5 tagged profiles. For each profile independently run the first applicable plan below; different profiles cannot count the same labeled assignment. All profile choices use original full graph degree. No extra degree breakpoints are necessary; the owner algorithm still splits the degree into S dyadically as in PROOF.md.

* Set L=.47123143. If any role is in the small degree domain deg≤m^L, fix that role as root. Count weighted K4 on its original neighborhood, folding root edges into unaries and gating remaining role domains. For degree d, dense K4 costs d^(W(2,1,1)+ε)=d^(25/8+ε); sum over roots uses at most 2m incidences, hence O(m^(1+17L/8+ε)).
* Set A=.47316562. If any role is in the large domain deg≥m^A, use that role as singleton. Its assigned domain has size O(m^(1−A)); group the other four roles into two actual ordered edges, each axis O(m). All ten factors are internal, unary, or pairwise across three groups. The naive compatibility-matrix construction O(m²) is covered by W(1,1,1−A), as is the exact weighted contraction.
* Otherwise all role domains contain only vertices of original degree between m^L and m^A. Take the induced working graph on their union, without reusing the filtered degrees to choose buckets. Full original degrees imply total union size O(m^(1−L)) and max degree O(m^A) even after deleting the rest. Keep original role masks. Apply the owner algorithm with A=.47316562, B=1−L=.52876857, T=.46671538, U=.44998204. All 3 phase charges are given below (rounded only for display), and preprocessing costs O(m^(1+A)+m^(B−T+2A)) are smaller. Note that the central profile range need not itself be counted in subquadratic time for the improvement to hold.

Sum each labeled count once, divide by 120. The earlier proof's arithmetic model and bit bounds apply, including those to the finite set of matrix shapes needed with any selected slack.

## Exact exponent certificate

Functional definitions and exact rational checks are in global-check.py. The three main profile charges are:

| Profile plan | Upper exponent |
|---|---:|
| Low root | 2.00136678875 |
| High singleton | 2.00136681275 |
| Central owner, all weak | 2.00136679918 |
| Central owner, strong and all outside high | 2.00136681005 |
| Central owner, strong and first outside low | 2.00136681084 |

The exact maximum, checked by replay, is below 2.001367. Denote Z=2.001367. To compare with the earlier two-plan optimum 1+17(33−sqrt(89))/400, it suffices to verify ((1+17·33/400−Z)·400/17)^2>89 and positivity (checked). This comparison is against the primary named framework, not the strongest possible technique. Literature references and limitations are in PROOF.md. The fresh paper arXiv:2611.09764 §6 reports improved **dense detection** for K5 without publishing a numerical K5 exponent or exact-count reduction there; neither that report nor its main weighted nine-role theorem is asserted to be superseded.
