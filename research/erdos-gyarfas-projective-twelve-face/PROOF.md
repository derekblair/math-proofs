# Projective polyhedral cubic maps with facial lengths through twelve

**Theorem.** Every finite connected simple cubic graph polyhedrally cellularly embedded in the real projective plane, with all facial lengths between five and twelve, has a simple cycle of length 4, 8, 16 or 32. No ordinary-girth, cyclic-connectivity or width condition is imposed. If C8, C16 and C32 are absent, the graph has at most 48 vertices. This does not settle arbitrary projective maps or the full Erdős–Gyárfás conjecture.

Assume absence of C8, C16 and C32. A face of length eight is therefore impossible. In the simplicial dual a vertex is called dirty if it lies on a nonfacial triangular cycle and clean otherwise. The palette of face lengths is K={5,6,7,9,10,11,12}.

## Complete clean wheel profiles

As in the [literal clean-wheel proof](../erdos-gyarfas-clean-dual-wheels/PROOF.md), the center face and any subset of its neighbors, and each nonempty proper cyclic arc of neighbors, bound simple cycles with the stated lengths when the center's dual vertex is clean. The construction depends on cubicity and the polyhedral intersections, not on ordinary girth or a numerical upper bound on face lengths.

For each possible degree the source enumerates all cyclic neighbor words over K and rejects those producing a target length. The incremental C++ checker maintains the set of attainable central-wheel length offsets from already placed neighbors, using two bits for selection of the first and currently last positions. An excluded position adds zero; including a new mate of length w adds w−2 minus two if the previous position was included. At the final position, count the cyclic wrap correction of two if first and last are both selected. At a shorter prefix every included subset giving a target is already a completed witness when all later positions are excluded. The bitsets need only retain offsets through 36, since additions are nonnegative and the final wrap correction is at most two; targets are no larger than 32. A separate proper-arc test rejects complete words giving an arc witness. No profile is omitted by early rejection.

The literal survivor counts for degrees 5,6,7,9,10,11,12 are 488, 545, 219, 1,031, 4,650, 81,348 and 57,746, comprising 449 distinct center/multiset profiles. The max-eleven tables are also rerun as an end-to-end calibration. For central degree twelve the independent checker uses ordinary word traversal, the safe single- and double-mate exclusions and an exhaustive literal subset sum at each unpruned word; it matches the full degree-twelve profile records. The input for each linear certificate is the exact byte-bound table of all safe multisets, not a sample.

## Exact certificates that every nonfacial triangle is essential

If a contractible nonfacial triangle exists, choose a minimal closed disk it bounds. Every interior dual vertex is clean in the entire map: every triangle through it remains in that disk, since no edge from the interior can cross the boundary and the unique edges between pairs of boundary vertices are the sides of that triangle. If such a triangle were nonfacial, an embedded disk inside the larger one would be strictly smaller. All of these younger disks are considered for the minimal choice.

For a boundary vertex of full degree k there is at least one interior neighbor and at least one exterior neighbor, by looking at the two distinct incident triangular faces along a boundary side. The third vertex of either cannot be the other vertex of the boundary triangle, which is not facial. Two full degree slots are occupied by the boundary edges. Thus each such vertex has between 1 and k−3 incident edges to the interior. Let E_k be the total of these edges whose boundary endpoint has degree k, and E=ΣE_k. The triangular disk Euler identity gives

    Σ_(interior v) (6−degree(v)) = E,

since the total boundary degrees within the disk are 6+E and 3f=2e−3. All interior degrees within the disk are their full degrees.

Use one nonnegative variable for the number of interior vertices of each clean profile. Count the mate incidences S_{kl} from these clean degree-k vertices to degree-l vertices; they are given by those profiles. Symmetric nonnegative variables y_{kl} record just the interior-to-interior directed incidences, so y_{kl}≤S_{kl} for each directed (k,l), with y_{kk} counting an actual same-degree edge twice. The residual sums must satisfy

    Σ_k (S_{kl}−y_{kl}) = E_l.

There are 84 unordered multisets of three boundary degrees. The executable verifier constructs the rows for every one, imposes the capacity intervals for E_l and the disk Euler equality, and checks an exact Farkas certificate: nonnegative linear combination of inequality rows plus arbitrary combination of equality rows has all variable coefficients nonnegative and right hand side at most −1. That contradicts nonnegative variables. The checker adds one case for a completely clean closed projective map, where all E_l=0 and the Euler charge is 6 instead of the disk equality. Its exact certificate similarly rules it out. Thus there is at least one dirty vertex, and every nonfacial dual triangle is essential. This reasoning is about actual disks rather than an extrapolation from the max-eleven packing rule.

## Exact homogeneous dirty-incidence bound

Apply the [max-eleven essential-triangle incidence proof](../erdos-gyarfas-projective-eleven-face/PROOF.md) with this larger profile table. If Q is an essential dual triangle, its closed neighborhood contains every dirty vertex because any two noncontractible simple closed curves in the projective plane meet. Six face incidences along Q save six repeat neighbor slots, by the same cone contradiction, giving size at most sum of its three degrees minus nine. If D is the total number of dirty vertices and a,b the two largest dirty degrees at distinct vertices, then every present dirty degree k gives D≤k+a+b−9. In particular 3≤D≤27. A dirty k-vertex has at most min(k−2,k+a+b−9−D) clean neighbors; the two lost degree slots are actual dirty neighbors on an essential triangle through it, and all its clean neighbors and the D dirty vertices fit in the triangle's closed neighborhood.

For a degree threshold t∈{9,10,11,12}, let low denote the largest degree in K below t. Each dirty low vertex of degree k must see at least one dirty high neighbor when D>k+2·low−9, and at least two when D>k+12+low−9, by the corresponding essential triangle. Sum the demands over low endpoints and bound by the total degree of all high dirty vertices. The four inequalities are separate.

Enumerate each feasible top two degree multiplicity scenario and D, skipping only contradictory presence bounds as in the preceding proof. The clean neighbor incidence variables and dirty degree capacities from the preceding proof apply directly. Impose the full Euler charge 6 and count the total faces F. Each of the 378 nontrivially possible triples has an exact rational certificate, either of infeasibility or bounding F≤259/10. The verifier checks all coefficients, signs, right sides and complete case coverage. With integer F this gives F≤25 and n=2F−2≤48. Neither certificate system trusts floating-point arithmetic; optional generators use it only to propose exact multipliers, which are independently rechecked.

Finally [Ducoffe–Dumitru, Theorem 5.1(3)](https://arxiv.org/abs/2609.28594) supplies a power-of-two cycle for every cubic graph through order 48. Since lengths 8,16,32 were excluded and 64 exceeds the order, this is C4. The cited SAT computation has not been independently rerun here. Ordinary Lean checks local row aggregation, triangular disk arithmetic and final order rounding, not the full graph topology, raw wheel census or rational certificate lists. No priority or general resolution claim.

Run `sh replay.sh` with C++20, Python 3 and ordinary Lean. SciPy is not needed to verify the certificates.
