# Preserving three internal edges across a four-cut with aligned completion parity

Let a simple quartic graph decompose into red and blue Hamiltonian cycles and have an edge cut of size four with distinct endpoints on each side. The red cut edges are a,b, the blue cut edges c,d. Mark two distinct internal red edges on arm X and one internal red edge on arm Y. A second Hamiltonian cycle retaining all three exists if some *cross* matching T (ac|bd or ad|bc) has the aligned even-parity condition below. There is no bound on arm size. This does not settle the unrestricted 2+1 case or Sheehan's conjecture.

## Exact parities

Complete an arm at pairing t by adding its two port-pair closure edges e,f. Label these added edges separately from any pre-existing parallel edges. The completion is a loopless quartic multigraph, so [Thomason's parity theorem for Hamiltonian decompositions](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) applies to the two considered edges, including when they are distinct parallel edges.

For a one-mark arm, let P_ij be the parity of split decompositions (the added ij and kl edges lie in different cycles) with the mark in the ij cycle. The [single-mark identity](sheehan-four-cut-triple-transition.md) gives P_ij=P_kl and the sum over the three corresponding matching parities is zero. To recall why: same-cycle parity for ij and the mark says P_ij equals the sum of the marked cover parities of the other two matching types, by removing both closure edges when they are in the same cycle.

For the double-mark arm, let P*(t) be the parity of split decompositions with both marks together in either one of the two cycles. For each possible port matching u, let D*(u) be the parity of edge partitions into a spanning two-path cover of type u and a complementary internal Hamiltonian cycle, with exactly one mark on the cover. Add Thomason's two same-cycle equations comparing e with each mark: the split part counts decompositions in which precisely one mark is in e's cycle, and the joined part counts partition types u≠t with precisely one mark on the cover. The total parity of split decompositions is even by Thomason's different-cycle equation for e and f, so the split part has parity P*(t). Thus P*(t)=Σ_{u≠t}D*(u), and P* has zero sum across the three matching types as well.

The aligned condition is P*_X(T)=0 and P_Y(ij)=0 for one pair ij in the same cross matching T. On Y the other pair in T then also has parity zero.

## Splice

If either arm has a second marked spanning ab path, substitute it without changing the other arm. Otherwise both local marked ab paths are unique. Consequently P_Y(ab)=P_Y(cd)=1 for the one-mark arm: in the ab completion the marked ab path is the original red arm, and the complementary blue arm fixes a split decomposition. If X has a jointly marked cd path, splice the two cd paths through the two blue cut edges.

Otherwise P*_X(ab|cd)=1: the original red ab path gives exactly one completion of this marked kind, and the cd alternative does not exist. With the aligned zero, the double-mark identity forces P*_X(U)=1 for the other cross matching U. At least one of its pairs then has a marked spanning path on X. The one-mark identity forces parity one for *both* pairs in U on Y. Use whichever pair is available on X to splice a Hamiltonian cycle retaining all three marks. It uses a different crossing pair from the red cycle.

## Concrete condition and verification

A sufficient condition is that X's two marks are the internal physical edges of the two pairs in T, and Y's mark is an internal port edge of one of the same pairs. A marked spanning path between the endpoints of one of those edges cannot contain that edge: otherwise the path would be just the edge, but the arm has at least four vertices. Hence both affected path counts on X vanish and one on Y vanishes. The broader parity condition can hold even when such paths exist.

The literal replay checks two nonvacuous fixtures. In the 8-vertex port-edge case, 30 Hamiltonian cycles include four marked cycles using pairs ab, ad, bc and cd. In the 10-vertex parity-only case, 58 cycles include one marked ab cycle and two marked ad cycles, with no marked cd or four-edge splice. The theorem therefore forces the only available switched pair in that fixture, even though the aligned double-mark parity zero comes from two rather than zero split decompositions.

Independent paper check and Lean kernel replay verify the finite mod-two consequences and selected pair, not Thomason's graph theorem or the full graph-level argument. No priority claim.
