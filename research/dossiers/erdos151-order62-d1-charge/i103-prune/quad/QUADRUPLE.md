# One-quadruple blocker geometry and exact I104 chart projection

Continue the order-62 Erdős #151 sole-unmarked-ghost P22 frame with
the three multi-loss support IDs 41,47,52. There is no Cp and no
ghost–ghost D edge. In contrast to [I103](../fixed/FIXED-TRIPLES.md),
occupancy I104 means every ambient owner has degree twelve and the
sixteen large columns are fifteen triples and a unique quadruple Q.
A saturated old is as in the I103 proof. The projection below assumes
there is no BASE root at any saturated old.

## High-demand receivers and the unique quadruple

Use the [separation and full-owner blocker
rule](../I103-BLOCKERS.md): each separated owner must be part of
a blocking edge in the far roster at a saturated old u. Ordinary
far vertices can accommodate at most 2 minus their mask size
of these separated labels; Q can accommodate 3 minus its mask size.
Choose one edge for each distinct label and count them as a
capacitated multiset, just as in I103. The local atlas recomputes
the full capacity allowing zero or one designated quadruple.
At a degree-four non-BASE root the capacity is zero even with Q.

Call a saturated degree-three old with at least two separated
labels HIGH. The exact non-BASE degree-three atlas has no zero
far mask and its light-edge graph has matching number at most one.
Thus two required blockers cannot use only triples: they would be
two disjoint edges between light endpoints. They use Q. If only
one of the two blockers uses Q, Q must have mask size two (with one
miss); otherwise both edges would still be a forbidden light
matching. If both blockers use Q, its mask has size one and its two
other positions are the two misses. The same counting necessity
would require mask2 plus one miss at a degree-four root; full atlas
capacity excludes that case directly.

Every other HIGH old must be in Q, and each non-root place of Q
at a HIGH is either a chart neighbor or a used miss. Two HIGH olds
u,u' cannot be nonadjacent: then they have to be each other's
separated misses. A blocker for u' at u uses Q and a further
column containing u,u'. That further column is an ordinary triple.
At both roots its far mask is nonempty, so its third owner would
have to be a common chart neighbor, contradicting separation.
Thus the HIGH set is a clique, of size at most two because the old
chart is triangle-free.

If there are two, the masks at both have size one. Otherwise an
additional chart neighbor t at u is neither adjacent to u' (by
triangle-freeness) nor separated from it (since u is a common
neighbor); both possible roles for t fail. The two remaining
members of Q are then the same two misses for both roots.
Each root's pair of blockers uses Q twice. There are four distinct
ordinary witness triples: a triple reused across roots would share
the adjacent owners u,u' with Q, and a required exterior edge
between the two columns would make a K4. The pinned atlas places
this paired pattern only at the four kind-5 roots 0,1,6,7. The
existing half slots are compatible if neither receiver sees
two eligible competitors. The exact projector used for this packet
does not rely on any such half discharge; its count is zero.

## Replay

The atlas-backed C++ projector checks all old permutations of the
three D supports and rules out any D pair occupying a chart edge.
It checks full-owner capacity, the HIGH clique and the allowed
composition of Q, and deduplicates by full physical support masks.
The chart16 no-BASE branch is already empty at this stage.

For other covered charts the rational projection distinguishes
the fifteen triples from Q. It gives each possible quadruple
a nonnegative variable, all summing to one, and couples its far-mask
projection separately to the designated far slot in each compatible
rooted atlas option. It applies the same owner-stock, joint miss,
four-owner D-star and independent-old retention inequalities as
the I103 packet. A quadruple in the four-owner bound is the unique
support equal to that four-set; it does not alter the clean-set proof.
Allowing fractional weights only relaxes the exact host.

Run `python verify_quad.py` in this directory with Python 3 and C++17.
The compressed banks use the same exact numerator codec as I103;
proof replay does not use a solver.

The verified banks in this packet cover the following scoped charts:

| Chart | Exact contradictory residual rows |
|---|---:|
| 1 | 20,928 |
| 7 | 6,864 |
| 11 | 936 |
| 13 | 5,568 |
| 15 | 2,976 |
| 16 | 0 (projector empty) |
| 18 | 2,112 |
| 19 | 2,304 |
| 20 | 3,792 |
| 26 | 6,864 |
| 35 | 2,544 |
| 38 | 2,688 |
| **Total** | **57,576** |

All twelve charts force a BASE receiver in the stated I104 frame. The same [shared BASE payment
argument](../fixed/FIXED-TRIPLES.md#one-shared-budget-including-these-base-payments)
applies: it relies on the actual receiver type and the prior optional
neighbors' competitor gates, not on I103 versus I104 stock. This is a
capacity-safe scoped charge, not a no-host assertion, strict surplus,
or an end-to-end Lean proof.


Together with [I103](../fixed/FIXED-TRIPLES.md), this pays the
entire scoped P22, sole-unmarked-ghost branch with at least two
units of old known-stock loss. The [support-only
reduction](../../multi-loss/README.md) leaves just the three support
IDs above; 11 singleton columns, 22 pairs and 16 large columns
give occupancy at least 103. The upper bound is 104, so the two
packets cover every possible occupancy. P21 and the full order-62
theorem remain open.
