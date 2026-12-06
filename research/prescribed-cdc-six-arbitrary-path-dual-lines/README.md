# Carrying two full line directions along a marked tree

This is a sufficient contact criterion, not a statement that every
six-mark quotient has a flow. Fix a stem color A in the Klein four
group. Write a leaf-load profile as (high,low) words. A full H line
fixes the low word and allows every even variation in the high word;
a full V line fixes the high word and allows every even low variation.
A normalized local profile consists of words of one fixed stem total.

Choose a path in the trivalent marked tree between two junctions.
At each interior junction, the rooted profile carried from the first
junction forks with the profile of the one off-path arm. This arm
is nonempty as a profile: the rooted tree before any terminal-load
condition admits an ordinary nonzero fork assignment, by choosing
two distinct child colors complementary to the prescribed stem.
In one normalized palette orientation, the carried profile is
recoded by L=(A B), and the other profile by R=(A C B). One may
take either arm as carried because the alternative orientation
conjugates both by the B/C swap.

Fix one point of the off-path profile. Taking all carried points
then yields a translated L-image as a subset of the new profile.
The recoding L swaps high and low. A translated H is therefore
a V, and a translated V is an H, with the same set of even
variations. With both lines present both survive each fork and
hence any finite path. No assumption is made on support or
richness of intermediate off-path branches.

At the opposite junction, compare the carried profile to the
opposite profile across the last stem of the path. Full high
projection meets any carried V: choose a point with the line's
fixed high word and note that the low-word difference has even
parity since stem totals agree. Full low projection similarly
meets a carried H. Matching these load words gives a flow over
the complete quotient.

In particular, for six marks, an endpoint with an old five-arm
H paired with a nonmono companion containing its missing mark
has full six-support H and V by the earlier two promotions. A
different endpoint with either old five-H or old five-V with
the corresponding nonmono companion has full high projection.
Thus such endpoints cannot occur together in a noflow instance,
even when the common core is longer than one edge or branches
off the connecting path. This last implication depends on the
old line-promotion and supported-nonstem lemmas, not on the
one-edge exhaustive catalogues.

Ordinary Lean checks translated line swapping, the arbitrary-list
induction, and the low/high contact lemmas abstracted from the even
predicate. The independent Python test checks exact profile sets
in 320 synthetic six-coordinate paths with 2,624 individual forks.
A literal synthetic negative control shows that with only a single
initial H, crossing one fixed off-path point can give only V and
miss a full low projection. These controls are not claimed physical
marked-tree counterexamples.
