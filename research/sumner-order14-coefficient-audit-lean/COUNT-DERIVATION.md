# Independent order-14 count from tree dissymmetry

Let A(z)=sum a_n z^n count oriented (unlabelled) trees with a
distinguished vertex, before identifying global reversal. At a root the
children are a multiset of signed rooted trees. There are 2 a_k
distinct size-k child types, so

    A(z) = z product_{k≥1} (1-z^k)^(-2 a_k).

Each a_k is available before its own factor is added because later
factors start at degree k. Truncate and convolve to compute exact
coefficients. The kernel controls use the integer multiplicative
binomial recurrence for the multiset coefficients.

For completeness, the tree dissymmetry accounting is equivariant
under simultaneous reversal of all arrows. Temporarily distinguish
a vertex, an undirected edge, or a dart (directed edge of the underlying
undirected tree, whose direction is independent of the existing arrow).
The geometric center of a tree is a vertex or an edge. Map the
distinguished central vertex/edge to the unrooted object. Map any
other distinguished vertex to the dart toward the center; if the
center is an edge and the vertex is one of its endpoints, this
uses that central edge. Map any noncentral distinguished edge to
its dart pointing away from the center. Each noncentral edge
gives one dart of each kind, and both darts of a central edge
come from its two endpoints. The mapping and inverse depend only
on the underlying tree. Consequently V+E is equivariantly
bijective to U+D, where V, E, U, D are the vertex-rooted,
edge-rooted, unrooted and dart-rooted classes.

An oriented edge-rooted tree is a tail/head ordered pair of rooted
oriented trees, counted by A². Marking a dart gives an independent
binary choice, so D is counted by 2A². Thus U=A−A². The size-14
coefficient is 10,598,452.

To count global-reversal fixed points, take fixed points in the
equivariant identity. A vertex-rooted fixed object has matching
multiplicities of opposite-sign reversed child pairs, so its size
is odd (one root + even total child order). A distinguished dart
cannot be fixed because reversing the arrows switches whether the
actual arrow agrees with that distinguished dart. For edge-rooted
objects reversal swaps the two component roles and reverses both
components, so a fixed class of even size n consists of any rooted
class of size n/2 and its reversal on the other side. Hence at
order 14 there are a_7=2,058 unrooted classes fixed by reversal.
Burnside for the involution gives
(10,598,452+2,058)/2=5,300,255.

The Lean code kernel-verifies the finite coefficient arithmetic
only (ordinary decide, no native_decide). The center/dissymmetry
and generating function argument is written mathematical input,
not a Lean census proof or a tournament embedding proof.
