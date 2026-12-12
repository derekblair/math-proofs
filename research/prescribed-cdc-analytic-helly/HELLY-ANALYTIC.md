# Analytical gluing of rich rooted profiles at a common mark center

At an internal trivalent vertex, suppose every marked group occurs in
at least two of the three rooted arms. (For example, this follows if
the vertex belongs to every label's leaf-spanning Steiner subtree.)
Let S_i be the arm's marked support and s_i its stem color. The
three stem colors are the three distinct nonzero elements of F2².
For a label set S, write E_S for the even binary vectors supported in S.

A full vertical column in an arm's normalized profile gives a
translate of s_i·E_{S_i} in its attainable actual loads, since
the A-coordinate can vary through all even supported vectors.
A full horizontal row gives a translate of u_i·E_{S_i} for
either nonstem color u_i: the explicit row gives one direction,
and its tau-diagonal gives the other. Full H or V is meant
relative to the arm's OWN SUPPORT, not to the entire mark set
unless the arm contains every label. Every chosen affine line
has base load with total s_i.

## At least one label in all three arms

Suppose all three arms provide at least one such affine family,
and their three palette variation directions u_i can be chosen
distinctly. Let g≥1 be the number of labels occurring in all
three arms, and k the full number of labels. Consider the linear
map from ⊕ E_{S_i} taking x_i to Σ u_i x_i. Its domain has dimension
Σ(|S_i|−1)=2k+g−3. At labels appearing in exactly two arms, their
distinct palette directions are independent, so both scalar
coefficients in a kernel vector must be zero. At each triple
label all three coefficients must agree, since u_1+u_2+u_3=0.
The common scalars have a single parity constraint, so kernel
dimension is g−1. The image has dimension 2k−2, the entire
balanced-load space. The actual sum of the chosen bases is
balanced since s_1+s_2+s_3=0. Thus some variation cancels it,
constructing a nowhere-zero flow on the quotient.

Distinct choices are possible except when exactly one arm is
H-only and the other two are V-only. An arm with both offers all
three choices. If there are two H-only arms and a V-only one,
choose the two H directions by swapping those arms' own stems.
If all three are H-only, use either cyclic derangement. In the
one-H/two-V exception, if one V arm supports ALL labels, use
the H variation direction of the OTHER V arm. The two duplicated-
direction supports together cover all labels and share the triple
label, so their even-vector spaces span the full E. The independent
direction of the full V arm also spans E, again giving a flow.

## No label in all three arms: all-three-H still suffices

Suppose instead each label appears in exactly two arms. For
distinct u_i the variation map above has trivial kernel
and rank 2k−3, so its image has codimension one among
balanced loads. For any balanced load z, at each label appearing
in arms i and j take the two coefficients in basis (u_i,u_j).
Let E_i(z) be the XOR of the i coefficients at all labels in its
support. Balance gives Σ u_i E_i(z)=0, so the three parities are
equal. The load belongs to the variation image exactly when that
common parity is zero. There is not a general automatic parity
cancellation claim for all other profile types.

If each arm offers a complete H row, its row and tau-diagonal
share the actual p=0 base point; its loads therefore have ONLY
that arm's stem color s_i at selected marks. Write the load as
s_i b_i, where b_i is supported on the arm and has ODD sum.
It is essential that the H row is complete over the arm's own
support: this makes p=0 available, and tau fixes that point.
Use the same summed base load z=Σ s_i b_i for both cyclic
derangements u_i=s_(i+1) and u_i=s_(i−1), with cyclic indices.
For a label in arms i,j, the arm-i coefficient of its base load
s_i b_i+s_j b_j differs by b_i between the two derangements.
It is enough to check i=1 and j=2,3, setting stems to (A,B,C):
on pattern 12 the two coefficients are b_1+b_2 and b_2;
on pattern 13 they are b_3 and b_1+b_3. The other arms follow
by cyclic relabeling. These are the two ordinary Lean finite
identities in Parity.lean.

Hence the E_i obstruction parities for the two choices differ
by sum(b_i)=1. Exactly one parity vanishes; choose that palette
direction assignment and cancel the base. Thus three complete
H rows suffice for every common center, including g=0.
No hypothesis of edge-cut robustness is needed in these
analytical gluing cases, and neither arbitrary Helly centers
nor every six-mark quotient is settled by this packet.

Run ./replay.sh for independent small incidence-space rank checks
and literal parity tests. The finite per-label identities are
ordinary Lean; the graph and dimension proofs are written.
