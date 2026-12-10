# Exhaustive six-case facet decoder for marker 55

Scope: the W16/B12 5/7 focal-c9 marker 55 only. The initial symmetry
packet (SHA256 3772b3c9e9aa9807bb7b857fb1b989de40608c985e7bb58d17e184dfe96f9d4c)
and remaining crossing packet (SHA256
428b8b60a09c523c1a674a523ad3f816a4fed2e166a133bee8c0d29e26d2f35b)
jointly account for all 78,456 raw crossing permutations after
the independent (3,2,2) exclusion. Six eligible crossing representatives
remain; 144 eligible crossing systems lift from these. Their complete
literal lists are embedded in the archived exact crossing log.

For each C let D=dC be the XOR of the two facet square sets. They
together have 32 incidences, so they must have exactly
u=(32−|D|)/2 common squares, necessarily outside D. Define F0 to be
the lower facet square set; the upper facet is then F0 XOR D.
All legal F0 satisfy the existing Q7 binary affine decoder equations
(cocycle rows and exact diagonal degree rows). The equation model is
the same as the previously audited ID82 u4 archive, SHA256
29c879fea5aae1187b8e835bfa3d036adb20d585264c69fcf3f89ca2839b988f.
The independent control here rebuilds all 672 columns by adding
literal cube-face row incidence and vertex-diagonal degree incidence.
It also independently evaluates the target bit at each projected
vertex via marker contributions and literal crossing degree.

Row-reduce the target and each outside column modulo the span of
the D columns, keeping preimages and inside kernel. An overlap set
is possible if and only if its reduced column XOR equals the
reduced target. Cases u=1 or 2 are literal exhaustive combinations,
cross-checked with the prior sparse decoder. For u=4 cache all
outside pair XORs and query the unique split (i,j),(k,l) with
i<j<k<l. Both the bounded-positive and hit-cap branches are checked
on tiny literal systems; any cap is reported distinctly and is
not counted as an exact empty decode. Work ceiling 220,000 pair
records per case, maximum 100 returned overlap sets, and inside
kernel dimension at most 10 before any extension; no cap fires.

In order: two u1 inputs (642 outside singletons each), three u2
inputs (207,046 distinct indices pairs each), and one u4 input
(209,628 pairs, all pair keys distinct), all complete with zero
outside solutions and zero inside kernel. Consequently no lower
facet exists for any eligible crossing. Lifting by the proven
automorphism action closes marker 55 entirely under the stated
slice. No terminal cardinality test is needed, and no claim is
made for any other marker or the unrestricted Q8 problem.
