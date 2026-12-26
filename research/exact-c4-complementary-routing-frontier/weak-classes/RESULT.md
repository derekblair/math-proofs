# Exact weak-mask class routing without high-high locality

For the mixed C4 scalar ⟨AB,S⟩ with A=M×H1, B=H1×H2, and S the
weak wedge factor M×H2, partition the H2 columns into arbitrary
disjoint classes. Within each weak row x, separate whole classes
C⊆supp(S[x,:]) from the remaining individual entries. Store
the weighted S values in a sparse dictionary; no equality of
weights across a class is needed. The declared support can be
topological, retaining cancellation zeros. Preindex every B row's
weighted neighbors by their class. For each A edge (x,u) and each
whole class C in weak row x, traverse only the B[u,C] bucket. Each
traversed z contributes A[x,u]B[u,z]S[x,z]. All terms are real
marks because the class is complete in that row; every desired
term in a whole class is visited once, including signed summands.
Remaining weak entries have their own separate scalar and may be
sent to full rectangle, high-factor routing, individual dot scans,
or the same procedure on an independently chosen later partition.

The time for the whole-class part, given the weak dictionary, is
up to logs

    |A| + |B| + |S|   # construct routing from the factors
      + F             # query A edge / whole weak class
      + Z             # number of candidate (x,u,z) actually traversed

where F=Σ_x deg_A(x)·#whole_classes(x) and
Z=Σ_(x,u) in supp A Σ_(C whole at x) deg_B(u,C).
The dictionary building pass finds which class is complete using
integer counts in each (row,C) and class cardinalities. The exact
Z is checked in O(F) before doing weighted traversal, using
precomputed bucket lengths. A capped pass aborting after preset
work safely restores the standard fallback without a size promise
or input-weight dependence. If all constraints are fixed before
weighted evaluation, the identity is also a formal polynomial
identity in the original edge weights. This is an ordinary finite
word-RAM dictionary reduction, not a general new set-intersection
backend.

## Escaping the independent dense HH tile obstruction

In the probabilistic all-subset HH spread example, the weak
support classes each have B0 columns and only B0
classes per row (write B0 for the power parameter, not matrix B).
Here each class has exactly B0 columns, the small classes from
the exact weak construction. The weak support has N B0² entries,
all with a unique original weak witness, and F=O(N B0²).
For fixed random A, the expectation of Z over HH with p=B0²/h
is |A|·B0²·p=O((hB0²)·B0²·B0²/h)=O(B0^6).
Weighted terms can be arbitrary since this is a count of visits.
Markov yields Z=O(B0^6 m^ε) with high probability for any fixed
ε>0, compatible with all the same prior Chernoff events.
In fact the bucket visits can be bounded by the full group count
per edge and concentrated more tightly, but are not needed.
Thus the scalar runs within m^(3a+ε) = m^(1.32055053...+ε),
plus weak preprocessing O(m^(1+a/2)), *on that layered family*,
even though every independent HH tile certificate with only
left row pruning charged m^(1+a-o(1)). One can recover all
genuine rainbow cycles at the same cost, since weak witnesses
in this particular family are unique. Unlike the generic
uncolored cycle lister, no monochromatic HH 4-cycles are generated.

This bypass is specifically for the structured weak support
present even in that pseudorandom-high witness, not a universal
bound. For arbitrary S, each singleton class works but F may
rise to m^(1+a), and Z may be larger. Representing S by the
original weak-middle bicliques instead does not give the same
preprocessing: high columns can participate in many bicliques,
so putting each HH edge into all those overlapping routing
buckets can itself cost m^(1+a). A universal gain needs sharing
of this multi-incidence routing or a different exact primitive.
Primary context: generic uncolored cycle listing
[AKLS Theorem 1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSTTCS.2023.25);
mixed scalar origin [WWWY Lemma 4.2](https://theory.stanford.edu/~virgi/fournodes.pdf).
No priority or universal advancement is claimed.
