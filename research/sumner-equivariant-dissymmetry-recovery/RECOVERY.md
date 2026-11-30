# Verified before cloud executor reset

Three incremental kernel commands passed before the environment reset:

* DissymmetryMarks.lean: dissymmetryMarks, expandMark_natural,
  dissymmetryMarks_inverse_natural, central_dart_receipts.
* DissymmetryQuotient.lean: classDissymmetry, classDissymmetry_reversal,
  classDissymmetry_card, fixedClassDissymmetry_card.
* DissymmetryCardinal.lean: orientedDissymmetry, orientedDissymmetry_card,
  orientedDissymmetry_reversal, orientedFixedDissymmetry_card.

Each declaration's reported axioms were precisely propext, Classical.choice,
and Quot.sound. All three command exits were 0. The executor disconnected
on attempting to assemble a clean archive; the restored cloud filesystem
predated the entire run and does not contain the pinned Mathlib workspace,
Lean executable, or the source files. Recovered code has not been replayed.

Proof design: let CentralDart d mean both endpoints survive synchronous
peeling; let VertexDart d mean that d is toward the whole center or CentralDart d.
Define the inverse raw map Option Dart -> (V + Edge): plain goes to the
unique CenterMark (the single center vertex or unordered central edge),
a VertexDart goes to its tail vertex, and every other dart goes to its
underlying unordered edge. This latter dart is always the unique direction
away from the center. Injectivity for vertex darts follows from unique
toward neighbor outside the center, adjacency and cardinal <=2 inside it;
injectivity for away-darts uses Mathlib dart_edge_eq_iff plus the fact every
edge has at least one vertex dart. No dart maps to the center mark. For
surjectivity a noncenter vertex gets its toward dart, a bicenter endpoint
gets its central dart, and a noncentral edge gets the away dart. A dart and
its opposite can both be vertex darts only if central. Natural under graph
isomorphisms by CenterStep.toward_iso and peeledCenters_iso, and natural
in both directions. The special-case theorem states that for a central
dart d the marks of its two vertices map to some d and some d.symm and the
edge mark maps to none.

Lift the inverse and forward maps by Quot.lift with relations given by
existence of a directed isomorphism preserving the mark. Both inverse
identities reduce to the raw equivalence on representatives. Reversal
changes only the arcs, leaving G, the external marks and the center maps
definitionally unchanged. Split Quot of Sum into Sum of Quot using the
absence of cross-tag relations; likewise split Quot of (T, Option(T.Dart))
into plain and externally marked Quot types. This gives
  PlainClasses + ExternalClasses ≃ VertexClasses + EdgeClasses.
Finiteness of OrientedTree over finite V follows from an injective map into
(V -> V -> Bool): the arc truth table determines both the arcs and their
symmetrized graph. Dependent mark spaces and quotients are finite. Apply
Nat.card_congr and Nat.card_sum for the actual additive identity. Restrict
the equivalence to reversal-fixed points using equivariance, split fixed
points under Sum.map, then apply the same card lemmas for the fixed identity.

This is exactly the dissymmetry structural/cardinality step, not the
order-14 numerical count. Remaining: actual rooted count recurrence,
ordered rooted product for ordinary edge and external dart terms, exact
extraction of reversing witnesses from quotient fixed equality, and the
finite reversal orbit cardinal formula.
