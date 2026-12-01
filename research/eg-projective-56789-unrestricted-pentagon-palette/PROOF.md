# Unrestricted max-nine projective pentagon palette

For arbitrary partial triangle truncations of a finite simple
connected cubic graph with a polyhedral cellular projective
embedding and faces of size 5–9, a counterexample to existence of
an 8-, 16- or 32-cycle cannot contain a pentagon with four or five
marked corners, a hexagon with three marks and a doubly-marked
edge, or a heptagon with two marks on the same edge. There is **no**
bound on larger-neighbor counts in this reduction. This is
not a closure of the max-nine family or Lean formalization.

## Finite covers

For a core cycle length d with m marked vertices the lift
length interval is [d+m,d+2m]. Mark palettes and checks for
N8/N9 are from the earlier proved unconditional analysis:
N9 has no neighbor type, and the forced N8 rim of consecutive
doubled edge seats creates an overfull eight-vertex dual
subgraph. For adjacent distinct faces their unique shared
edge ensures a simple union perimeter; apply the pair palette
using its mark count.

A pentagon with four or five marks can touch only B4/O3/N2/N3.
The three consecutive doubled edges of P4 touch N3. In either
case the five-center-facet dual wheel is known, and the selected
rim faces have arbitrary extra chords. Start from the complete
57 outside incidence families of the labeled wheel. This cover
follows by retaining the selected rim graph plus center and
capping its regular neighborhood. Cap Euler is one or two,
since cap only increases the ambient Euler characteristic.
With k rim chords there are k or k+1 outside face walks,
each of minimum length three: the degree at all rim vertices
is at least three, so no immediate reversal. Include all
walks obeying the exact edge multiplicities and one-cycle
vertex links; this can overcount but cannot omit an embedding.

The five center triangles are known actual facets. Triangular
outside walks may or may not be actual. Every other angle
requires a positive primal perimeter gap so all
positive-length compositions of each face surplus are
tested. No other identifications are possible: by cubicity
two selected faces sharing a corner share an edge there,
and by polyhedrality their intersection is exactly that edge.
All selected marks are placed and all simple cycles are
checked. For P4 fix its single unmarked corner by rotation
and retain every labeled chord family. There are 148,777
primal patch rows and 70,655,974 compatible mark masks,
none survives.

In P5 all center marks are equal. Use the full dihedral
group of the five rim seats (cyclic rotations and reversal)
to choose the lexicographically least pair (chord set,
normalized multiset of outside boundary walks). Each walk
normalizes by cyclic rotation and traversal reversal;
the group action only changes seat labels, preserving the
actual prism/corner reconstruction. For each chosen family
choose the least rim type word under its stabilizer; all
possible gap lengths, optional fills and mark placements
are still enumerated, so no geometric equivalence assumption
beyond relabeling is made. This leaves 487,188 primal patch
rows and 24,773,235 mark masks, none survives. All chord
patterns are allowed, including chords at nonagon seats.

## Doubled H3 and B2 edges

When P4/P5 are absent, any double edge of H3/B2 touches N3.
The pair-edge actual flanks are checked with an induced
dual diamond allowing the optional flank chord. The prior
two-rung check is replayed here: any surviving patch has
two nonadjacent N2 flanks, one double N3–N2 edge and one
mixed edge. The far corner of the double rung has a new actual
third face. Its possibilities at that marked corner are
H3/H4/B2/B3/B4/O1/O2/O3/N1/N2/N3, with the zero-mark cases
unavailable. No quota is imposed. The two given outward
edges at the far endpoint specify its known contacts to old
faces. Enumerate all optional shared edges with the other old
faces, face order and orientation, and positive primal gaps
except at equal consecutive shared endpoints. Outside gap
interiors contain only new vertices, because cubicity requires
any additional common vertex to be on a shared edge. With
all exact mark counts and pair checks there are 160,008
extension masks and no survivor. The fully separated H3/B2
cases are not claimed without a larger-neighbor restriction.

### Independent smaller orbit audit

For zero or one chosen chord we ran both the unquotiented
labeled enumeration and the dihedral-orbit enumeration weighted
by the region-family orbit size times the rim-word stabilizer
orbit size. This weight counts distinct labeled pairs; every
pair has the same number of gap/color rows by the explicit
seat relabeling bijection. Exact totals agree in each chord
count: zero chords 1,024 rows and 712,544 masks, one chord
108,160 rows and 26,668,920 masks. In both instances no mask
survives. This independently checks both the direction of
the seat relabeling and the way stabilizers are used, not just
whether the final yes/no program output happened to agree.
