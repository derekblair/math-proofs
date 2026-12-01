# Unrestricted max-nine projective B2 elimination

In a finite simple connected cubic core with a polyhedral cellular
embedding in the projective plane and facial degrees 5–9, arbitrary
partial triangle truncation has an 8-, 16- or 32-cycle if a heptagon
has exactly two marked vertices. There is no bound on how many
large faces meet any nonagon. This is an exact selected-patch
result, not the full max-nine theorem or a Lean formalization.

Assume no such cycle. The unrestricted double-edge result
(Peter-EG-Max9-Unrestricted-Pentagon-Palette, SHA256
eaf1a344d9fe18a06817a756573eec529368d10d75f66d6500550fd30fdb6603)
excludes adjacent marks on this heptagon. The four mixed
edge neighbors thus form two pairs of distinct selected
faces, each pair with a known actual marked center corner.
The maximal-nine pair palette gives possible mixed partners
P1/B4/O3/N2/N3. At a known marked corner the two neighbors
must be all P1 or all high (everything else), since P1
cannot contact high. These classes must also agree across
the two marked corners. If the cyclic mark distance is two,
the inner neighbors of the two marks touch each other;
if it is three, the intermediate ordinary-edge neighbor
must contact both B2 and P1 by ordinary edges and is
P0/H0, neither of which meets high. This uses only the
pair mark palette and true corner geometry. All P1
is the previously checked max-eight branch, which uses the
selected P1 faces and only minimum exterior size five,
so applies unchanged with arbitrarily many large neighbors.

In the all-high branch select B2 and the four mixed
neighboring faces. Put them in cyclic order 1,2,3,4
at the center with pairs 1–2 and 3–4; the center is
label 0. There are four optional cross edges between
the two pairs, with no restrictions at a selected N2
or N3. The two mandatory actual dual facets are (0,1,2)
and (0,3,4). Clip a regular neighborhood of this connected
embedded skeleton and cap its boundary circles. Its Euler
characteristic is one or two, since the sum of Euler
characteristics of omitted components is at most their total
number of boundary circles. For each optional edge pattern,
include all multisets of outside boundary walks with the
correct edge multiplicities and actual cyclic vertex links.
At a degree-two selected vertex, its unique unordered angle
occurs twice; at the center the selected link order is
1,2,3,4 up to reversal. No bridge reversals are needed since
minimum selected degree is two. There are 48 labeled
capped-outside patterns. They may overcount actual
embeddings, which only strengthens the exclusion.

Use the four dihedral relabelings of these four cyclic
seats that preserve the unordered pair set {{1,2},{3,4}}.
Both marked corners are selected and have the same mark,
so swapping the pairs or reversing their order changes
only labels. Choose the least shape description in its
orbit (optional-edge set and normalized outside walks),
then the least high type word under the shape stabilizer.
Replay all optional filled triangles, all positive
gap compositions, and exact mark distributions for every
selected representative. Mandatory actual corners give
zero gaps; an unfilled angle has a positive primal gap.
Since the ambient graph is cubic, any common vertex of
two selected faces lies on their unique common edge,
so there are no additional unknown vertex identifications.
An actual triple corner is exactly one selected filled
facet. Thus all actual local configurations are included.

For each candidate primal patch, enumerate all simple
cycles of length at most 32 and assign exact marks to
the four rim faces with the two known center marks.
Both orientations of a cycle give the same vertex set
and length and may be identified. For every marked
cycle length d and mark count m, the possible lift
lengths are precisely [d+m,d+2m]. Of 1,425,081 primal
patch rows and 853,567,998 compatible mark choices,
all contain an 8-, 16- or 32-liftable cycle. This
excludes the separated case and finishes the result.
