# Three protected positions per shaft block: a conditional 828-vertex kernel

This improves the earlier conditional 950-vertex bound. Use the same
setup and the same hypotheses: a robust six-mark no-flow instance, if
one exists, has a monochromatic-cherry-free representative with at most
ten mixed cherries. That reduction and the 70-protected-position cut
certificate are not re-proved here. The resulting suppressed spine has
at most 18 junctions and 17 shafts.

As in the 950-vertex packet, a contiguous shaft block may be replaced
by a strictly shorter word whose ordered protected label subsequence
is the same and whose full six-load and outgoing-hue transfer relation
is included in the old word's relation, normalizing incoming hue to 1.
For cut robustness the two certificate portions become isomorphic
after suppression of all unprotected vertices. For coloring the
inclusion has the direction needed to lift a coloring of the shorter
tree back to a coloring of the longer one. The operation can therefore
continue until no admissible shortening remains.

Two independent exact enumerators now permit candidates of length at
most six and generate all marked words with up to THREE protected
positions. Both use first-occurrence renaming for the original block
and test prospective replacement words on its labels against all
outgoing-hue and six-load tuples. The literal DFS producer checks
protected subsequence and packed bitset inclusion. The separate
layered dynamic program indexes candidates by their protected word,
deduplicates load states after each hue transition, and uses sorted
set inclusion. On an appended letter only suffixes can newly
compress, since prefixes were checked already; a contiguous block of
length one cannot shrink to empty because its end hues differ.
All surviving words at each length, including every assignment of
protected positions, are counted in THREE.log. The greatest surviving
lengths for exactly 0,1,2,3 protected positions are 9,11,12,13. No word
survives at length fourteen, which by prefix inheritance excludes
every longer irreducible word with at most three protected positions.

Partition an irreducible shaft with p=4q+r protected positions at
each fourth protected vertex; keep that separator as one singleton.
The q earlier intervals have exactly three protected positions and
length at most 13, so with separators their total is at most 14q.
The last interval adds at most 9,11,12,13 for r=0,1,2,3 respectively,
in every case at most 9+2r. Sum over the at most seventeen shafts.
Let Q and R be the sums of the quotients and remainders. Then
4Q+R ≤ 70, so 14Q+2R = 6Q+2(4Q+R) ≤ 6·17+2·70 = 242.
There are at most 242+9·17=395 shaft positions and 18 junctions.
A physical cubic tree with 413 internal vertices has 828 vertices
in all. No assumption about how the seventy protected positions
are distributed among the shafts is used.

Run `LEAN=/path/to/lean bash replay.sh`. The independent exact
C++ censuses may take several minutes. Ordinary Lean checks the
counting and arithmetic, not the external finite census or the
underlying graph reductions end to end. No search through all
828-vertex trees or resolution of the conjecture is claimed.
