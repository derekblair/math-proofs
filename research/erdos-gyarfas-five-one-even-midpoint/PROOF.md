# Exactly five lengths: the one-even chamber with midpoint hit

Let N be the order of a smallest counterexample to Erdős–Gyárfás.
Let H be a connected simple graph of order h, dyadic-cycle-free,
with two degree-two terminals and every other degree at least three.
Assume 2h≤N. Write S for the set of all actual simple terminal
path lengths, L=max S, and Δ={L−a:a∈S,a<L}. In the chamber
|S|=5 and (S+2) meets D={4,8,16,...}, we rule out exactly one
positive even deficit. The additional hit follows automatically
when 2h+1<N by the [midpoint repair](../erdos-gyarfas-five-terminal-lengths/PROOF.md).
No claim is made here for the equality chamber with (S+2) free
of dyadic lengths.

The [five-length and saturation results](../erdos-gyarfas-five-all-halfsize/README.md)
give nonadjacent terminals, biconnectivity, connectivity after
terminal deletion, and at most one saturated two-contact component
outside a longest terminal path. The [parity rank theorem](../erdos-gyarfas-five-odd-deficits/RANK_FIVE.md)
bounds the number of contacts per outside component by four when
at most one positive even deficit is available. As before,
each chord and a chosen power ear from every outside component
has a strict positive deficit in Δ. If their span intervals have
pairwise disjoint open interiors, any subset of their deficits is
additively realized by literal route replacements.

## Arithmetic enumeration and gap cap

Let E be the sole positive even deficit. Three mutually disjoint
intervals cannot use an even deficit: two evens already give a second
positive even sum, and one even plus a pair of odds gives two positive
even sums (the sum of the odd pair, and that sum plus E). For all
three odd, their pairwise sums all must equal E, so the three are
the same odd δ, and δ,2δ,3δ must all belong to Δ, with E=2δ.
Four disjoint intervals would give either two evens in the same way,
or four equal odds whose sum is 2E, a second even. Therefore at most
p=3 common open gaps are needed to stab the entire selected family;
use p=3 only when Δ contains such a triple, and p=1 when no two
positive deficits can sum into Δ. The other profiles need at most
p=2. For a fixed d, this deficit group uses one gap when 2d is absent
from Δ, otherwise at most p.

The usual per-gap caps for singleton positive even set are at most
two chords and three selected power ears for a fixed deficit. There
are four positive deficits and each component meets at most four
path vertices, giving L+1≤4p(2×2+4×3)≤192. Because even dyadic
lengths in D never differ by two, the hits in S,S+1,S+2 all use
distinct entries. Test these three, then choose the other two
lengths between 2 and 191 inclusive. Deduplicate. Apply the
old additional two-copy test (2S+1)∩D nonempty, the one-even
condition and the per-spectrum sharpened local incident caps.
This constructs 210,842 raw length profiles and retains 4,581.
The usual gap-support test needs only one contact and the chosen
power pair, so the same simple two-/three-point tree metric test
suffices, independent of the size of a real component. Enumerate
all supported p-element gap sets up to reflection. Any gap set
of size less than p can be padded; support is monotone, so no
fewer-gap solution is lost. This leaves 4,384 length profiles.

For each deficit with 2d outside Δ, use the exact upper bound by
contact unions over interval cliques. Every representative interval
is a chord or a power ear of that deficit, the latter needing at
most two private contacts, or only one if no admissible quartet
deficit matrix contains d. An equal/nested pair is impossible by
the twice-outer-power cycle (an outer chord cannot properly
contain a shorter equal-deficit interval); disjoint/touching
intervals are impossible by 2d. Strictly crossing pairs must pass
the standard even crossing deficit and exact cycle-length checks.
Enumerating all such pairwise-compatible sets and counting distinct
endpoints plus possible private contacts is a safe upper bound.
For the remaining deficits the prior per-gap span caps are used.
This leaves 1,469 profiles for the final cover search.

## Exact representatives and independent audit

The partner kernels enumerate all permitted weighted pairs, triples and
quartets; the only possible two-contact component realizes all five
deficits, and its one stored power ear is the actual condensed path.
For every set of allowed gaps, every actual H contributes a necessary
representative cover; weighted paths and cycles lift literally. Each
path vertex needs at least one non-spine incidence, portals need
exactly one, and every retained candidate is checked for an actual
dyadic cycle or simple terminal path length outside S. Quartet
compression has ≤2 branch vertices, preserves zero stems by contraction,
and retains the chosen power ear in a spanning tree. C++ uses an
explicit visited-vertex set for weighted paths/cycles. A memo key
is the selected item set; it determines the remaining gap possibilities.
Both Python and native versions of the path recursion are available
for spot replay. No actual path outside an allowed weighted set
is ignored just because a shorter offending one was not found.

The complete exact replay rejects every one of the 1,469 profiles
in 203,943 branch states, with zero necessary-cover survivors.
The pure and native path recursions agree on nine profile controls,
three in each permitted gap budget. The independent cap rerun
reproduced the retained domain byte-for-byte. To repeat the entire
audit in a fresh temporary directory:

```sh
sha256sum -c SOURCE.sha256
bash replay.sh 5
```

The peer result excluding zero positive even deficits plus the present
one-even result show that an exactly-five half-size spectrum with the
midpoint hit has at least two positive even deficits. Its general e=2
and e=3 cases, the bare-half-size S+2-miss e=1 case, and the full
conjecture remain open. The verification is not end-to-end Lean.
