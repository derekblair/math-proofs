# Complete disjoint J/J subclass: selected isolated A has size 30

This closes the size-30 class in the disjoint-omission J/J case.
The independent results for cardinalities 16, 31, and at least 48
cover the other disjoint cases. This scope is only a single common
edge with all four exterior arms supporting five marks; it does not
settle other exterior support types, longer common cores, or the full
six-mark graph conjecture. The size is that of the selected lower
profile, not necessarily any original physical arm profile.

The lower role graph and exact hash-pinned input are the same as in
the corresponding size-31 proof. Exchange omitted marks 2/3 with
their arms, and independently common marks 4/5, to normalize isolated
role A. Enumerate the full product of the hard C and D domains,
so each A--C and A--D relation must be nondominated in the computed
paired sense and offer no affine-good edge. Exactly 168 canonical
size-30 A rows have nonempty domains. This exhausts 652,432,727
A/C/D triples, with no reliance on cuts or a candidate B list.

For each triple take the inverse-L right endpoint Q exactly:
Q = (C xor sigma D) union (sigma C xor D).
Since the left endpoint is A xor sigma B, for each load a in A
take the marker-1 slice of Q at a[1], and translate it by the
remaining loads of a. Its union is the exact set of all matchable
B codes. On 652,168,069 triples all 256 codes match; in another
261,645 the complement is smaller than 16. Every lower B profile
has at least 16 distinct loads, which the checker verifies.

For the last 3,013 triples, return to the old B palette and use
tau invariance of a genuine B profile to close the available set
under tau. On 2,329 triples the smaller-than-16 complement rule
then applies. On the other 684, at least one marked coordinate
has no remaining old B or C color occurrence, whereas every lower
B profile contains both of these at every mark. This property is
explicitly checked for every literal lower profile. There is no
fallback on a candidate B domain and no remaining failure.

The direct 1024-position physical-fork oracle independently checks
all 256 B-code decisions on the 3,013 deepest triples plus the first
triple of each size-30 A row, 814,336 exact comparisons. The optional
independent Python device verifies the earlier 609,133,242,600
graph-projected ordered quartets in the two-swap normalization,
or 1,154,416,034,491 with only the common-label swap. These are
counts of the earlier conservative graph search space, not actual
constructed trees or independently iterated quartets.

Run `./replay.sh ROOTED_PROFILE_CATALOGUE [HASHED_CACHE]` with
C++20 and Lean 4.27. With no cache the known exact lower graph
is regenerated from the verified rooted catalogue; either option
verifies byte hashes. Ordinary Lean checks include the pigeonhole
rule, two-orientation palette algebra, invariant tau closure and
the literal inverse controls. The outer finite computation is C++,
not a single kernel-elaborated theorem of all graph instances.
