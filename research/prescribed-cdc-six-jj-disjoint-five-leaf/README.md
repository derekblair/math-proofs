# Disjoint-omission J/J: every arm contains a five-leaf stencil

A local exact subclass of the robust six-mark marked-tree problem.
At both ends of one common Helly edge the arms have five-support
thin profiles, and their two respective omitted pairs are disjoint.
Assume each of the four actual profiles contains at least one
literal five-leaf profile with all five marks distinct, normalized
at the stem. The lower stencil need not be the actual mark-tree.

There are 105 rooted unordered full binary shapes with five distinct
labelled leaves. The independent Python checker constructs them directly,
recovers 105 distinct exact load bitmaps, each of size 16, and confirms
that they are precisely the catalogue's cardinal-16 full-support thin
profiles and their literal permutations. Of 3,257 canonical thin
five-support profiles in the catalogue, 2,840 contain at least one
of the 105 literal stencils. This count is of rows, not of real-world
frequency or of topological tree classes.

Put the four missing marks in the order 0,1 at the first common-edge end
and 2,3 at the other. For each possible pair of stencils at each end,
construct the full actual 1,024-candidate endpoint profile in both
palette orientations. Every one of 105^4 = 121,550,625 ordered
four-arm choices matches. No cut assumption is used by this subclass
enumeration. Containment of stencils in actual profiles and monotonicity
of exact fork unions lift the matching color to the actual arms.

This does not settle disjoint-omission J/J when an arm contains none of
the indicated stencils; in particular it is not a proof of the full
six-mark problem. Ordinary Lean verifies the coordinate recodings
behind the exact fork equality, not the exhaustive C++ run.

Reproduce with `./replay.sh /path/to/verified/profiles.txt` using
GNU C++20, Python 3 and Lean 4.27. The previously verified catalogue
is supplied separately and SHA-256 pinned, with only source packaged.
