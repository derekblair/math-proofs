# Six-label shaft compression with a protected anchor

**Scope.** If the separate ten-cherry and 72-protected-position reductions
permit a robust no-flow example, one exists on at most **1,208** physical
vertices. This is a conditional witness bound, not an exhaustive search
or a proof that there is or is not a counterexample.

Use the marked quotient's robust certificate subgraph that keeps the full
interior tree, all cherry pendants, and at most 72 other pendant edges, as
in the separate nine-gap packet. Call a shaft position protected if the
certificate uses its pendant. A certificate is unchanged, up to
degree-two subdivision, if we replace an arbitrary contiguous block by
another word and can inject the sequence of protected labels of the old
block into the new as a subsequence. Mark those matching positions
protected and use their new pendant edges in the certificate. This
includes arbitrary moves of one old protected position to a matching
occurrence of its label, with all other positions in the new block left
unprotected. Terminal cut values agree because after suppression the two
certificate multigraphs are isomorphic, preserving all labelled
vertices, including the interface to the exterior. This argument needs
the ordered subsequence, not only equality of counts or label sets.

In addition require a new block's exact colour transfer relation to be
a subset of the old one. This relation records incoming and outgoing
hue and load XOR at every label. At a vertex with incoming hue c and
pendant mark a, any distinct nonzero outgoing hue d is allowed, adding
c^d in the a coordinate. We may normalize the incoming hue to 1 by
common palette symmetry. Inclusion then permits *every* new flow to
restore the literal old segment at the required two boundary hues and
all required loads. Thus both robustness and the no-flow condition
survive shortening a block.

Independently enumerate all irreducible normalized words with at most
one anchor, where a rule replaces a block by any strictly shorter word
of length at most four on its support, subject to exact transfer
inclusion and protected subsequence. Every replacement word is tried:
alphabet is the actual support of the block, and lengths include zero
through four, excluding lengths not strictly shorter than the block.
The normal form orders names by first occurrence, which does not
change either test. For each survivor, append one letter (existing or
next new, at most six) and choose whether it is protected if the anchor
count allows. Check every new suffix of length at least two: any
earlier block was already tested. The two independent complete censuses
agree at each length, split by exact number of anchors. There are no
zero-anchor survivors at length ten, and no survivors of either type
at length twelve. Therefore a fully irreducible interval with no
anchor has length at most nine; one with one anchor has at most eleven.
There is no upper limit on old lengths: any longer irreducible word
would have an irreducible prefix of the forbidden length.

Repeatedly shorten any shaft block with at most one anchor to one
suitable replacement until none apply. Globally this terminates by
strictly decreasing physical vertex count and never changes the
number of protected positions. On each resulting shaft, number its
p protected positions from one. Use positions 2,4,... as standalone
separators. For even p=2r this gives r one-anchor intervals and a
final zero-anchor gap, plus r separators; its length is at most
11r+r+9=6p+9. For odd p=2r+1 there are r+1 one-anchor intervals and r
separators, giving at most 11(r+1)+r≤6p+9. This includes p=0.
The sum over at most seventeen shafts is at most 6*72+9*17; add
eighteen original junctions. A physical cubic tree has twice as many
total vertices as internal vertices, plus two. This proves 1,208.

## Replay

The first executable uses a dynamic XOR transfer recurrence and checks
only two outgoing hues using the palette permutation fixing 1. The
second runs a literal depth-first enumeration of every proper hue walk
and retains all three outgoing hues, and separately normalizes and
enumerates test words and anchored suffixes. The two regenerate the
same census. Ordinary Lean verifies the parity split arithmetic and
the final numerical bound, not the full anchored finite census or
the graph proof. The nine-gap packet separately checks its own broader
set of original unanchored literal rules and census via ordinary Lean.
