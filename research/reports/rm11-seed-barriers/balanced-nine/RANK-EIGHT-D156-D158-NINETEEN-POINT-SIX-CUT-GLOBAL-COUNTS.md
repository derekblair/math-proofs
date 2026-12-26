# Global cut counts exclude two of the four six-point shapes

In the nineteen-point branch, suppose the minimum short side is six. Every six-point short side is either an affine basis (rank five) or a rank-four set with exactly one four-site affine dependence. Rank three and a rank-four six-site dependence are impossible. The opposite thirteen-point side has only 179 surviving normalized unsigned representatives from the 13,201 chart census. This holds at both remaining half-distances. The signed local replays are separate, and no half-distance or Lean proof is claimed.

Split the spectrum by the chosen direction. The opposite side has full affine rank seven: otherwise a nonconstant form constant on it can be lifted to give a short side of at most three. For any of the 127 nonzero tangent forms, let n be the shorter count on the thirteen sites and s the shorter count on the six sites. The two extensions to ambient forms give folded counts of n+s and n+6−s (folding x to min(x,19−x)). Their ordering may reverse but their multiset does not change. If both counts are at least six, n must be at least three. If n=3, then s=3. For n=4 allow s=2,3; for n=5 allow s=1,2,3; for n=6 allow s=0,1,2,3.

The parity of s is the evaluation of the tangent form on the XOR of the six sites. Try all 128 XOR values, and group forms by n and that parity. With parity fixed, there are only three independent choices to count: choose s=1 rather than 3 for odd n=5; choose s=0 rather than 2 for even n=6; choose s=1 rather than 3 for odd n=6. Call their counts X,Y,Z. Their respective changes to the ambient vector of cut counts (sizes 6,7,8,9) are (1,0,−2,1), (1,1,−1,−1), and (0,1,1,−2). The chosen vertical split contributes one additional six-cut. Use the [9 and 7 ambient profiles already certified to remain](RANK-EIGHT-D156-D158-NINETEEN-POINT-NEAREST-WORD.md). The six-site second moment gives 732 across the nonzero tangent forms.

To preserve the actual six-site geometry, require its own counts at sizes (0,1,2,3). The normalized affine basis plus up to two extra points gives exactly these four possibilities:
- Rank 3: (15,0,48,64).
- Rank 4 with a four-site dependence: (7,16,56,48).
- Rank 4 with a six-site dependence: (7,0,120,0).
- Rank 5: (3,24,60,40).

The zero-size count is Y. The one-size count is X+Z. If the required changes to the first two ambient components are j and k, then X=j−Y and Z=k−Y: there is no approximation or signed search in this check. The two-size count is the number of even tangent forms with n≥4 minus Y. These identities exactly couple the three counts to the ambient and small-side profiles, without assuming the remaining count patterns extend to actual six-site sets.

The basis-exchange census and this coupling retain only the second and fourth rows in the list, across 179 unsigned charts in each distance. On the rank-four row, normalizing the affine-basis signs shows centered weights 72 and 96; weights 48 and 120 were the eliminated six-site dependence type. The rank-five row retains centered weight 84 and the [exceptional quadratic phase](RANK-EIGHT-D156-D158-NINETEEN-POINT-SIX-CUT-PHASE.md). The signed survivors still need to be checked.

Replay from this directory: `bash w136-m19-verify-coupling-1935.sh` with a C++20 compiler.
