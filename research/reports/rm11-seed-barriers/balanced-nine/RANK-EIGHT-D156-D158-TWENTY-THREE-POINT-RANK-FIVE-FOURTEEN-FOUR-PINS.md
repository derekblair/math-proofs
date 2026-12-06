# Four phase-support corrections are also impossible at fourteen

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), an affine-basis six-cut with fourteen local corrections cannot have exactly four on the Walsh-support half of its quadratic phase. Both distances are covered by exact finite replays. This complements the [two-correction exclusion](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-RANK-FIVE-FOURTEEN-TWO-PINS.md). Larger phase-support counts and the original problem remain open here. No Lean claim is made.

## Transverse radical

Use the normalized frequency hull H of the six affine-basis sites. The quadratic phase differs from the ordinary phase by the indicator of H. As in the two-correction case, the XOR of the four distinguished sites is the indicator's polar matrix applied to the radical. For a radical transverse to H this is the seventh axis after normalization, and the distinguished half has sixth bit zero. Project onto the first five spatial coordinates. The four projected positions have zero XOR. A repeated position would force two repeated positions; their two full pairs would have XOR zero instead of the required seventh axis. Thus the projections are distinct and form an affine plane. Their seventh bits have odd parity. A seventh-bit affine shear of the projected plane can change any even-parity pattern, so normalize the odd pattern to a single one at the last position.

There are 1,240 projected planes. The nonzero spatial cosets prescribe their signs, and the zero cosets allow either sign. The signed basis permutations reduce 3,950 signed charts to 42. The same suffix-interval and exact lift checks as in the twelve-correction case give 6,542 surviving projected count vectors, 1,780,480 zero-XOR lifts, 145,672 scalar passes, 47,368 rank-six phases, and 3,840 signed pin passes. Apply the actual permutations and seventh-bit shears stabilizing each signed plane. Explicit closure on the survivor rows leaves nine representatives.

## Radical inside H

The indicator's polar matrix now sends the radical to zero, so the four distinct distinguished sites themselves form an affine plane. In the first five spatial coordinates the radical form corresponds to an even subset of the six basis bits modulo common complement. Up to permuting the basis there are three possibilities, of weights two, four and six, represented by five-bit masks 1, 7 and 31. Keep both choices of the Walsh-support half.

The projection of the distinguished plane onto five coordinates has dimension zero, one or two. For dimension zero the whole plane is one period coset and the affine group of the two period coordinates can arbitrarily reorder its four points. In dimension one, use a period-coordinate basis change to make the vertical direction the sixth axis, then a shear to move the two projected fibers to the same low period offset. Each pair can be swapped independently by an affine shear. In dimension two the plane is a graph of an affine map into the period, so shear that map to zero. Enumerate all signed projected choices with these normalizations, retaining both signs where the centered row is zero. Exact signed basis stabilizers give 355 representatives.

The ordinary half now has four positions per eligible projected coset. The count/lift replays give 48 projected counts, 4,155,392 zero-XOR lifts, 331,776 scalar passes, 139,776 rank-six phases and 36,864 signed pin passes. Only four normalized charts leave pins. Check closure under the signed basis stabilizer, period-coordinate linear maps, and shears vanishing on the distinguished sites. This leaves nineteen rows.

## Opposite half

For each representative compute the exact necessary opposite pair-mean screen, using only the fixed ordinary and paired locations and the correction budget. The transverse case requires 6 checks at budget 20 and 24 at budget 23. The interior case requires 7 and 39. All are terminal with zero surviving opposite means. No full opposite spectrum enumeration and no timeout is needed.

Decode [the replay](w136-m23-min6-r5-k14-b4-2118.tar.gz.b64), unpack it and run `bash replay.sh`.
