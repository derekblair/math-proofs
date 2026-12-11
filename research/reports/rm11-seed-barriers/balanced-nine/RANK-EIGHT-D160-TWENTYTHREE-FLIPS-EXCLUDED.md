# Twenty-three flips are impossible at half-distance 160

This excludes twenty-three flips in both remaining profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
At this distance the odd flip counts one through twenty-one
remain. This is an exact computer-assisted result, not a Lean proof.

There are 17 spectral sites. For sides through size five the
[earlier local argument](RANK-EIGHT-D164-SEVENTEEN-NINETEEN-FLIP-EXCLUSION.md)
excludes correction counts through sixteen independently of the
total flip count. The larger possibilities k=18,20,22 occur
only at sizes two, four, or five by the
[same signed-moment and shape test used for twenty-five flips](RANK-EIGHT-D160-TWENTYFIVE-FLIPS-EXCLUDED.md).
The affine code has smaller nonconstant weights in {2,4,5,6,7,8}.
Its 5,612 admitted moment vectors all have at least two directions
of smaller size four or five. We can therefore ignore size two.

## Smaller size four

The centered weight-32 flat requires at least two occupied pairs
to span rank seven on its correction side. All the resulting
opposite size-13 targets fail the scalar test. The weight-80
affine basis has support in five cosets of a four-dimensional
period. At most p opposite centered zeros can sit outside five
period cosets, where p is the total collapsed-pair count.
As in the previous high-flip case, enumerating the 11,811 periods
gives a contradiction in all 8,007 size-13 opposite rows.

| Count k' | Weight | Rows | Minimum zeros outside | Largest eligible p |
|--:|--:|--:|--:|--:|
| 1 | 71 | 215 | 8 | 0 |
| 2 | 62 | 36 | 10 | 3 |
| 2 | 68 | 327 | 7 | 1 |
| 3 | 65 | 232 | 8 | 2 |
| 3 | 71 | 1,890 | 8 | 0 |
| 4 | 68 | 1,144 | 6 | 1 |
| 5 | 71 | 4,163 | 5 | 0 |

## Smaller size five

This gives opposite size twelve. Every eligible opposite side has
full affine rank, by its odd correction count or its count of at
most four. The possible weights and correction counts come from
the shape table, using k'=23−k−p and w'=151−3p−w_small.
The scalar test leaves 51 rows: 24 at (k',w')=(1,87), six
at (2,60), thirteen at (4,60), and eight at (5,63).
None passes the necessary sign pins, even allowing up to the
maximum applicable number of occupied paired sites on each row.

## Reproduction

The short code and shape programs are linked in the
[twenty-five-flip check](RANK-EIGHT-D160-TWENTYFIVE-FLIPS-EXCLUDED.md).
For opposite size thirteen, these are the targets (count, weight):

```text
0 56
0 62
0 68
0 104
0 110
1 59
1 65
1 71
1 107
1 113
2 62
2 68
2 110
3 65
3 71
3 113
4 68
5 71
```

Compile `rank-eight-d160-opp-target-shapes.cpp` and
`rank-eight-d160-small4-opposite13-zero-geometry.cpp` with
`c++ -O3 -std=c++20`. Pass `5 5 targets13` to the shape
generator and pipe its output to the geometry checker.
The geometry checker is used only for weights at most 71,
and every eligible row has such a weight.

For opposite size twelve, the targets with their allowed
occupied-pair caps are:

```text
0 48 0
0 54 0
0 60 0
0 84 0
1 51 1
1 57 1
1 63 0
1 87 0
2 54 2
2 60 1
3 57 2
3 63 0
4 60 1
5 63 0
```

Write these as `caps12`. Run `cut -d' ' -f1,2 caps12 > targets12`.
Pass `4 5 targets12` to the shape generator, and pipe its
output into the compiled `rank-eight-d160-opp-target-pins.cpp`
with arguments `4 caps12`.
