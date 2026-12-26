# Fifteen flips rule out all eight-site directions

This is an exact partial result for half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It is not a Lean proof and leaves the nine-site branch open.

The preceding eight-site exclusions leave only 13 local corrections, full affine rank, and exactly one occupied paired correction j=1. Thus the total collapsed-pair count p is either one or two. The normalization, coordinate-permutation negative banks and 128 exact cardinality cuts are as in the [previous simplex replay](RANK-EIGHT-D160-FIFTEEN-FLIP-SIMPLEX-RADICAL.md).

The required opposite correlation is at least 22. The simplex radical theorem therefore leaves radical weights five, six, or seven. At weight five or six the opposite Walsh support is its odd half (the even half contains only 17 centered zeros); at weight seven it is the even half (the odd half contains only eight). Impose these conditions from the small quadratic form before lifting it to its Walsh support. Recover the radical by solving the row-echelon system in order of increasing pivot. Use the 17-site opposite means with p=1 and p=2.

| Minimum peak negatives | Bank keys | Scalar | Rank-six after radical tests | Signed pins | Opposite tests p=1 | Opposite tests p=2 |
|---:|---:|---:|---:|---:|---:|---:|---:|
|3|370|15,403,949|1,853,044|82,580|5,060|2,400|
|5|5439|1,723,259|404,274|2,780|0|0|

Each bank is exhausted by all 32 hash residues. All opposite tests fail. The [short-direction argument](RANK-EIGHT-D160-FIFTEEN-FLIP-SHORT-DIRECTIONS.md) now forces a nine-site direction; in fact the [length-25 code count](RANK-EIGHT-D160-THIRTEEN-FLIP-SHORT-DIRECTIONS.md) gives at least five nine-site directions with at most three collapsed pairs. These directions have at least ten local corrections by the [nine-correction exclusion](RANK-EIGHT-D160-FIFTEEN-FLIP-SIZE9-NINE.md).

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-w15-size8-full-one-pair-radical.cpp -o /tmp/rm9-one-pair
for n in 3 5; do for i in {0..31}; do
  R7_COUNT=32 R7_INDEX="$i" /tmp/rm9-one-pair 13 1 "$n"
done; done
```
